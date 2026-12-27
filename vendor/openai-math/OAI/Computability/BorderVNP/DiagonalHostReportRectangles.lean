-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.PackedLocatedEmitterOperands
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.CoverFrameProducts
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalReadback
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport

-- OAI/Computability/BorderVNP/DiagonalFrozenCalendarWitness.lean
section

/-! # The original verifier and terminal source selected before all live pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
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

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

/-- The chosen physical scale and original named query are fixed even before
the finite field chart is supplied. Its slot count already uses the true
coefficient-reader input length of this batch. -/
noncomputable def SignedCalendarAt.frozenWitness :
    WiredWitness (tape₁) (Fin.last l) D axes (d₁) (order₁)
      (0 : ParseTable.State (Fin (l+1) × Bool) (size₁)) :=
  (cal.length.fixed_signed_query cube b axes (d₁) (pins₁) (order₁) (geo₁)).choose

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "blank₀" => (cal.blank chart reader chargeFit).choose

private theorem signed_link_length : b.physical.link (l+1) = ℓ₁ := by
  have sizes := b.sizes (Nat.succ_pos l)
  rw [sizes.1]
  exact sizes.2.1

/-- One header-only wire layout on the actual processor link serves all
original histories of this reader. -/
noncomputable def SignedCalendarAt.frozenLayout : Routing.WireLayout (R₁+1) (r₁) (ℓ₁) :=
  (signed_link_length (b:=b) (l:=l)) ▸ (blank₀)

/-- Transporting the header to the exact processor link preserves its
length and zero initial traffic. -/
theorem SignedCalendarAt.frozenLayout_fields :
    let L := cal.frozenLayout chart reader chargeFit
    let symbols := _root_.OAI.Computability.BorderVNP.Cube.alphabet scales.α (l+1)
    let traffic := (R₁+1)*TeamScales.exterior (ξ₁) (r₁) (l+1)
    let blocks := _root_.OAI.Computability.BorderVNP.Cube.Physical.blocksFor traffic (cube.h*cube.b) (symbols^(cube.pred+1))
    let cap := _root_.OAI.Computability.BorderVNP.Cube.Physical.declarationCap cube.pred symbols blocks cube.b cube.h cube.width
    let dim := pairedTableParameters (l+1) (size₁)+
      Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    L.header = JointHeader.PositiveFields.width (SeedPlan.profileReserve (r₁) (l+1)) cube.pred symbols cap
      (R₁+1) dim (b.physical.tally (l+1)) ∧ 0<L.header ∧ L.width=(fun _ _ => 0) := by
  have fields := (cal.blank chart reader chargeFit).choose_spec
  dsimp only
  have transport {R r x y : ℕ} (eqn : x=y) (L : Routing.WireLayout R r x) :
      (eqn ▸ L : Routing.WireLayout R r y).header=L.header ∧
      (eqn ▸ L : Routing.WireLayout R r y).width=L.width := by cases eqn; exact ⟨rfl,rfl⟩
  let kept := transport (signed_link_length (b:=b) (l:=l)) (blank₀)
  exact ⟨kept.1.trans fields.1,kept.1.symm ▸ fields.2.1,kept.2.trans fields.2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPacketStartup.lean
section

/-! # Length-only bound for the selected physical site’s actual unit check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdviceRate GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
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

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
/-- The unit-mode budget of every reader address placement on the original
site table. The pin and transfer layouts use physical word counts, so the
same budget applies after the signed payload and extended registers are
installed. -/
theorem SignedCalendarAt.frozen_unit_clock :
    lengthUnitBudget (R₁+1) r₁ ℓ₁ (layout₁).header pins₁ w₁ reader.packetBitCount ≤ ticks ξ₁ r₁ (l+1) := by
  let zero := fun _ : Fin (R₁+1) => 0
  let ext := fun _ : Fin (R₁+1) => fun _ : Fin 81 => (0 : Word w₁)
  let blank := (cal.blank chart reader chargeFit).choose
  have ok := (cal.blank chart reader chargeFit).choose_spec
  have same : blank.header = (layout₁).header := ok.1.trans (cal.frozenLayout_fields chart reader chargeFit).1.symm
  rw [←same]
  have ready := (cal.sites.choose_spec chart reader chargeFit blank ok.2.1 zero zero zero ext).2.1
  exact AllocatedPacketReady.lengthClock _ _ _ _ _ _ _ ready

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedLocatedFrozenSemantics.lean
section

/-! # Semantics and native output words of the table at its physical addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < «m») (paid : plan.TapeWithin S wr hm)
    (qpos : 1≤Q) (hpos : 1≤logWidth r n) (wordEq : b.physical.word n=(logWidth r n)^(E+2))
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r (b.physical.word n) (R+1)
      (GridHosts.tileCount (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
      (routingRows (boundaryShape S (d+1) T) (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
        ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor : ℕ) (batch : r=stretch b.ρ n)
    (install : SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e) adv c k factor
      (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n)

local notation3 (prettyPrint := false) "located₁" => plan.locatedFrozenTable G order position W cube b initial l size A
  wr hm paid count qpos hpos wordEq hg shortLink sitePos inputs window φ q adv c k factor batch install
local notation3 (prettyPrint := false) "packet₁" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late
local notation3 (prettyPrint := false) "width₁" => fun i => Fintype.card (Machine.Guess S (d+1) (fun _ _ => short) i)
local notation3 (prettyPrint := false) "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d+1) (fun _ _ => short) i)
local notation3 (prettyPrint := false) "input₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "base₁" => plan.frozenStart G order position Unit
local notation3 (prettyPrint := false) "header₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d+1))
  (copies*GridHosts.inputBlockWidth r n axes d)
local notation3 (prettyPrint := false) "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "steps₁" => plan.compiled.tapeSteps fmt header₁ key₁ wr hm
local notation3 (prettyPrint := false) "hist₁" => compile steps₁ T le_rfl (repeatLeaf (fan S) base₁ T)
local notation3 (prettyPrint := false) "order₁" => broadcastOrder (fan S) width₁ slots₁ T
local notation3 (prettyPrint := false) "fit₁" => plan.profile_order_fits width₁ slots₁

/-- The public startup, directory pointers, physical task and gate lowering
are those of the original signed emitter before any live pin is supplied. -/
theorem locatedFrozenTable_source :
    (located₁).outputs=(packet₁ G).outputs ∧ (located₁).directories=(packet₁ G).directories ∧
      (packet₁ G).destination=Allocation.dest (initial.next+7*(dir).candidates) profileCap ceiling (located₁).outputs w ∧
      (packet₁ G).task=b.frozenSignedTask cube n l size head initial (dir) profileCap ceiling (located₁).outputs w
        (located₁).directories ∧
      (located₁).raw=geometryTable hist₁ order₁ fit₁ (packet₁ G).emitter input₁ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

variable (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables F)
local notation3 (prettyPrint := false) "seed₁" => plan.frozenLeaf G order position W tag sites edges ports table input₁
local notation3 (prettyPrint := false) "geo₁" => (plan.execute G order position Unit).choose
local notation3 (prettyPrint := false) "code₁" => plan.compiled.machine.nativeCode seed₁ geo₁ input₁ rfl width₁ slots₁ fit₁

set_option maxHeartbeats 5000000 in
/-- Characterize all raw inputs of the actual installed table by the unique
original history, including every unused bit and each rejected profile. -/
theorem locatedFrozenTable_valid (raw : Fin (profileReserve r n) → Bool) :
    GeometryOutput.validBit ((located₁).raw.reserve ceiling) (Sum.elim raw Fin.elim0)=true ↔
      ∃! h : (packHistory seed₁ plan.compiled.machine.epoch T).Index,(code₁ h).val=raw := by
  exact plan.frozenProfile_valid G order position W tag sites edges ports table input₁ wr hm width₁ slots₁ fit₁
    (packet₁ G).emitter ceiling raw

set_option maxHeartbeats 6000000 in
/-- Read every actual output of the located table on an original history.
The same equality holds after installing the late literal into the template. -/
theorem locatedFrozenTable_words {latePins lateInner : ℕ} {Late : Type} (late : Wiring R r time latePins link lateInner n Late)
    (same : late.program=G.program) (h : (packHistory seed₁ plan.compiled.machine.epoch T).Index) :
    nativeTableWords ((located₁).raw.reserve ceiling) (code₁ h).val=fun i =>
      ParseBatchSort.value (fun j => (packet₁ late).emitter.eval (Sum.elim (Sum.elim input₁ (code₁ h).val)
        (output steps₁ T le_rfl (repeatLeaf (fan S) base₁ T) input₁ (plan.compiled.machine.packBits seed₁ T le_rfl h))) (i,j)) := by
  rw [locatedFrozenEmission_program G order position W cube b initial l size A count hg shortLink sitePos inputs late same]
  exact plan.frozenProfile_words G order position W tag sites edges ports table input₁ wr hm width₁ slots₁ fit₁
    (packet₁ G).emitter ceiling h

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedLocatedBundleAddresses.lean
section

/-! # Address the two original-bundle arrays in a located signed table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))


local notation3 (prettyPrint := false) "emission" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late

set_option maxHeartbeats 8500000 in
/-- The dense signed packet starts at the true output destination. Both
original-bundle banks immediately follow it in the task's own directory,
with one full marked row for each padded sorter slot. -/
theorem locatedFrozenEmission_bundle_columns {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) :
    let z := emission late
    let ordinary := signedGridOutputCount cables cells J live 37 z.packetWords
    let depth := BottomReports.BundleSort.markedDepth cells J
    z.outputs=ordinary+(2^depth+2^depth) ∧ z.directories.bundlePayload=z.destination+ordinary ∧
      z.directories.bundleInverse=z.destination+ordinary+2^depth := by
  intro z ordinary depth
  obtain ⟨vf,cf,extend,hs,hf,sitesFit,sw,pad,core,indexBits,full,dirs,_⟩ :=
    locatedFrozenEmission_operands G order position W cube b initial l size A count hg shortLink sitePos inputs late
  let boxes := scheduledBoxes (dir) rfl (num) sitePos
  let tpl := template (prep) (lastTape) boxes hs hf
    (FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
    (FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
  have room := (frozenPacketDirectories_locations tpl z.destination cables J live depth).2.2.2
  change z.packetWords=Total tpl.publicDepth tpl.chunkDepth at core
  change z.directories=frozenPacketDirectories tpl z.destination cables J live depth at dirs
  dsimp only [ordinary]
  rw [core,dirs]
  exact ⟨full,room.1,room.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedRouteTable.lean
section

/-! # Cutoffs and ordered route tables in the actual signed packet allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena
open TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube.Physical
open RoutingISA RoutingISA.Evaluator
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ}

/-- Address and throughput guarantees for the complete signed cube arena, including
the exact number of newly published data rows at any placement. -/
structure RouteTableInputs (arena : RoutingISA.CubeArena.Layout) (dir : Directory.Layout)
    (α ξ : ℝ) (n w frame link : ℕ) : Prop where
  /-- The paper's calibrated per-link traffic estimate. -/
  links : Cube.RouteRecords.FitsLinksAt α ξ n
  /-- At least three distinct teams can take the three routing roles. -/
  teams : 2 < arena.teams
  /-- The final public processor count at the selected scale. -/
  teamBound : (arena.teams:ℝ) ≤ (n:ℝ)^(2*α)
  /-- Actual exterior link width in processor words. -/
  physicalLink : link = TeamScales.link ξ arena.teams n
  /-- No router interval overwrites the bootstrap frame. -/
  frameBefore : frame+112 ≤ arena.header.header
  /-- The end sentinel is representable at the selected word width. -/
  ceiling : arena.stop < 2^w
  /-- Ordered table, ordinal and receiving array bounds on all demanded rows. -/
  tables : ∀ pp lp, let count := (dir.directory pp lp).length+arena.header.d.choose 2
    let tab := arena.table frame count
    count ≤ arena.maxRows ∧ tab.Allocated w ∧ tab.Ordered ∧
      tab.ordinals+tab.count ≤ arena.pairBase ∧ tab.ordinals+tab.count ≤ arena.cellBank

/-- One common threshold gives the real processor frame, separated storage for all
returned route tables, and link budgets for every admitted signed header. The
placement and live delivery counts are chosen after that threshold. -/
theorem JointSchedule.eventually_selected_route_table {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := R*exterior ξ r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (len copied slots profile gates outputs width : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0 < slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams = R → dir.processors = r → dir.entries = (epochCopies S)^T*V →
        dir.fields ≤ 2 → dir.block = blockWidth slots V → dir.literal = literal s.α n → 1 ≤ width →
        GeometryAdviceRate.packetWords gates profile outputs width*w ≤ r*TeamScales.width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        RouteTableInputs arena dir s.α ξ n w initial.frame (b.physical.link n) := by
  filter_upwards [b.eventually_cube_startup_workspace cube,s.eventually_routed_headers,
    b.eventually_lengths 0,eventually_ge_atTop 1] with n workspace capacity length hn
  intro r R w ξ X symbols start V T cells cables dir len copied slots profile gates outputs width headRoom
    packetRoom slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged initial base sizes arena
  obtain ⟨frame,_,_,_,_,_,arenaFit,rowFit⟩ := workspace dir len copied slots profile gates outputs width
    headRoom packetRoom slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged
  have fresh : initial.next ≤ base := by
    dsimp only [base,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,
      GeometryAdvice.Allocation.dense,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]
    omega
  have low : initial.frame+112 ≤ arena.header.header := frame.trans fresh
  have enough : 2 < arena.teams := length.teams.1
  have link : b.physical.link n=TeamScales.link ξ arena.teams n := by
    change b.physical.link n=TeamScales.link ξ R n
    dsimp only [R]
    rw [(b.sizes hn).1]
    rfl
  refine ⟨capacity.2,enough,length.teams.2,link,low,arenaFit,?_⟩
  intro pp lp count tab
  have room : count ≤ arena.maxRows := rowFit pp lp
  have fr : initial.frame+31 ≤ arena.records := (show initial.frame+31 ≤ arena.header.header by omega).trans
    (secondary_le_records arena)
  have full := arena.table_allocated enough fr room arenaFit
  exact ⟨room,full.1,TableLayout.reserve_ordered fr room,full.2,
    full.2.trans (Nat.le_add_right _ _)⟩

/-- Use the true two-field external encoding and every original processor slot.
The only variable description parameter is its immutable per-site word length. -/
theorem JointSchedule.eventually_signed_free_table {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (desc len copied profile gates outputs width : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 1 ≤ width →
        GeometryAdviceRate.packetWords gates profile outputs width*w ≤ r*TeamScales.width n (95/100:ℝ) →
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) ((epochCopies S)^T*V) desc
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base symbols (R*exterior ξ r n) cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        RouteTableInputs arena dir s.α ξ n w initial.frame (b.physical.link n) := by
  filter_upwards [b.eventually_selected_route_table cube,eventually_ge_atTop 1] with n chosen hn
  intro r R w ξ symbols start V T cells cables desc len copied profile gates outputs width headRoom copiedFit widthPos charge
    dir initial base sizes arena
  have hr : 1 ≤ r := stretch_one ..
  have pos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have short : literal s.α n ≤ n := Nat.floor_le_of_le (by
    have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (show 1-(s.α:ℝ)/3 ≤ 1 by linarith)
    simpa only [Real.rpow_one] using h)
  exact chosen dir len copied (r*n) profile gates outputs width headRoom copiedFit (Nat.mul_pos hr hn)
    (Nat.mul_le_mul_left _ short) le_rfl rfl rfl rfl le_rfl rfl rfl widthPos charge

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocatedFrozenRouting.lean
section

/-! # Routing the located signed table on the chosen schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP Filter Branch Crossing Cover Packing TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots RoutingISA
open GeometryAdvice GeometryAdviceRate _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K) {extra E deg Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) deg Q A B j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k n : ℕ)

local notation "r" => stretch b.ρ n
local notation "R" => b.physical.teamsPred n
local notation "W" => b.physical.word n
local notation "ξ" => (s.τ:ℝ)/5
local notation "X" => exterior ξ r n
local notation "lim" => adv (adviceScale b.σ b.ρ n)
local notation "reserve" => SeedPlan.profileReserve r n
local notation "start" => CoverScale.initialDepth (Epoch.Cube D) r n
local notation "T" => epochs s.τ n
local notation "V" => CoverScale.sites (Epoch.Cube D) start
local notation "symbols" => alphabet s.α n
local notation "cap" => declarationCap cube.pred symbols (blocksFor ((R+1)*X : ℕ)
  (cube.h*cube.b) (symbols^(cube.pred+1))) cube.b cube.h cube.width
local notation "entries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- At this batch the original sewn paths and the concrete located table use the same
per-link exterior budget. Table allocation precedes both the live placement and route rows. -/
structure LocatedFrozenRoutingAt : Prop where
  /-- Every history on a selected signed plan uses the calibrated crossing width. -/
  sewn : ∀ header work, ∀ plan : SeedPlan S n r (start-1) T (width n s.α) header work,
    ∃ count : (fan S)^T*width n s.α=R+1, plan.SewnWidths count (b.physical.link n) X (1/2)
  /-- The actual reserved table and the task built from its directory accept every ordered route table. -/
  table : ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField e (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (lim+6)),
    reader.charge≤c*(lim+1)^k →
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1)
      (pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ entries)) (b.physical.tally n)
    let initial : StartupArena := ⟨R+1,r,literal s.α n,b.physical.link n,len,reader.packetBitCount⟩
    ∀ (header desc ceiling factor tiles origins : ℕ)
      (t : SeedPlan.LocatedFrozenTable reserve W ceiling n r (R+1) tiles origins (fun raw o =>
        SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
          adv c k factor n raw ceiling ceiling o W desc)),
    let gates := (t.raw.reserve ceiling).size
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size header initial dir reserve ceiling t.outputs W t.directories
    SelectedRawWriterRoom task.cube dir W X initial.next reserve gates t.outputs W ∧
      RouteTableInputs task.cube dir s.α ξ n W initial.frame (b.physical.link n)

/-- The original packet's startup receipt supplies the reader copy bound. Its measured serialization
pays the selected row table and checked raw writer on the very same frozen task. -/
theorem JointSchedule.eventually_located_frozen_routing (poly : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, LocatedFrozenRoutingAt cube b φ q adv c k n := by
  filter_upwards [b.eventually_signedSewnWidths (1/2) (by norm_num),
    b.eventually_common_route_header (aux:=φ ∘ cube.table) (q:=q) cube adv poly c k,
    b.eventually_signed_free_table cube,b.eventually_cube_startup_workspace cube,
    b.eventually_selected_raw_writer_room cube,b.eventually_word_capacity 1 0,eventually_ge_atTop 1]
    with n sewn headerFits route workspace raw words hn
  refine ⟨sewn,?_⟩
  intro l size ord common chart _ _ reader cost len initial head desc ceiling factor tiles origins
    t gates dir task
  let batch := stretch b.ρ n
  let word := b.physical.word n
  let profile := SeedPlan.profileReserve batch n
  let traffic := exterior ((s.τ:ℝ)/5) batch n
  have lenFit := (headerFits.2 chart reader cost).2.1
  have copied := (t.startup chart reader cost).2.2.1
  have packet : packetWords ceiling profile t.outputs word*word ≤ batch*width n (95/100:ℝ) :=
    (Nat.le_add_left ..).trans t.packet_bound
  have positive : 1 ≤ word := by
    have h := words.2.2.1
    by_contra! bad
    have zero : word = 0 := by omega
    change 1*(batch*n+1)^0 < 2^word at h
    simp [zero] at h
  have hr := stretch_one b.ρ n
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have literal_le : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show 1-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have high := workspace dir len reader.packetBitCount (batch*n) profile ceiling t.outputs word lenFit copied
    (Nat.mul_pos hr hn) (Nat.mul_le_mul_left batch literal_le) le_rfl rfl rfl rfl (le_refl _) rfl rfl positive packet
  change SelectedRawWriterRoom task.cube dir word traffic initial.next profile (t.raw.reserve ceiling).size t.outputs word ∧ _
  rw [t.reserved_size]
  exact ⟨raw desc initial.next profile ceiling t.outputs word high.2.1,
    route desc len reader.packetBitCount profile ceiling t.outputs word lenFit copied positive packet⟩

variable {cube b φ q adv c k n}

/-- Instantiating the physical startup and the true grid directory by their
registered equalities preserves both admissions on the same gate instructions. -/
theorem LocatedFrozenRoutingAt.table_at (h : LocatedFrozenRoutingAt cube b φ q adv c k n) :
    ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField e (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (lim+6)),
    reader.charge≤c*(lim+1)^k →
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1)
      (pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ entries)) (b.physical.tally n)
    let canonical : StartupArena := ⟨R+1,r,literal s.α n,b.physical.link n,len,reader.packetBitCount⟩
    ∀ (header desc ceiling factor tiles origins : ℕ)
      (t : SeedPlan.LocatedFrozenTable reserve W ceiling n r (R+1) tiles origins (fun raw o =>
        SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
          adv c k factor n raw ceiling ceiling o W desc)),
    ∀ (initial : StartupArena) (dir : Directory.Layout) (link : ℕ),
    initial = canonical → dir = b.signedStartupDirectory n desc → link = b.physical.link n →
    let gates := (t.raw.reserve ceiling).size
    let task := b.frozenSignedTask cube n l size header initial dir reserve ceiling t.outputs W t.directories
    SelectedRawWriterRoom task.cube dir W X initial.next reserve gates t.outputs W ∧
      RouteTableInputs task.cube dir s.α ξ n W initial.frame link := by
  intro l size ord common chart _ _ reader cost len canonical header desc ceiling factor tiles origins
    t initial dir link initialEq dirEq linkEq
  subst initial dir link
  exact h.table chart reader cost header desc ceiling factor tiles origins t

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedScheduleCounts.lean
section

/-! # Physical counts of the signed label and demand scheduler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Cover Crossing Packing TeamScales Shortening Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {extra a E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- A constant depending only on the initial deck dimension, accounting for all
initial directed cables, the four sewn cable slots, and every data candidate. -/
noncomputable def signedRowConstant (D : ℕ) := Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D)))+18

/-- Count the real terminal cells, padded internal and external cable slots, and
every emitted seven-word data row, before and after reading private placements.
The growth and multiplicity are exactly those used by the calibrated window. -/
theorem JointSchedule.eventually_signed_schedule_counts (b : JointSchedule s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let M := max ((epochGrowth S extra)^T) R
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      1 ≤ r ∧ 1 ≤ R ∧ R ≤ M ∧ r ≤ V ∧ (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) ∧
      J ≤ R*V ∧ R ≤ Cube.alphabet s.α n ∧ ∀ desc,
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        dir.candidates ≤ 8*(R*V) ∧ ∀ pp lp,
        1+cells+cables+(dir.directory pp lp).length ≤ signedRowConstant D*(V+1)*(M+1) := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have block := ExternalSew.eventually_block_fields (Epoch.Cube D) α0 s.alpha_small τ0 s.tau_small
    (epochCopies_pos S) s.copy_rate
  filter_upwards [b.eventually_lengths 0,b.eventually_directory_cover,block,
    eventually_compiled_dimensions S s,eventually_ranges S s (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n size cover slots dims range hn
  intro r R start V T M cells cables J
  let deg := Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D)))
  have hr : 1 ≤ r := stretch_one ..
  have hR : 1 ≤ R := Nat.succ_pos _
  have leR : R ≤ M := le_max_right ..
  have vRoom : (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := size.cover.2.2.2.1
  have original : J ≤ R*V := Nat.mul_le_mul_right V cover.2.2
  have realn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have abc : R ≤ Cube.alphabet s.α n := by
    have grow : (R:ℝ) ≤ (n:ℝ)^(3*(s.α:ℝ)) := size.teams.2.trans
      (Real.rpow_le_rpow_of_exponent_le realn (by linarith))
    exact (Nat.cast_le (α := ℝ)).mp (grow.trans (Nat.le_ceil _))
  refine ⟨hr,hR,leR,cover.1,vRoom,original,abc,?_⟩
  intro desc dir
  have short : literal s.α n ≤ n := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le realn (show 1-(s.α:ℝ)/3 ≤ 1 by linarith))
  have aligned := slots r hr (r*n) (Nat.mul_pos hr hn) le_rfl
  have count := dir.candidates_le aligned.1 le_rfl ((Nat.mul_le_mul_left r short).trans aligned.2.1) cover.1 original
  refine ⟨count,?_⟩
  intro pp lp
  let old := boundary S start T
  let bot := bottom (D:=D) start
  have rows := epochRows_le e S.positiveFanIn S.rounds (interiors S) V (bins S) (seedCount S start)
    (range r hr).1 bot T
  change old.volume V ≤ (epochRowFactor S)^T*bot.volume V at rows
  have bots : bot.volume V ≤ (deg+3)*(V+1) := by
    change V+V*deg+V+1 ≤ (deg+3)*(V+1)
    nlinarith
  have grow : (epochRowFactor S)^T ≤ M+1 := ((Nat.pow_le_pow_left (epochGrowth_bounds S extra).2.2.2.2.1 T).trans
    (le_max_left _ _)).trans (Nat.le_succ M)
  let sizeBound := (V+1)*(M+1)
  have edges : old.edges ≤ (deg+3)*sizeBound := calc
    old.edges ≤ old.volume V := by unfold Shape.volume; omega
    _ ≤ (epochRowFactor S)^T*bot.volume V := rows
    _ ≤ (M+1)*((deg+3)*(V+1)) := Nat.mul_le_mul grow bots
    _ = (deg+3)*sizeBound := by dsimp only [sizeBound]; ring
  have live : R*V ≤ sizeBound :=
    (Nat.mul_le_mul (Nat.le_succ V) (leR.trans (Nat.le_succ M))).trans' (Nat.mul_comm R V).le
  have atLeast : V+1 ≤ sizeBound := Nat.le_mul_of_pos_right (V+1) (Nat.succ_pos M)
  have cellsLow : cells ≤ V := (dims r hr).1
  have emitted : (dir.directory pp lp).length ≤ 8*(R*V) := (dir.directory_length_le pp lp).trans count
  change 1+cells+(old.edges+4*(R*V))+(dir.directory pp lp).length ≤ (deg+18)*(V+1)*(M+1)
  rw [Nat.mul_assoc (deg+18)]
  change _ ≤ (deg+18)*sizeBound
  nlinarith [Nat.mul_le_mul_left 8 live,Nat.mul_le_mul_left 4 live]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedOpaquePointerRange.lean
section

/-! # The stored original-description pointer and its two protected native source regions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open scoped Classical

/-- The occupied prefix ending at this real original lies in the complete
description allocation of its own receiving cell. -/
theorem prefixCounts_entry {C J : ℕ} (actual : Fin J → Fin C) (old : ℕ → ℕ)
    (owners : ∀ i, old i.val=(actual i).val) (desc : ℕ) (i : Fin J) :
    prefixCounts old desc i.val (actual i).val + desc ≤
      ∑ j : Fin J, if actual j=actual i then desc else 0 := by
  let x := fun j => if old j=(actual i).val then desc else 0
  have finish : prefixCounts old desc i.val (actual i).val + desc = ∑ j ∈ Finset.range (i.val+1), x j := by
    rw [Finset.sum_range_succ]
    simp only [prefixCounts,x,owners i,ite_true]
  have whole : (∑ j ∈ Finset.range J, x j) = ∑ j : Fin J, if actual j=actual i then desc else 0 := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp only [x,owners j,Fin.val_inj]
  rw [finish,←whole]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt) (fun _ _ _ => Nat.zero_le _)

end RoutingISA.PrivatePlacement

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {σ Orig Port : Type} [Fintype σ] [Fintype Port]
    {s m n d k w entries D : ℕ} {bits : Port → ℕ} (a : SignedTaskArena.Layout)
    (F : Fields s m n a.cube.cells d k w σ) (boxes : Fin s → List (Source.Box Orig)) (entry : Fin entries → Fin s)
    (N : Network D Port bits) (cell : N.Site → Fin a.cube.cells) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : Port ↪ Fin n)
    (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sites edge port F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sites (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)

include physical sizeFit hosts owners in
/-- The genuine original-description address lies beyond the actual supplied
region and every bit of a returning report's reserved tail, while the whole
allocated description stays inside this same physical cell stride. -/
theorem pointer_report_gap (gap desc gadgets digits : ℕ)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c + gap +
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits).eval x (.inr i,j))
    let c := cell (host i)
    let bank := a.cube.cellBank+a.cube.cellStride*c.val
    (∀ tail ≤ gap, bank+suppliedSize N cell c+tail ≤ slot) ∧ slot+desc ≤ bank+a.cube.cellStride ∧
      slot=bank+suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old desc i.val c.val := by
  intro slot c bank
  let who := fun j : Fin entries => cell (host j)
  let head := a.cube.cellBank+a.cube.cellStride*c.val+suppliedSize N cell c+gap
  let prior := PrivatePlacement.prefixCounts old desc i.val c.val
  have bnd : prior+desc ≤ ∑ j, if who j=c then desc else 0 := PrivatePlacement.prefixCounts_entry who old owners desc i
  have cap := capacity c
  change suppliedSize N cell c+gap+(∑ j, if who j=c then desc else 0) ≤ a.cube.cellStride at cap
  have last := Nat.mul_le_mul_right a.cube.cellStride c.isLt
  rw [Nat.succ_mul,Nat.mul_comm c.val a.cube.cellStride] at last
  have ending : head+prior+desc ≤ a.cube.stop := by
    change _ ≤ a.cube.cellBank+a.cube.cells*a.cube.cellStride
    dsimp only [head]
    omega
  have byCell (b : Fin a.cube.cells) : (∑ j, if cell (host j)=b then desc else 0) < 2^w := by
    have h := capacity b
    have stride := (Nat.le_mul_of_pos_left a.cube.cellStride (Nat.zero_lt_of_lt c.isLt)).trans
      (Nat.le_add_left (a.cube.cells*a.cube.cellStride) a.cube.cellBank)
    change a.cube.cellBank+a.cube.cells*a.cube.cellStride < _ at wordFit
    omega
  have limit : head+prior < 2^w := ((Nat.le_add_right _ desc).trans ending).trans_lt wordFit
  have eqn : slot = head+prior := pointer_read F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits
    N cell state sites edge port x physical sizeFit host hosts old owners (by omega) byCell i limit
  rw [eqn]
  refine ⟨fun tail le => ?_,?_,rfl⟩
  · change bank+suppliedSize N cell c+tail ≤ bank+suppliedSize N cell c+gap+prior
    omega
  · change bank+suppliedSize N cell c+gap+prior+desc ≤ bank+a.cube.cellStride
    omega

include physical sizeFit hosts owners in
/-- The actual frozen scalar-field producer places every opaque pointer and
its whole allocated description before the sparse external writer. Its source
range is disjoint from the marker and new merged-count control words. Only
the descriptions owned by each cell enter its stride inequality. -/
theorem pointer_bank (frameBase ctl gap desc gadgets digits : ℕ) (safe : a.SparsePlacement frameBase ctl)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c + gap +
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits).eval x (.inr i,j))
    a.cube.cellBank ≤ slot ∧ slot+desc ≤ a.fragments.external ∧
      ∀ addr ≥ slot, addr ≠ frameBase+90 ∧ addr ≠ ctl+29 := by
  intro slot
  let c := cell (host i)
  let bank := a.cube.cellBank+a.cube.cellStride*c.val
  have inside := pointer_report_gap a F boxes entry N cell state sites edge port x physical sizeFit host hosts old owners
    gap desc gadgets digits wordFit capacity i
  have last := Nat.mul_le_mul_right a.cube.cellStride c.isLt
  rw [Nat.succ_mul,Nat.mul_comm c.val a.cube.cellStride] at last
  have bankEnd : bank+a.cube.cellStride ≤ a.cube.stop := by
    change a.cube.cellBank+a.cube.cellStride*c.val+a.cube.cellStride ≤ a.cube.cellBank+a.cube.cells*a.cube.cellStride
    omega
  have ending : slot+desc ≤ a.cube.stop := inside.2.1.trans bankEnd
  have st := (a.sparse_order safe.cells).2.1
  have external : a.fragments.start ≤ a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors FragmentArena.Layout.triples FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  have low : a.cube.cellBank ≤ slot := by
    have keep := inside.1 0 (Nat.zero_le gap)
    change bank+suppliedSize N cell c+0 ≤ slot at keep
    dsimp only [bank] at keep
    omega
  exact ⟨low,ending.trans (st.trans external),fun addr below => by
    have before := safe.beforeControl
    have after := safe.beforeBank
    omega⟩

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRoutePreparedSchedule.lean
section

/-! # Joint transmission preparation at the return of the signed native schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u wire.header (dst u)

/-- The group schedule's real consecutive writer returns populate a single common routing
table. Both data and shared records, every assigned receiving bank, the transfer operands,
and every original and substituted input word are certified on the returned memories. -/
theorem SharedRoutePrepared.of_scheduled_writers
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (demand : ∀ u, DemandInput ar D pp lp owner (pub u) (H u).dataInput)
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams)
    (widths : wire.width = tableWidth tab row teamCount)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (rowFit : (tab).RowsFit w row)
    (capacity : ∀ u x y, wire.header+legLoad enough ((tab).widthMatrix row) x y+
      legLoad enough ((tab).widthMatrix row) y x ≤ ((BF) u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (prior : ∀ u x, x < ar.header.header → (H u).dataInput x = initial u x)
    (ptr : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputLow : ∀ u, ((PF) u).header.length ≤ frame)
    (subLow : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    (fields : ∀ u, (sharedLayout).Fields (readings (H u).sharedInput))
    (fitted : ∀ u, (sharedLayout).Fits w (readings (H u).sharedInput))
    (symbols : ∀ u, SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group)
    (pins : ∀ u, (DataWriter.layout (readings (pub u)) (readings (H u).dataInput)).pins = (PL) u)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t) :
    SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, Runs (pub u) (mac u) (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))
        (startReg u) (initial u) (log u) (endReg u) (final u) ∧ (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) := by
  have below := secondary_le_records ar
  have fr : frame+31 ≤ ar.records := by omega
  have allocated := ar.table_allocated enough fr space arenaFit
  have recLow : ar.records ≤ ar.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  have pack (u : Fin (R+1)) := by
    let d := DataWriter.layout (readings (pub u)) (readings (H u).dataInput)
    have dp : D.processors = d.pins.processors := by rw [show d.pins = _ from pins u]; exact processors
    have dl : D.literal = d.pins.literal := by rw [show d.pins = _ from pins u]; exact literal
    have inp : d.pins.processors*d.pins.stride ≤ ar.pairBase := by
      rw [show d.pins = _ from pins u]
      have fit := (frameFit u).input
      have stride : ((PL) u).stride = ((BF) u).stride := by
        dsimp [Wiring.pinLayout,Wiring.transferFrame,Pins.Layout.stride,Pins.Layout.offset,BroadcastFrame.stride]
        omega
      rw [stride]
      exact fit.trans ((base u).symm ▸ ((Nat.le_add_right ..).trans (fr.trans recLow)))
    have sub : d.pins.ibase+d.pins.count ≤ ar.pairBase := by
      rw [show d.pins = _ from pins u]
      exact (subLow u).2.trans (below.trans recLow)
    exact (H u).placed (ar := ar) (g := sharedLayout) (decl := decl) (demand u) (base u) rfl rfl rfl rfl rfl rfl
      enough fr space arenaFit (fields u) (fitted u) (symbols u) cell id width placement bounds slabs dp dl inp sub
  have source (u : Fin (R+1)) := (H u).routeSources ar frame decl.1.val entries (demand u).ready (base u)
    (demand u).records (pack u).1 low (prior u) ((PL) u) ((BF) u) ((PF) u) (guess u) teamCount (inputLow u)
    (subLow u) (sources u) (ptr u)
  refine ⟨⟨teamCount,widths,allocated.1,TableLayout.reserve_ordered fr space,rowFit,base,
    fun u => (source u).1,fun u => (pack u).2.1,fun u => (source u).2.broadcast,frameFit,capacity,
    fun u => (source u).2.physical,fun u => (inputLow u).trans ((Nat.le_add_right ..).trans fr),
    fun u => ?_,fun u => (source u).2.substituted,fun u => (subLow u).2.trans below⟩,fun u => ⟨(H u).runs,(pack u).1⟩⟩
  have pinEq : (DataWriter.layout (readings (pub u)) (readings (H u).dataInput)).pins = G.pinLayout u (ib u) (hb u) (sb u) := pins u
  rw [← pinEq]
  exact (pack u).2.2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRoutePreparedEntry.lean
section

/-! # The checked group prefix and the genuine native transmission-data entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube CubeHeaderInstall LocalRow CubeArena VPVNP.BurstRAM Transmission Packing.Directory

variable {w R X ticks width : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s : Bank w} {m : Memory w} {ok : Prop}

/-- All five remaining operands for the cell and pair writers, measured at the raw directory publication. -/
structure DirectoryPointers (a : CubeArena.Layout) (frame controls : ℕ) (m : ℕ → ℕ) : Prop where
  host : m (frame+72)=a.hostDirectory
  pair : m (frame+91)=a.pairDirectory
  controlsAt : m (frame+92)=controls
  bank : m (controls+9)=a.cellBank
  stride : m (controls+10)=a.cellStride

/-- The two actual fixed public operands are read from the joint boot extension. The control
pointer and its two target words are supplied by the published geometry output. -/
theorem DirectoryPointers.of_boot (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs bits off ell controls : ℕ) {f : BroadcastFrame} {raw : List Bool}
    (h : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m)
    (control : readings m ((pub 0).val+92)=controls ∧ readings m (controls+9)=a.cellBank ∧
      readings m (controls+10)=a.cellStride) (room : a.stop < 2^w) :
    DirectoryPointers a (pub 0).val controls (readings m) := by
  obtain ⟨_,_,_,_,pair,host,rec,stop⟩ := a.writer_order
  exact ⟨h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),
    h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),control.1,control.2.1,control.2.2⟩

/-- The two native directory runs preserve the reached schedule and its exact relation
to the original raw rows, including the physical receiving teams and absolute cell addresses. -/
structure NativeEntry (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) (R : ℕ)
    (input original after : ℕ → ℕ) : Prop where
  /-- Actual owner and label-pair images of an intermediate team schedule. -/
  image : ∃ scheduled, GroupWeights.ScheduleResult (weightLayout a frame axis.val) (teamLayout a R) input scheduled ∧
    DirectoryImage a frame controls axis R input scheduled after
  /-- Every protected raw demand and public scalar word comes from the original memory. -/
  low : ∀ j < a.header.header, after j=original j

/-- Both intermediate word memories of the physical directory installers, retaining
the verified property of the checked schedule's returned memory. -/
def DirectorySources (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (P : (ℕ → ℕ) → Prop) (w : ℕ) (after : ℕ → ℕ) : Prop :=
  let banks := a.cellWriter frame controls axis
  let pairs := a.pairWriter frame
  ∃ scheduled cells : Memory w, P (readings scheduled) ∧
    readings cells=banks.written (readings scheduled) banks.cells ∧
    PairDirectory.Image pairs (readings cells) pairs.count after

/-- Compose the actual seven-stage checked grouping program with the two directory programs.
The nine-stage code is exactly the prefix executed by the signed evaluator. -/
theorem beforeWriters_test (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)
    (checked : GroupWeights.CheckedFrame (weightLayout a (pub 0).val axis.val) (teamLayout a R) input w X)
    (first : TestRun pub mac (groupPrefix a.n width) s m ticks ok (fun z =>
      GroupWeights.ScheduleResult (weightLayout a (pub 0).val axis.val) (teamLayout a R) input z.mem ∧
      P z.mem ∧ ∀ x < a.header.header, z.mem x=readings m x))
    (pointers : DirectoryPointers a (pub 0).val controls (readings m))
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : (pub 0).val+112 ≤ a.header.header) (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    TestRun pub mac (.block (beforeWriters a.n width)) s m
      (ticks+((CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter (pub 0).val).count*(24+27*(a.n+1)))))
      ok (fun z => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem ∧
        DirectorySources a (pub 0).val controls axis P w z.mem) := by
  let codes := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,CubeHeaderInstall.install a.n width,
    HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  let tail := [CellBanks.install,PairDirectory.directory]
  let post := fun z : NatState => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem
    ∧ DirectorySources a (pub 0).val controls axis P w z.mem
  have combined := first.seq (b:=Code.block tail) (ob:=True) (Q:=post) (fun t mt hs => by
    obtain ⟨schedule,property,keep⟩ := hs
    have fs := a.writer_fields (pub 0).val controls axis checked schedule low
      ((keep _ (by omega)).trans pointers.host) ((keep _ (by omega)).trans pointers.pair)
      ((keep _ (by omega)).trans pointers.controlsAt) ((keep _ (by omega)).trans pointers.bank)
      ((keep _ ctl).trans pointers.stride)
    have written := a.directoryPass_run (pub 0).val controls axis R pub mac t mt input schedule rfl fs.1 fs.2 two bank low ctl room
    obtain ⟨es,u,mu,run,cost,img⟩ := written
    obtain ⟨c,mc,_,_,_,rc,rp⟩ := Runs.seq_iff.mp run
    have cell := ((CellBanks.install_run pub mac (a.cellWriter (pub 0).val controls axis) t mt rfl fs.1
      (a.cellWriter_fits (pub 0).val controls axis (by omega) low ctl room)).asTest (by decide)).sound rc
    have im := img.pairRows
    have cm := cell.2
    change readings mc = _ at cm
    rw [← cm] at im
    have bounded : BoundedRun pub mac (.block tail) t mt _ post :=
      ⟨es,u,mu,run,cost,⟨⟨readings mt,schedule,img⟩,fun j hj => (img.beforeHeader j hj).trans (keep j hj)⟩,
        mt,mc,property,cm,im⟩
    exact bounded.asTest (by decide))
  change TestRun pub mac (.block (codes++tail)) s m _ ok post
  constructor
  · intro good
    obtain ⟨es,t,mt,run,cost,out⟩ := combined.complete ⟨good,trivial⟩
    exact ⟨es,t,mt,(Runs.block_append_iff (by simp [codes]) (by simp [tail])).mpr run,cost,out⟩
  · intro es t mt run
    obtain ⟨h,out⟩ := combined.sound ((Runs.block_append_iff (by simp) (by simp [tail])).mp run)
    exact ⟨h.1,out⟩

/-- The actual input state of any returning nine-stage prefix satisfies the native data compiler's
complete arithmetic and column specification. The same statement applies to the forward return. -/
theorem NativeEntry.demand (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (L : Pins.Layout) (slotted entry : Memory w) (base : ℕ)
    (native : NativeEntry a (pub 0).val controls axis R input
      (readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp))) (readings entry))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = a.records ∧
      readings slotted ((pub 0).val+72) = a.hostDirectory)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ a.header.header)
    (sameTeams : D.teams=L.teams) (fields : 0<D.fields) (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ a.maxRows) (room : a.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (inputLow : L.processors*L.stride ≤ a.pairBase) (sub : L.ibase+L.count ≤ a.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (place : BankPlacement D pp lp I cell id widths) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell widths c ≤ a.cellStride) :
    DemandInput a D pp lp (a.receivingOwner (pub 0).val axis R input) pub entry ∧
    (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  obtain ⟨_,_,actual⟩ := native.image
  exact DemandInput.of_publication a L slotted entry base _ pinFrame pointers native.low actual.hostRows low endRaw
    sameTeams fields tails rows room teams processors literal inputLow sub place bound fitBank

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeOriginalDirectory.lean
section

/-! # Retained original-description pairs at the entered signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Packing RoutingOutputs

/-- After grouping and host installation, each compact private pair retains
both original words, and every host entry gives its complete cell bank. -/
theorem NativeEntry.original_directory {w frame ctl R next origin : ℕ} {ar : CubeArena.Layout}
    {axis : Fin (ar.n+1)} {input after : ℕ → ℕ} (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (mid : Memory w)
    (entry : NativeEntry ar frame ctl axis R input (readings (Directory.ISA.publish mid frame next (D.directory pp lp))) after)
    (start : frame+112≤next) (scratch : next+7*D.candidates≤origin)
    (low : controlsBase origin ar.cables ar.cells D.entries (D.teams*D.sites)≤ar.header.header) :
    (∀ j : Fin D.entries, let raw := (bases origin ar.cables ar.cells D.entries).privatePairs
      after (raw+2*j.val)=readings mid (raw+2*j.val) ∧ after (raw+2*j.val+1)=readings mid (raw+2*j.val+1)) ∧
    ∀ c : Fin ar.cells, after (ar.hostDirectory+2*c.val+1)=ar.cellBank+c.val*ar.cellStride := by
  have preserved (z : ℕ) (lo : origin≤z) (hi : z<ar.header.header) : after z=readings mid z := by
    have length := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
    exact (entry.low z hi).trans (congrArg Fin.val (CableTriples.published_outside mid frame next (D.directory pp lp) z
      (by omega) (.inr (by omega))))
  constructor
  · intro j raw
    dsimp only [controlsBase,bases] at raw low
    have hj := j.isLt
    dsimp only [raw,bases]
    exact ⟨preserved _ (by omega) (by omega),preserved _ (by omega) (by omega)⟩
  · intro c
    obtain ⟨_,_,directory⟩ := entry.image
    simpa only [Nat.mul_comm 2 c.val] using (directory.hostRows c.val c.isLt).2

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeJointChoices.lean
section

/-! # Unique physical assignment recovered from actual owned-group returns

With the shared selector and crossing streams fixed, all teams' genuine
chronological private words determine one assignment. Re-executing that
assignment gives precisely the observed histories, final register banks and
memories, hence the physical lookup inputs for its private demand and supply
bits. A team owning both ends of a cut still executes both directed rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.TeamRowSources
open BorderVNP.Cube.Padding.Banks BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned DiagonalResidueRAM
open private owned_native from OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
open scoped Classical

variable {w n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {axis : Fin (n+1)} {select : Packet n d blocks → Selector n K h} {owner : Fin d → Team}

/-- Changing private words keeps the returned public setup valid, including all
routed crossing suffixes and both incident views, provided the common rows agree. -/
theorem setup_assignment {l : TeamRowPrepare.Layout} {select : Packet n l.d blocks → Selector n K h}
    {owner : Fin l.d → Team} {f₀ f : Assignment.Choices b s select axis owner} (code : Team ↪ ℕ)
    (packet single power base stop actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (pub : Arg → Word w) (initial : Memory w)
    (P : PhysicalSetup (l := l) (Assignment.bankData f₀ packet single) (code ∘ owner) power base stop actual claimed rows pub initial)
    (shared : ((nativeWordsEquiv b s select axis owner) f).1 = ((nativeWordsEquiv b s select axis owner) f₀).1) :
    PhysicalSetup (l := l) (Assignment.bankData f packet single) (code ∘ owner) power base stop actual claimed rows pub initial := by
  let A := Assignment.bankData f packet single
  have cross (a : Assignment.Choices b s select axis owner) (p : Symbols l.d) :
      (((nativeWordsEquiv b s select axis owner) a).1 p).val =
        commonCrossings b axis p select (Assignment.supplies a) (fun z => (Assignment.bankData a packet single).value z.1.val z.2) := by
    rw [nativeWordsEquiv_shared a p]
    exact congrArg (commonCrossings b axis p select (Assignment.supplies a))
      (funext (fun z => (SingleRowData.extendSlots_apply (fun k => Assignment.lookup a (.inl k)) z).symm))
  have seed : Seed A l power pub initial := ⟨P.seed.frame,P.seed.alphabet,P.seed.axis,P.seed.selectorCount,P.seed.loaded,P.seed.labels,P.seed.singles⟩
  have alloc : Allocation A l power base stop w := ⟨P.allocation.packets,P.allocation.singles,P.allocation.orderPackets,
    P.allocation.orderSingles,P.allocation.endFit,P.allocation.frame,P.allocation.header,P.allocation.declaration,
    P.allocation.owners,P.allocation.powers,P.allocation.views⟩
  refine ⟨seed,alloc,P.fits,P.fields,P.directory,P.owners,P.capacity,P.image,P.authentic,P.checker,P.labelsFit,
    P.packetFit,P.capFit,P.afterScratch,P.checkSafe,P.selectorWords,?_⟩
  intro p high own
  have equal := (cross f p).symm.trans ((congrArg (fun words : StrictCrossWords b s select axis => (words p).val) shared).trans (cross f₀ p))
  exact equal.symm ▸ P.crossingWords p high own

/-- Use all other public layout fields supplied by the team while fixing the
two shared dimensions required by its ownership enumeration. -/
def teamLayout (layout : Team → TeamRowPrepare.Layout) (code : Team ↪ ℕ) (d : ℕ) (t : Team) :=
  {layout t with d := d, teamID := code t}

variable (code : Team ↪ ℕ) (layout : Team → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Team → ℕ)
variable (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) (pub : Team → Arg → Word w)
variable (mac : Team → TeamOpcode.Macros w 8) (initialRegs : Team → Bank w) (initial : Team → Memory w)
variable (events : Team → List (TeamRAM.Event w)) (lastRegs : Team → Bank w) (lastMem : Team → Memory w)

/-- For fixed observed shared words, every tuple of actual returning owned-group
histories realizes exactly one distributed private assignment. All of its lookup
operands and private endpoint words occur in the actually returned memories. -/
theorem unique_assignment (observed : Assignment.Choices b s select axis owner)
    (setup : ∀ t, PhysicalSetup (l := teamLayout layout code d t) (Assignment.bankData observed (packet t) (single t))
      (code ∘ owner) (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t))
    (runs : ∀ t, Runs (pub t) (mac t) (ownedGroups n b h K s) (initialRegs t) (initial t) (events t) (lastRegs t) (lastMem t)) :
    ∃! f : Assignment.Choices b s select axis owner,
      ((nativeWordsEquiv b s select axis owner) f).1 = ((nativeWordsEquiv b s select axis owner) observed).1 ∧
        ∀ t, ((((nativeWordsEquiv b s select axis owner) f).2 t).val = (events t).flatMap TeamRAM.Event.choices) ∧
          Readback (l := teamLayout layout code d t) (Assignment.bankData f (packet t) (single t))
            (code ∘ owner) (power t) (base t) (stop t) (initial t) (lastMem t) := by
  let e := nativeWordsEquiv b s select axis owner
  let script (t : Team) := (events t).flatMap TeamRAM.Event.choices
  let length (t : Team) := (teamPrivateKeys b s select axis owner t).length
  let choices : TeamPrivateWords b s select axis owner := fun t =>
    ⟨ChoiceTape.segment (ChoiceTape.extend (script t)) 0 (length t),by simp [ChoiceTape.segment,length]⟩
  let f := e.symm ((e observed).1,choices)
  have ef : e f=((e observed).1,choices) := e.apply_symm_apply _
  have common := congrArg Prod.fst ef
  have each (t : Team) : ((e f).2 t).val=script t ∧
      Readback (l := teamLayout layout code d t) (Assignment.bankData f (packet t) (single t)) (code ∘ owner)
        (power t) (base t) (stop t) (initial t) (lastMem t) := by
    let L := teamLayout layout code d t
    let A := Assignment.bankData f (packet t) (single t)
    have geometry := setup_assignment (l := L) code (packet t) (single t) (power t) (base t) (stop t) (actual t) (claimed t)
      rows (pub t) (initial t) (setup t) common
    obtain ⟨xs,u,mu,canon,bits,_,read⟩ := native_run geometry (mac t) (initialRegs t)
    have tape := nativeWordsEquiv_teamRows code f t L rfl rfl (packet t) (single t)
    have hit := congrArg (fun z : StrictCrossWords b s select axis × TeamPrivateWords b s select axis owner => (z.2 t).val) ef
    have spelled : xs.flatMap TeamRAM.Event.choices = (choices t).val := bits.2.1.trans (tape.symm.trans hit)
    obtain ⟨rest,extra,agree⟩ := ChoiceTape.compatible (script t) (length t)
    have same := (congrArg (· ++ rest) spelled).trans agree
    obtain ⟨equal,_,terminal⟩ := unique_returns ((ownedGroups n b h K s).program_tag_native (owned_native ..)) canon (runs t) same
    exact ⟨tape.trans (bits.2.1.symm.trans (congrArg (List.flatMap TeamRAM.Event.choices) equal)),terminal ▸ read⟩
  refine ⟨f,⟨common,each⟩,?_⟩
  intro other yes
  exact e.injective (Prod.ext (yes.1.trans common.symm) (funext fun t => Subtype.ext ((yes.2 t).1.trans (each t).1.symm)))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeJointDictionary.lean
section

/-! # Equivalence between complete owned-group return tuples and private assignments

The shared row words are fixed first. The actual choices of every physical
team then determine exactly one routed assignment, and each assignment is
executed by precisely one tuple of returning native histories within the real
per-team tick bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned DiagonalResidueRAM
open private owned_native from OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
open scoped Classical

variable {w n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {axis : Fin (n+1)} {select : Packet n d blocks → Selector n K h} {owner : Fin d → Team}

variable (code : Team ↪ ℕ) (layout : Team → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Team → ℕ)
variable (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) (pub : Team → Arg → Word w)
variable (mac : Team → TeamOpcode.Macros w 8) (initialRegs : Team → Bank w) (initial : Team → Memory w)
variable (observed : Assignment.Choices b s select axis owner)

local notation "encoding" => nativeWordsEquiv b s select axis owner

/-- Assignment fiber for the observed common crossing suffixes. -/
abbrev Fiber := {f : Assignment.Choices b s select axis owner // (encoding f).1=(encoding observed).1}

/-- A complete tuple of actual native returns, retaining each team's
chronology, final bank and final memory. -/
abbrev Histories (n b h K s : ℕ) := (t : Team) →
  Evaluator.Returns (ownedGroups n b h K s) (pub t) (mac t) (initialRegs t) (initial t)

/-- The authenticated length-only setup and the actual common rows give the
full field-diagonal branch dictionary at the owned-group stage. Each private
assignment has its exact native tape, final lookup data and measured clock. -/
theorem assignment_dictionary
    (setup : ∀ t, PhysicalSetup (l := teamLayout layout code d t) (Assignment.bankData observed (packet t) (single t))
      (code ∘ owner) (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t)) :
    ∃ E : Fiber observed ≃ Histories pub mac initialRegs initial n b h K s, ∀ f t,
      let L := teamLayout layout code d t
      let a := Assignment.bankData f.val (packet t) (single t)
      let out := E f t
      TraceOK out.val.1 (((encoding f.val).2 t).val) out.val.1.length ∧
        traceCost out.val.1 ≤ 4+(ticks L (wordOwner (code ∘ owner)) (physicalCostAt L blocks b h K s axis)+11) ∧
        Readback (l := L) a (code ∘ owner) (power t) (base t) (stop t) (initial t) out.val.2.2 := by
  let Y := Histories pub mac initialRegs initial n b h K s
  have one (f : Fiber observed) (t : Team) :
      ∃ y : Evaluator.Returns (ownedGroups n b h K s) (pub t) (mac t) (initialRegs t) (initial t),
        let L := teamLayout layout code d t
        TraceOK y.val.1 (((encoding f.val).2 t).val) y.val.1.length ∧
          traceCost y.val.1 ≤ 4+(ticks L (wordOwner (code ∘ owner)) (physicalCostAt L blocks b h K s axis)+11) ∧
          Readback (l := L) (Assignment.bankData f.val (packet t) (single t)) (code ∘ owner) (power t) (base t) (stop t) (initial t) y.val.2.2 := by
    let L := teamLayout layout code d t
    have P := setup_assignment (l := L) code (packet t) (single t) (power t) (base t) (stop t) (actual t)
      (claimed t) rows (pub t) (initial t) (setup t) f.property
    obtain ⟨es,u,mu,run,ok,cost,read⟩ := native_run P (mac t) (initialRegs t)
    have tape := nativeWordsEquiv_teamRows code f.val t L rfl rfl (packet t) (single t)
    exact ⟨⟨(es,u,mu),run⟩,tape.symm ▸ ok,cost,read⟩
  choose send property using one
  have inj : Function.Injective send := by
    intro f g e
    apply Subtype.ext
    apply (encoding).injective
    apply Prod.ext (f.property.trans g.property.symm)
    funext t
    apply Subtype.ext
    have same := congrArg (fun z : Y => (z t).val.1.flatMap TeamRAM.Event.choices) e
    exact (property f t).1.2.1.symm.trans (same.trans (property g t).1.2.1)
  have onto : Function.Surjective send := by
    intro y
    obtain ⟨f,⟨common,scripts⟩,_⟩ := unique_assignment code layout packet single power base stop actual claimed rows pub mac
      initialRegs initial (fun t => (y t).val.1) (fun t => (y t).val.2.1) (fun t => (y t).val.2.2) observed setup (fun t => (y t).property)
    let a : Fiber observed := ⟨f,common⟩
    refine ⟨a,funext fun t => ?_⟩
    have word := (property a t).1.2.1.trans (scripts t).1
    obtain ⟨es,reg,mem⟩ := unique_returns ((ownedGroups n b h K s).program_tag_native (owned_native ..))
      (send a t).property (y t).property (congrArg (· ++ []) word)
    exact Subtype.ext (Prod.ext es (Prod.ext reg mem))
  exact ⟨Equiv.ofBijective send ⟨inj,onto⟩,property⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalHostReportRectangles.lean
section

/-! # Reading original host geometry through the planner's cable rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing CellAddressCircuit CellAddressPhysical VPVNP.VerifierNetwork

variable {s m m' n C d k w : ℕ} {σ : Type*} {F : Fields s m n C d k w σ}
    {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {cell : N.Site → Fin C}
    {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s} {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n}
    {x : σ → Bool}

/-- A native table represented after the checked cable reindexing still
represents the same original sparse identifiers. -/
theorem CellAddressPhysical.Represents.of_castCables (same : m=m')
    (h : Represents N cell aux sites (edges.trans (finCongr same).toEmbedding) ports (F.castRect rfl same) x) :
    Represents N cell aux sites edges ports F x := by
  subst m'
  exact h

namespace RoutingOutputs

open VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

/-- The complete physical geometry image before the canonical placement is
also the image of the original network rectangle. -/
theorem Image.of_castCables [Fintype σ] (same : m=m') {J A : ℕ} {old : Fin J → Fin s}
    {live : Fin A → Fin n} {origin : ℕ} {mem : ℕ → ℕ}
    (h : Image (F.castRect rfl same) old live x origin mem) : Image F old live x origin mem := by
  subst m'
  exact h

end RoutingOutputs
end Packing

end BorderVNP
end Computability
end OAI

end

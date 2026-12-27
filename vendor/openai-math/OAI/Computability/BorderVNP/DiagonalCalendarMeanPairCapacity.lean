-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
import OAI.Computability.BorderVNP.PackedLocatedEmitterOperands
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.DiagonalRoutedHostAtPacket
import OAI.Computability.BorderVNP.DiagonalSignedCorePacketOwners

set_option cleanup.letToHave false
set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalLocatedTableFront.lean
section

/-! # A located frozen packet pays its own pre-call route windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The before-and-route estimate on the chosen gate table at one admitted
length, before selecting its rows, declaration, chart or physical memory. -/
def LocatedTableFrontAt (degree fixed emitted H n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let teams := b.physical.teamsPred n
  let w := b.physical.word n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start (epochs s.τ n))
  let reserve := SeedPlan.profileReserve r n
  let windows := s.signedWindows degree (512*((cube.pred+1)+Tally.selectorWidth cube.pred cube.copies cube.h+1)) fixed emitted H n r
  ∀ (initial : StartupArena) (desc ceiling l size headerFactor tiles origins : ℕ)
    {install : ℕ → ℕ → Prop} (t : SeedPlan.LocatedFrozenTable reserve w ceiling n r (teams+1) tiles origins install),
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling t.outputs w t.directories
    cells≤t.outputs → dir.entries≤t.outputs →
    ∀ pp lp, ∀ axis : ℕ, ∀ after : ℕ → ℕ, let rows := dir.directory pp lp
      let ar := task.cube
      let table := ar.table initial.frame (rows.length+ar.header.d.choose 2)
      let labels := LabelIndex.layout initial.frame after
      ar.stop<2^w → labels.cells=ar.cells → labels.cableCount=ar.cables → labels.deliveryCount=rows.length → labels.labels=ar.alphabet →
      2048*(exterior ((s.τ:ℝ)/5) r n+(teams+1+1)^3+table.count+r+1)≤windows.core ∧
        GeometryAdviceRate.ticks ceiling reserve t.outputs w w+beforeDirectory (teams+1) dir.sites dir.entries+
          rawScheduleTicks ar initial.frame initial.broadcastBase axis teams rows.length after ≤ windows.before

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1400000 in
/-- The actual serialized and interpreted full gate packet bounds both its
arity and interpreter on this schedule, including appended projection banks. -/
theorem JointSchedule.eventually_located_table_front (degree fixed emitted H : ℕ) (phase : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop, LocatedTableFrontAt cube b degree fixed emitted H n := by
  filter_upwards [b.eventually_published_front_windows cube degree fixed emitted H phase,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n cost bits pos
  unfold LocatedTableFrontAt
  intro r teams w start cells reserve windows initial desc ceiling l size headerFactor tiles origins installer t dir task
    cellsOut entriesOut pp lp axis after rows ar table labels room hc he hr hl
  let P := RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (teams+1)
  have wordPos : 1≤w := (GeometryAdviceRate.indexWidths (stretch_one b.ρ n) pos).1.trans bits.1
  have out : t.outputs ≤ packetWords ceiling reserve t.outputs w*w := by
    have h : t.outputs≤t.outputs*w := Nat.le_mul_of_pos_right _ wordPos
    have h' : t.outputs*w ≤ packetWords ceiling reserve t.outputs w := by unfold packetWords; omega
    exact (h.trans h').trans (Nat.le_mul_of_pos_right _ wordPos)
  have cap : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ P := by
    rw [Nat.cast_mul]
    have col : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]
      exact Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have geo : (GeometryAdviceRate.ticks ceiling reserve t.outputs w w:ℝ) ≤ P :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans t.packet_bound)).trans cap
  have outCap : t.outputs≤⌈P⌉₊ := by
    have h := (Nat.cast_le.mpr (out.trans ((Nat.le_add_left _ _).trans t.packet_bound))).trans cap
    exact_mod_cast h.trans (Nat.le_ceil P)
  let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling t.outputs w w
  exact cost desc base reserve ceiling t.outputs w pp lp initial.frame initial.broadcastBase axis after room
    hc he hr hl outCap geo cellsOut entriesOut

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocatedTableArgument.lean
section

/-! # The argument charge for the two saved banks of the actual frozen table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit.TerminalCells

/-- The selected table pays the real installer's instruction count and all
argument and private-directory work of a native row image. These estimates
precede the choice of declaration, placement, local row data and pin. -/
def LocatedTableArgumentAt (n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let teams := b.physical.teamsPred n
  let w := b.physical.word n
  let reserve := SeedPlan.profileReserve r n
  let ext := exterior ((s.τ:ℝ)/5) r n
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let coeff := cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width
    (Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width)
  let budget := (s.chosenSignedWindows cube E n r).argumentsCalls
  ∀ (initial : StartupArena) (desc ceiling l size head tiles origins : ℕ)
    {install : ℕ → ℕ → Prop} (t : SeedPlan.LocatedFrozenTable reserve w ceiling n r (teams+1) tiles origins install),
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size head initial dir reserve ceiling t.outputs w t.directories
    let ar := task.cube
    ∀ (p d live controls powers : ℕ),
      t.outputs=signedGridOutputCount ar.cables ar.cells dir.entries live controls (CellPacketGeometry.Total p d) →
      powers≤r →
      ∀ pp lp (frame axis : ℕ) (after : ℕ → ℕ),
        let labels := LabelIndex.layout frame after
        let groups := LocalRow.weightLayout ar frame axis
        let allocation := LocalRow.teamLayout ar teams
        ar.stop<2^w → labels.cells=ar.cells → labels.cableCount=ar.cables →
        labels.deliveryCount=(dir.directory pp lp).length → labels.labels=ar.alphabet →
        fixed+argumentDirectory ar.cells dir.entries+
          32*descriptorTicks labels after (ar.alphabet-1) (ar.n+1) groups allocation+
          (82*labels.cableCount+coeff*(ar.alphabet^2+ext+1))+
          cellWork w (2^p+2^d) powers ext ≤ budget

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
/-- Increasing the common length threshold suffices for every published
memory at once. The native cell program and the phase meter use the same
fixed cube installer. -/
theorem JointSchedule.eventually_located_table_argument :
    ∀ᶠ n : ℕ in atTop, LocatedTableArgumentAt cube b n := by
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let F₀ := cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width
    (Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width)
  let visits := TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  filter_upwards [b.eventually_published_argument_window cube (E+2) fixed F₀ visits (le_refl _),
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n paid bits positive
  unfold LocatedTableArgumentAt
  intro r teams w reserve ext scale coeff budget initial desc ceiling l size head tiles origins install t dir task ar
    p d live controls powers shape slots pp lp frame axis after labels groups allocation stop hc he hr hl
  let P := RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (teams+1)
  have wordPos : 1≤w := (GeometryAdviceRate.indexWidths (stretch_one b.ρ n) positive).1.trans bits.1
  have cap : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ P := by
    rw [Nat.cast_mul]
    have col : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]
      exact Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have geo : (GeometryAdviceRate.ticks ceiling reserve t.outputs w w:ℝ)≤P :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans t.packet_bound)).trans cap
  let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling t.outputs w w
  exact paid desc base reserve ceiling w p d live controls pp lp frame axis powers after
    stop hc he hr hl wordPos (shape ▸ geo) slots

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFrontWindows.lean
section

/-! # The true route windows of the calendar’s selected deployed table -/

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
local_atom "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

local_atom "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "orig₁" => Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁
  ((located₁).raw.reserve ceiling₁).size (located₁).outputs (w₁)

open Packing.RoutingOutputs

open RoutingISA.Evaluator.ScheduleClock

attribute [local irreducible] Nat.clog

private theorem front_sizes {cables cells originals live controls packet tail total : ℕ}
    (count : total=TerminalCells.signedGridOutputCount cables cells originals live controls packet+tail) :
    cells≤total ∧ originals≤total := by unfold TerminalCells.signedGridOutputCount at count; omega

set_option maxHeartbeats 3800000 in
/-- The full located gate packet and the four words of the published demand
directory pay both route windows on the selected calendar task. The address
scale, header, and both projected banks precede the choice of any rows. -/
theorem SignedCalendarAt.frozenSites_front_windows (phaseDegree setupWork emitted vertices : ℕ)
    (front : LocatedTableFrontAt cube b phaseDegree setupWork emitted vertices (l+1))
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let ar := (task₁).cube
    let dir := dir₁
    let t := located₁
    let initial := initial₁
    let windows := scales.signedWindows phaseDegree (512*((cube.pred+1)+
      _root_.OAI.Computability.BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)) setupWork emitted vertices (l+1) r₁
    ∀ pp lp, ∀ axis : ℕ, ∀ after : ℕ → ℕ,
      let rows := dir.directory pp lp
      let tab := ar.table initial.frame (rows.length+ar.header.d.choose 2)
      let labels := _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.layout initial.frame after
      labels.cells=ar.cells → labels.cableCount=ar.cables → labels.deliveryCount=rows.length → labels.labels=ar.alphabet →
      2048*(X₁+(R₁+1+1)^3+tab.count+r₁+1)≤windows.core ∧
        GeometryAdviceRate.ticks (t.raw.reserve ceiling₁).size cap₁ t.outputs w₁ w₁+
          beforeDirectory (R₁+1) dir.sites dir.entries+
          rawScheduleTicks ar initial.frame initial.broadcastBase axis R₁ rows.length after ≤ windows.before := by
  intro ar dir t initial windows pp lp axis after rows tab labels hc he hr hl
  have level : (d₁)+1=CoverScale.initialDepth (Cube D) (r₁) (l+1) := Nat.sub_add_cancel (Nat.succ_pos _)
  obtain ⟨pack,shape⟩ := cal.locatedGateTable_shape grid qpos position initial
  have size := front_sizes shape
  have aligned := congrArg (fun d => CoverScale.sites (Cube D) (EnrichedOuter.depth S d T₁)) level.symm
  have cellFit := aligned.le.trans size.1
  have entryFit : dir.entries≤t.outputs := size.2
  have dirEq : dir=b.signedStartupDirectory (l+1) description := (grid.template_directory (pins₁) (geo₁)).2
  have actual := front initial description ceiling₁ l (size₁) header tiles J₁ t
  rw [←dirEq] at actual
  have room := (cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing).2.1
  rw [t.reserved_size]
  exact actual cellFit entryFit pp lp axis after room.ceiling hc he hr hl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarArgumentWindow.lean
section

/-! # The argument window on the calendar's two actual sorted packet banks -/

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
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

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
local_atom "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

open Packing.Inherited Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet TerminalCells
open Diagonal.CellEntries ParseBatchSort
local_atom "short₁" => 60*logWidth (r₁) (l+1)
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "live₁" => (R₁+1)*tiles
local_atom "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "num₁" => fun z : paid.Entry => cube.scalarNumber paid (.inl z)
local_atom "fmt₁" => Boundary.seedFormat tape₁ order₁ position copies₁

local_atom "shape₁" => boundaryShape S (d₁+1) T₁
local_atom "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local_atom "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local_atom "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local_atom "boxes₁" => scheduledBoxes dir₁ rfl num₁ grid.sites_pos
local_atom "priv₁" => FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local_atom "reports₁" => FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local_atom "tagCap₁" => ProgramSchemas.signedTagCapacity (e:=paid)
local_atom "marked₁" => BottomReports.BundleSort.markedDepth cells₁ J₁
local notation3 (prettyPrint := false) "tpl₁" "(" hs "," hf ")" => template sources₁ last₁ boxes₁ hs hf priv₁ reports₁

open RoutingISA.Evaluator.ScheduleClock _root_.OAI.Computability.BorderVNP.Cube

include grid in
/-- Recover the selected packet's tag bound directly from the calendar grid. -/
private theorem argumentPacketTags :
    (∀ j, ((sources₁).tags j).length≤tagCap₁) ∧ (∀ j, ((last₁).tags j).length≤tagCap₁) := by
  have literal := (grid.template_directory (pins₁) (geo₁)).1
  have inputs := grid.packet_inputs φ q adv c charge factor coeff cal.output tape₁ literal grid.link_eq.symm
    order₁ position description
  have bound := inputs grid.sites_pos
  dsimp only at bound
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at bound
  exact ⟨bound.2.2.2.2.choose,bound.2.2.2.2.choose_spec.choose⟩

private theorem slots_with_banks {a b e live words saved : ℕ} :
    signedGridOutputCount a b e live 37 words+saved =
      signedGridOutputCount a b e live (37+saved) words := by
  unfold signedGridOutputCount
  omega

/-- Once both numerical rates hold at the calendar length, every genuine
label directory of its deployed sparse emitter fits its argument window.
The two depths are fixed by the very template installed in the frozen
gate table, including its two original-bundle sort banks. -/
theorem SignedCalendarAt.frozenSites_argument_window
    (bound : LocatedTableArgumentAt cube b (l+1))
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    let ar := task.cube
    let dir := dir₁
    let tags := argumentPacketTags cal grid position
    let tpl := tpl₁(tags.1,tags.2)
    let powers := ar.teams*(task.p.parameters*Nat.clog 2 (r₁*(2*l+1)+1))
    let ext := exterior (ξ₁) (r₁) (l+1)
    let fixed := (CubeConstants.install task.id).slots
    let coeff := cubeCoefficient ar.n ar.b ar.h ar.K ar.s (Tally.argumentWidth ar.n ar.b ar.h ar.K ar.s)
    ∀ pp lp (frame axis : ℕ) (after : ℕ → ℕ),
      let labels := LabelIndex.layout frame after
      let groups := LocalRow.weightLayout ar frame axis
      let owners := LocalRow.teamLayout ar (R₁)
      labels.cells=ar.cells → labels.cableCount=ar.cables →
      labels.deliveryCount=(dir.directory pp lp).length → labels.labels=ar.alphabet →
      fixed+argumentDirectory ar.cells dir.entries+
        32*descriptorTicks labels after (ar.alphabet-1) (ar.n+1) groups owners+
        (82*labels.cableCount+coeff*(ar.alphabet^2+ext+1))+
        cellWork (w₁) (2^tpl.publicDepth+2^tpl.chunkDepth) powers ext ≤
          (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls := by
  intro task ar dir tags tpl powers ext fixed coeff pp lp frame axis after labels groups owners hc he hr hl
  have slots : powers ≤ r₁ := (rate l rfl chart reader chargeFit).1
  have endFit := (cal.frozenTask_room grid qpos position chart reader chargeFit).2.1
  have before : task.before.limit < 2^w₁ := (task.finish_word_room endFit).2.2.2
  have full : ar.stop ≤ task.before.limit := by
    change task.cube.stop ≤ task.before.limit
    apply le_trans _ (show task.before.start ≤ task.before.limit by rw [task.before.footprint]; omega)
    apply le_trans _ task.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have stop : ar.stop < 2^w₁ := full.trans_lt before
  have level : (d₁)+1=CoverScale.initialDepth (Cube D) (r₁) (l+1) := Nat.sub_add_cancel (Nat.succ_pos _)
  have cables : ar.cables=cables₁ := by
    change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _) =
      (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
    calc
      _ = (boundary S ((d₁)+1) T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) ((d₁)+1)) :=
        congrArg (fun start => (boundary S start T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) start)) level.symm
      _ = _ := by
        rw [←seedPortCount (D:=D) d₁,Nat.mul_assoc]
        rfl
  have cells : ar.cells=cells₁ :=
    congrArg (fun start => CoverScale.sites (Cube D) (EnrichedOuter.depth S start T₁)) level.symm
  have emit : (located₁).outputs=signedGridOutputCount cables₁ cells₁ J₁ live₁ 37
      (Total tpl.publicDepth tpl.chunkDepth)+(2^marked₁+2^marked₁) := rfl
  let t := located₁
  have shape : t.outputs = signedGridOutputCount ar.cables ar.cells dir.entries live₁
      (37+(2^marked₁+2^marked₁)) (Total tpl.publicDepth tpl.chunkDepth) := by
    rw [cells,cables]
    exact emit.trans slots_with_banks
  have dirEq : dir=b.signedStartupDirectory (l+1) description := (grid.template_directory (pins₁) (geo₁)).2
  have measured := bound initial₁ description ceiling₁ l (size₁) header tiles J₁ t
  rw [←dirEq] at measured
  exact measured tpl.publicDepth tpl.chunkDepth live₁ (37+(2^marked₁+2^marked₁)) powers shape slots
    pp lp frame axis after stop hc he hr hl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPlacementExtents.lean
section

/-! # The private placement extents for the installed calendar and its original rows -/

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
local_atom "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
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

set_option maxHeartbeats 3500000 in
/-- Each physical receiving cell pays for its own supplied words, the quadratic gap
and its resident original rows. The full scan of all original rows fits the same
numerical stride. Both statements use the actual installed sewn network. -/
theorem SignedCalendarAt.frozenSites_placement_extents
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    (task₁).cube.cellStride = 3*(r₁*(l+1))^2+1 ∧
      ∀ c, (Packing.CellAddresses.suppliedSize (netAt[values,history]) (cellsAt[values,history]) c+
        (task₁).p.privateGap+(∑ j : Fin J₁,
          if (cellsAt[values,history]) ((hostsAt[values,history]) j)=c then description else 0)
          ≤ (task₁).cube.cellStride) ∧
        Packing.CellAddresses.suppliedSize (netAt[values,history]) (cellsAt[values,history]) c+
          (task₁).p.privateGap+J₁*description ≤ 3*(r₁*(l+1))^2+1 := by
  refine ⟨rfl,?_⟩
  have loads : (plan₁).SewnCellLoads grid.count ℓ₁ := by rw [←grid.link_eq]; exact grid.cellLoads _ _
  exact (plan₁).frozen_signed_placement_extents (prog₁) (geo₁).fits cal.frozenWitness position tag₁
    sites₁ edges₁ ports₁ values x₁ free₁ grid.count loads history owners₁ (hostsAt[values,history])
    (fun n small => grid.placementSpan ((l+1)^2) n le_rfl small)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarIssuedFrontWindow.lean
section

/-! # Native demand rows and both front windows of the issued calendar history -/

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


local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁)
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local_atom "forward₁" => wiringWith prog₁ program₁ blank₁ pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "free₁" => (blank₁).enrichedFree (prog₁) (program₁) (l+1) ec₁ ℓ₁
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  FieldExport.finalLayout (fieldSewParams forward₁ axes d₁)
    (GridHosts.attachedHosts forward₁ Fintype.card_pos grid.count (Shortening.Adaptive.flattenPack T₁ (stageAt[v,h]).pack).layout)
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)

open Packing.RoutingOutputs RoutingISA.Evaluator.ScheduleClock

local_atom "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (cal.frozenLayout chart reader chargeFit).header
local_atom "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local_atom "X₁" => TeamScales.exterior ξ₁ r₁ (l+1)
local_atom "cap₁" => SeedPlan.profileReserve r₁ (l+1)
local_atom "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) r₁ (l+1)
local_atom "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local_atom "args₁" => _root_.OAI.Computability.BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local_atom "finish₁" => cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width args₁
local_atom "read₁" => _root_.OAI.Computability.BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

local_atom "public₁" => ⌈publicWork (cube.pred+1) scales.α r₁ (l+1) (R₁+1)⌉₊
local_atom "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α ξ₁ r₁ (l+1) (R₁+1)⌉₊
local_atom "route₁" => 512*(cube.pred+1+_root_.OAI.Computability.BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)

attribute [local irreducible] Nat.clog Fintype.card Finset.univ

set_option maxHeartbeats 3600000 in
/-- On the original issued history, the seven-word directory and its actual post-publication
layout determine the core and preparation charges on the chosen calendar. -/
theorem SignedCalendarAt.frozenSites_issued_front_window
    (front : LocatedTableFrontAt cube b (E+2) fixed₁ finish₁ read₁ (l+1))
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (hist : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let N := netAt[values,hist]
    let cell := cellsAt[values,hist]
    let old := hostsAt[values,hist]
    let dir := dir₁
    let task := task₁
    let ar := task.cube
    let tab := located₁
    let initial := initial₁
    let live := Function.Embedding.refl (Fin (R₁+1) × Fin tiles)
    let cost := uniformWindows r₁ (R₁+1) X₁ public₁ local₁ route₁ fixed₁ finish₁ read₁
    ∀ {ne np : ℕ} (edge : N.Edge ↪ Fin ne) (port : (Fin (R₁+1) × Fin tiles) ↪ Fin np)
      (axis : ℕ) (after : ℕ → ℕ),
      let layout := _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.layout initial.frame after
      let rows := NativeDemands.rows N cell edge port dir old live task.p.privateGap
      layout.cells=ar.cells → layout.cableCount=ar.cables → layout.deliveryCount=rows.length → layout.labels=ar.alphabet →
      2048*(X₁+(R₁+1+1)^3+(rows.length+ar.header.d.choose 2)+r₁+1)≤cost.core ∧
        GeometryAdviceRate.ticks (tab.raw.reserve ceiling₁).size cap₁ tab.outputs w₁ w₁+
          beforeDirectory (R₁+1) dir.sites dir.entries+
          rawScheduleTicks ar initial.frame initial.broadcastBase axis R₁ rows.length after≤cost.before := by
  intro N cell old dir task ar tab initial live cost ne np edge port axis after layout rows hc he hr hl
  let pp := NativeDemands.privatePair N cell edge port dir old live task.p.privateGap
  let lp := NativeDemands.livePair N cell edge port dir old live task.p.privateGap
  have bound := cal.frozenSites_front_windows grid qpos position chart reader chargeFit (E+2) fixed₁ finish₁ read₁
    front routing pp lp axis after hc he hr hl
  have selected : scales.signedWindows (E+2) route₁ fixed₁ finish₁ read₁ (l+1) r₁ = cost := by
    dsimp only [cost,EpochScales.signedWindows]
    rw [(b.sizes (Nat.succ_pos l)).1]
  rw [←selected]
  exact bound

set_option maxHeartbeats 3600000 in
/-- The same physical stride bounds each cell's private tail and the global original-row
scan. The live and private pair addresses used by the scan fit the hardware word. -/
theorem SignedCalendarAt.frozenSites_issued_placement_bounds
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (hist : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let N := netAt[values,hist]
    let cell := cellsAt[values,hist]
    let old := hostsAt[values,hist]
    let dir := dir₁
    let task := task₁
    let ar := task.cube
    let tab := located₁
    let initial := initial₁
    let origin := Allocation.dest (initial.next+7*dir.candidates) cap₁ ceiling₁ tab.outputs w₁
    let pl := privateLayout initial.frame origin ar.cables ar.cells dir.entries dir.description task.p.privateGap
    let ports := bases origin ar.cables ar.cells dir.entries
    (∀ c, Packing.CellAddresses.suppliedSize N cell c+task.p.privateGap+
      (∑ j, if cell (old j)=c then dir.description else 0)≤ar.cellStride) ∧
      (∀ c, Packing.CellAddresses.suppliedSize N cell c+task.p.privateGap+dir.entries*dir.description≤ar.cellStride) ∧
      controlsBase origin ar.cables ar.cells dir.entries (dir.teams*dir.sites)+8<2^w₁ ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound dir pl.raw ports.livePairs ar.cellStride)<2^w₁ := by
  intro N cell old dir task ar tab initial origin pl ports
  have loads : (plan₁).SewnCellLoads grid.count ℓ₁ := by rw [←grid.link_eq]; exact grid.cellLoads _ _
  have installed := ((plan₁).frozen_leaf_installed tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁ values x₁).trans
    (SewnTape.native_grid_installed order₁ position prog₁ program₁ blank₁ (geo₁).fits)
  have aligned := enrichedBlockHosts_attached forward₁ axes d₁ order₁ position grid.count (plan₁).compiled.machine (seed₁[values]) installed hist
  have prepared := (plan₁).frozen_signed_placement_extents prog₁ (geo₁).fits cal.frozenWitness position tag₁
    sites₁ edges₁ ports₁ values x₁ free₁ grid.count loads hist owners₁ old
    (fun n small => grid.placementSpan ((l+1)^2) n le_rfl small)
  have cells (c) : (Packing.CellAddresses.suppliedSize N cell c+task.p.privateGap+
      (∑ j, if cell (old j)=c then dir.description else 0)≤ar.cellStride) ∧
      Packing.CellAddresses.suppliedSize N cell c+task.p.privateGap+dir.entries*dir.description≤ar.cellStride := by
    dsimp only [N]
    rw [aligned]
    exact prepared c
  obtain ⟨_,_,ctl,words,_⟩ := cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing
  have headerFit : ar.header.header<2^w₁ := (cal.frozenControlFormats grid qpos position chart reader chargeFit).2.2.1
  rw [tab.reserved_size] at ctl words
  refine ⟨fun c => (cells c).1,fun c => (cells c).2,?_,words⟩
  have fields : controlsBase origin ar.cables ar.cells dir.entries (dir.teams*dir.sites)+37≤ar.header.header := ctl
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarEarlyHistoryWidth.lean
section

/-! # The initial physical network of an issued calendar history -/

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
set_option maxHeartbeats 5000000
attribute [local irreducible] Nat.clog Fintype.card Finset.univ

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
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val

local_atom "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁)
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local_atom "originalWire" => wiringWith (prog₁) (program₁) blank₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local_atom "outside" => TeamScales.exterior ξ₁ r₁ (l+1)

/-- The native source rows on the initial physical wiring use the original
terminal block hosts. The sparse width of their crossings therefore fits the chosen
exterior clock. -/
theorem SignedCalendarAt.frozenEarlyHistoryWidth
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let state := stageAt[values,history]
    let before := (Shortening.Adaptive.flattenPack T₁ state.pack).layout
    let attached := GridHosts.attachedHosts originalWire Fintype.card_pos grid.count before
    let params : FieldExport.Params := ⟨R₁,r₁,(originalWire).program.length+(cutWidth (l+1)+extra₁),
      ℓ₁,GridHosts.inputBlockWidth r₁ (l+1) axes d₁,tiles⟩
    let net := FieldExport.finalLayout params attached
    let cell := fun v : net.Site => owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) (state.route.origin v))
    intercellWidth net cell ≤ 2*(R₁+1)*outside := by
  intro state before attached params
  have installed := ((plan₁).frozen_leaf_installed tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
    values x₁).trans (CellEntries.SewnTape.native_grid_installed (R:=R₁) (r:=r₁) (copies:=copies₁) (pins:=pins₁)
      order₁ position prog₁ program₁ blank₁ (geo₁).fits)
  have same := enrichedBlockHosts_attached originalWire axes d₁ order₁ position grid.count
    (plan₁).compiled.machine (seed₁[values]) installed history
  let literal := (blank₁).enrichedFree prog₁ program₁ (l+1) ec₁ ℓ₁
  have widths : (plan₁).SewnWidths grid.count ℓ₁ outside (1/2) :=
    (congrArg (fun link => (plan₁).SewnWidths grid.count link outside (1/2)) grid.link_eq).mp
      (routing.sewn header Q (plan₁)).choose_spec
  have sparse := (plan₁).frozen_signed_intercell_width prog₁ (geo₁).fits cal.frozenWitness position tag₁
    sites₁ edges₁ ports₁ values x₁ literal grid.count widths history owners₁
  dsimp only [attached]
  rw [same]
  exact sparse.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2)))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFrontRates.lean
section

/-! # Uniform route and header bounds on each selected calendar reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Epoch Packing Diagonal.ExternalSew PackedHistoryCircuit.Normalized
open Filter TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator.ScheduleClock
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar Cover

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) {hm : 0 < m} {adv : ℕ → ℕ}

/-- The actual common-header width and the native path estimate for all readers of this batch. -/
def CalendarPrefixRatesAt (c charge n : ℕ) : Prop :=
  CoreAt scales.α ((scales.τ:ℝ)/5) n ∧
      ∀ {l : ℕ}, n=l+1 → ∀ {header C A₀ a B₀ b₀ J j coeff addr power cut factor : ℕ}
        (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
        {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
        (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
          (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
          (adv (adviceScale b.σ b.ρ (l+1))+6))
        (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge),
        ((cal.frozenLayout chart reader chargeFit).header:ℝ) ≤ stretch b.ρ (l+1)*((l+1:ℕ):ℝ)^(24/25:ℝ)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 500000 in
/-- One cutoff controls the true link header and the route evaluator for all physical
calendar readers at every later length. -/
theorem JointSchedule.eventually_calendar_prefix_rates (poly : PolynomiallyBounded adv) (c charge : ℕ) :
    ∀ᶠ n : ℕ in atTop, CalendarPrefixRatesAt cube b φ q (hm:=hm) (adv:=adv) c charge n := by
  have positive : 0 < (scales.α:ℝ) := by exact_mod_cast scales.alpha_pos
  have route := eventually_core_at (α:=(scales.α:ℝ)) (ξ:=(scales.τ:ℝ)/5) (by linarith [scales.tau_small])
  filter_upwards [route,b.eventually_common_route_header (aux:=φ ∘ cube.table) (q:=q) cube adv poly c charge] with n core fit
  unfold CalendarPrefixRatesAt
  refine ⟨core,?_⟩
  intro l eqn header C A₀ a B₀ b₀ J j coeff addr power cut factor cal ord common chart prime alg reader chargeFit
  subst n
  rw [(cal.frozenLayout_fields chart reader chargeFit).1]
  exact (fit.2 chart reader chargeFit).2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenExecutionRange.lean
section

/-! # A common length threshold for the signed processor's public and private runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch Cover ExternalSew PackedHistoryCircuit.Normalized SelectedSchedule VPVNP TeamScales
open Packing.DeckGrid Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Packing TeamContraction.ProcessorSlots
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k header : ℕ) {hm : 0 < m}

local_atom "slots₁" => (CubeConstants.install (cube.cubeID G)).slots
local_atom "arguments₁" =>
  Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local_atom "finish₁" =>
  ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width arguments₁
local_atom "reader₁" =>
  Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

/-- The same length serves the original signed grid, the two marked sort
banks, the actual argument construction and every charged residue reader. -/
structure FrozenExecutionAt (n : ℕ) : Prop where
  grid : LocatedSignedGridAt cube b header n
  front : LocatedTableFrontAt cube b (E+2) slots₁ finish₁ reader₁ n
  routing : LocatedFrozenRoutingAt cube b φ q adv c k n
  arguments : LocatedTableArgumentAt cube b n
  startup : CalendarPrefixRatesAt cube b φ q (hm:=hm) (adv:=adv) c k n
  post : CalendarPostRateAt cube b φ q adv c k n
  dictionary : CubeConstants.valueBound (cube.cubeID G) < 2^(b.physical.word n)
  funding : FrozenPrivateFundingAt cube b header n
  scanner : ∀ l size (initial : StartupArena) (dir : Directory.Layout)
        (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
      task.p.siteWidth ≤ b.physical.word n ∧ task.p.siteWidth + task.p.bodyCap < 2^b.physical.word n

  bundleSortRoom : let r := stretch b.ρ n
      let T := epochs scales.τ n
      let d := CoverScale.initialDepth (Epoch.Cube D) r n-1
      let axes := Fintype.card (Epoch.Cube D)
      let J := (epochCopies S)^T*GridHosts.tileCount axes d
      let copies := width n scales.α
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      ∀ w ≥ 60*logWidth r n, ∀ cells ≤ r*n,
        copies < 2^w ∧ cap < 2^w ∧ desc < 2^w ∧ 2^Nat.clog 2 J*desc < 2^w ∧
          cells < 2^(60*logWidth r n) ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ 2^w

/-- Choose the common threshold before the field chart, team, residue input
or returned history. The phase coefficients are those of the signed calendar. -/
theorem JointSchedule.eventually_frozen_execution_windows (poly : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, FrozenExecutionAt cube b φ q adv c k header (hm:=hm) n := by
  filter_upwards [b.eventually_located_signed_grid cube header,
    b.eventually_located_table_front cube (E+2) slots₁ finish₁ reader₁ le_rfl,
    b.eventually_located_frozen_routing cube φ q adv c k poly,b.eventually_located_table_argument cube,
    b.eventually_calendar_prefix_rates cube φ q (hm:=hm) poly c k,
    b.eventually_calendar_post_rate cube φ q adv c k poly,b.eventually_signed_dictionary_values G cube,
    b.eventually_frozen_private_funding cube header ((show E+2 ≤ 5*(E+2) by omega).trans (le_max_left _ _)),
    b.eventually_frozen_report_scanner_room cube header,b.eventually_signed_bundle_sort_room header]
    with n grid front routing arguments prefixRate postRate dictionary funding scanner bundleSort
  exact ⟨grid,front,routing,arguments,prefixRate,postRate,dictionary,funding,scanner,bundleSort⟩

/-- For one fixed shortening, select the cube, the actual word and gate
budgets, and a single batch before the field reader. After the advice bound
is given, one length threshold provides the numbered source and the measured
execution windows together. -/
theorem exists_frozen_execution_calendar (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) :
    ∃ cube : FixedCube K, 1 ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∃ scales : EpochScales S (cube.pred+1) 1, ∃ C p coeff A₀ a B₀ b₀ J j : ℕ,
    let g := Fintype.card (G.Entry ⊕ Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) 0
    ∃ b : JointSchedule.{0} scales 2 (max (5*3) p) 1 3076 (breadth+10) 1,
      ∀ cut : ℕ, ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm 8 C A₀ a B₀ b₀ J j coeff addr pow cut f c k factor n ∧
        FrozenExecutionAt cube b φ q f c k 8 (hm:=hm) n := by
  obtain ⟨_,cube,dimension,S,source,chooseScale⟩ := exists_chosen_signed_calendar G φ q hm 1
  obtain ⟨scales,C,p,chooseCoefficient⟩ := chooseScale 1
  obtain ⟨coeff,chooseBatch⟩ := chooseCoefficient 1
  obtain ⟨A₀,a,B₀,b₀,J,j,select⟩ := chooseBatch 0 0 0 0
  obtain ⟨b,_,lengths⟩ := select 1 zero_lt_one
  refine ⟨cube,dimension,S,source,scales,C,p,coeff,A₀,a,B₀,b₀,J,j,b,?_⟩
  intro cut f hf c k factor
  obtain ⟨addr,pow,selected⟩ := lengths cut f hf c k factor
  refine ⟨addr,pow,?_⟩
  filter_upwards [selected,b.eventually_frozen_execution_windows cube φ q f c k 8 (hm:=hm) hf]
    with n calendar windows
  exact ⟨calendar,windows⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarMeasuredPreparedColumn.lean
section

/-! # The measured continuation and reached preparation of a calendar column

One junction of the physical execution fixes the native calls, the inverse
of the joint routed preparation, and the report directory address on every
team of the live column. -/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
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

local_atom "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "frameEntries(" vs ")" =>
  cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit vs

universe u
/-- Supply the original inverse and the actual common address of its
directory. Each later check retains the same indexed inputs. -/
private def applyPreparationAtAddress {Preparation Fields : Type} {teams : ℕ}
    {Required : Preparation → (Fields → Fin teams → ℕ) → Type u}
    (request : (p : Preparation) → (base : Fields → Fin teams → ℕ) → Required p base)
    (p : Preparation) (address : ℕ) : PSigma (fun Remaining : Type u => Remaining) :=
  ⟨Required p (fun _ _ => address), request p (fun _ _ => address)⟩

attribute [local irreducible] applyPreparationAtAddress

set_option cleanup.letToHave false in
set_option maxHeartbeats 6000000 in
/-- The measured continuation accepts its true prepared fields and advances
to the allocated directory for the original team call. -/
private noncomputable def measuredPreparedDispatch
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks oper.grid qpos position chart reader chargeFit values h (frameEntries(values)) i hist claim) : PSigma (fun Requests : Type _ => Requests) :=
  let run := fun measured source =>
    let next := cal.frozenNativeNext oper.grid qpos position chart reader chargeFit (fullPin h) measured source
    let preparation := cal.frozenIssuedPreparationOfCandidates oper.grid qpos position chart reader chargeFit
      values h (frameEntries(values)) valid measured source
    let column := @SignedCalendarAt.issuedFrozenColumn D «m» _ F K _ _ paid S cube extra E p Q breadth sourcePower
      scales b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor l
      cal oper.grid qpos position ord common chart _ _ reader chargeFit values h next
    (@applyPreparationAtAddress _ _ _ _ column preparation.val (selectedTask).before.limit).2
  ⟨_,run⟩

/-- Use this column's original measured calls and reconstructed preparation
at its allocated address, before reading the owner table and issued reports. -/
noncomputable def SignedCalendarAt.measuredPreparedColumn
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks oper.grid qpos position chart reader chargeFit values h (frameEntries(values)) i hist claim) :=
  (measuredPreparedDispatch cal oper qpos position chart reader chargeFit values h valid).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarMeanPairCapacity.lean
section

/-! # The ordered-pair capacity on the selected native report roster -/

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

private def capacityEvidence {P : Prop} (h : P) : PSigma fun q : Prop => q := ⟨P,h⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private noncomputable def calendarMeanCapacity (values : matrices) (hist : histAt(values)) : PSigma fun q : Prop => q :=
  capacityEvidence <| (plan₁).signedCore_meanPairCapacity (R:=R₁) (r:=r₁) (pins:=pins₁) (link:=ℓ₁) (k:=l) (d:=d₁)
    (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1) (s:=size₁) (copies:=copies₁)
    (T:=T₁) (header:=header) (work:=Q) prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ values
    words (leafAt(values)).property free₁ grid.count
    (bounds).2.1 hist cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p.privateGap

/-- The crossing bits of the original native row list fit the selected signed
packet at every ordered pair of its actual mean-packed labels. -/
theorem SignedCalendarAt.frozenSites_meanPairCapacity (values : matrices) (hist : histAt(values)) :
    (calendarMeanCapacity cal grid qpos position chart reader chargeFit values hist).1 :=
  (calendarMeanCapacity cal grid qpos position chart reader chargeFit values hist).2

set_option cleanup.letToHave false in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private noncomputable def calendarMeanCapacityForOrder (values : matrices) (hist : histAt(values))
    (free : Fin (R₁+1) → Fin r₁ → Fin extra₁ → Bool) (gap : ℕ) : PSigma fun q : Prop => q :=
  capacityEvidence <| (plan₁).signedCore_meanPairCapacityForOrder (R:=R₁) (r:=r₁) (pins:=pins₁) (link:=ℓ₁) (k:=l) (d:=d₁)
    (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1) (s:=size₁) (copies:=copies₁)
    (T:=T₁) (header:=header) (work:=Q) prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ values
    words (leafAt(values)).property free grid.count
    (bounds).2.1 hist cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    gap

/-- Every cable enumeration of the actual native row list fits the signed
packet. The public field bits and private gap come from the calling layout. -/
theorem SignedCalendarAt.frozenSites_meanPairCapacityForOrder (values : matrices) (hist : histAt(values))
    (free : Fin (R₁+1) → Fin r₁ → Fin extra₁ → Bool) (gap : ℕ) :
    (calendarMeanCapacityForOrder cal grid position values hist free gap).1 :=
  (calendarMeanCapacityForOrder cal grid position values hist free gap).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

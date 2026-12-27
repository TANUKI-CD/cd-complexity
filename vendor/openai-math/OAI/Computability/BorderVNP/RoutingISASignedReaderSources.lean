-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.TransmissionCost

-- OAI/Computability/BorderVNP/DiagonalReservedGeometryClock.lean
section

/-! # The reserved sparse geometry at the chosen joint batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}


/-- Combine the charged augmented history, the reserved profile and the terminal
routing-row polynomial on the same actual branch. A public projection charged
to the history can occur in the emitter through the fixed multiplier Q. -/
theorem JointSchedule.eventually_reserved_geometry_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let t := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start t)
      let J := (epochCopies S)^t*V
      let rows := routingRows (boundary S start t) cells J (R*V)
      let reserve := SeedPlan.profileReserve r n
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
        history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree →
        let table := geometryTable history order fit emit x
        let ceiling := geometryGateCeiling U degree r n
        let bits := packetWords ceiling reserve o field*w
        table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
        (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ) <
          (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power (2*(U+8)) (by positivity),
    eventually_compiled_dimensions S s,eventually_ge_atTop 1] with n clock dimensions hn
  intro r w R start V t cells J rows reserve X Y P _ _ _ active o field mult hist ord fit emit x fieldPos paid cost table ceiling bits
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := stretch_one b.ρ n
  have rr := (dimensions r hr).2.1
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at count
  rw [← count] at rr
  have rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) := rr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (Nat.cast_nonneg r))
  obtain ⟨rawSize,reservedSize,size⟩ := geometry_reserve_components hn hr hist ord fit emit x paid rowFit cost
  exact ⟨rawSize,reservedSize,clock fieldPos (Nat.le_refl ceiling) size⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeGeometryWindow.lean
section

/-! # The physical word clock available to the selected public output frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Epoch Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open SelectedSchedule EnrichedOuter VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

/-- The outcome of lowering, ceiling-padding, evaluating and writing one
specific geometry frame. The word width is the width used by the native
interpreter, including both sorted original-bundle banks when present. -/
def NativeGeometryReceipt {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P]
    {o active field : ℕ} (U degree n r w teams tiles origins : ℕ)
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin field)) (x : X → Bool) : Prop :=
  let reserve := SeedPlan.profileReserve r n
  let table := geometryTable history order fit output x
  let ceiling := geometryGateCeiling U degree r n
  let bits := packetWords ceiling reserve o field*w
  table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
    (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks origins teams tiles:ℕ) <
      (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
    GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ)

/-- The schedule supplies this numerical bound for every finite DAG on this
particular length, teams, original sites, and physical word width. -/
def NativeGeometryWindow (U degree n r w teams tiles origins rows : ℕ) : Prop :=
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o mult : ℕ}
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin w)) (x : X → Bool),
    1 ≤ w → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
    history.size+output.size+o*w ≤ mult*history.size+U*rows*(logWidth r n)^degree →
    NativeGeometryReceipt U degree n r w teams tiles origins history order fit output x

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a x E dlog Q A B j : ℕ} {scale : EpochScales S a x}

/-- The numerical window for the *chosen* physical sites and actual number
of original bundles. Its constant precedes all geometry runs and field data. -/
theorem JointSchedule.eventually_native_geometry_window (b : JointSchedule scale (E+1) dlog Q A B j)
    (U degree : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) d
      let T := epochs scale.τ n
      let C := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let R := b.physical.teamsPred n+1
      let J := (fan S)^T*tiles
      let rows := routingRows (boundaryShape S (d+1) T) C J (R*tiles)
      NativeGeometryWindow U degree n r (b.physical.word n) R tiles J rows := by
  filter_upwards [b.eventually_reserved_geometry_charge degree U power] with n clock
  intro r d tiles T C R J rows
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := Nat.sub_add_cancel (by change 1 ≤ start; exact Nat.succ_pos _)
  have card : tiles=CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  change NativeGeometryWindow U degree n r (b.physical.word n) R tiles ((fan S)^T*tiles)
    (routingRows (boundaryShape S (d+1) T) (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((fan S)^T*tiles) (R*tiles))
  rw [card,level]
  intro X Y P _ _ _ active o mult history order fit output x hw paid bound
  exact clock history order fit output x hw paid bound

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChargedSignedPacket.lean
section

/-! # Installing the charged physical geometry table on the signed evaluation branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover VPVNP BurstRAM VerifierNetwork Packing ExternalSew TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction TeamContraction.ProcessorSlots JointHeader RoutingISA GeometryAdvice GeometryAdviceRate
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

/-- Literal separation, allocation and branch time for a specified raw gate
count, padded size and word interface on the fixed signed site. -/
def SignedTableStartupAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor n raw gates ceiling o field desc : ℕ) : Prop :=
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n
      let ξ := (s.τ:ℝ)/5
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let cap := declarationCap cube.pred (alphabet s.α n)
        (blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b) ((alphabet s.α n)^(cube.pred+1))) cube.b cube.h cube.width
      let input := adv (adviceScale b.σ b.ρ n)
      let first := freeStartWith physical r 32 64 W n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (input+6)),
        reader.charge ≤ c*(input+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred (alphabet s.α n) cap (R+1) dim (b.physical.tally n)
        let arena : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let ell := stripeWidth (packetWords gates reserve o field*W) r
        let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
        let fresh := arena.next+7*dir.candidates
        raw ≤ ceiling ∧ gates = ceiling ∧ reader.packetBitCount ≤ r ∧ 0 < len ∧
          JointRoom dir first free (signedBootStripe first) (Allocation.stripe fresh reserve gates o field (lit/4) ell) ∧
          Allocation.stop fresh reserve gates o field W < 2^W ∧
          ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame : ℕ), f.Fits W frame →
            f.processors = r → f.teams = R+1 → f.link = TeamScales.link ξ (R+1) n →
            factor*(jointBudget (reader.packetAt loc).bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*lit)+1)+
              GeometryAdviceRate.ticks gates reserve o field W)) ≤ TeamScales.ticks ξ r n

/-- Every concrete evaluator receipt on this length supplies the matching
reader installation for the original output arity and descriptor address. -/
def SignedReaderInstallAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor degree U n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let W := b.physical.word n
  let reserve := SeedPlan.profileReserve r n
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field scanTeams scanSites scanEntries : ℕ}
    (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool), 1 ≤ field →
    NativeGeometryReceipt U degree n r W scanTeams scanSites scanEntries hist order fit emit x →
    ∀ desc : ℕ, let ceiling := geometryGateCeiling U degree r n
      let table := geometryTable hist order fit emit x
      SignedTableStartupAt (aux:=aux) (q:=q) cube b physical adv c k factor n
        table.size (table.reserve ceiling).size ceiling o field desc

/-- Use the exact measured gate table as the parameter of its physical reader
deployment. The delivery bounds in the receipt may have counted any number
of scan rows, as the placement needs only the paid table evaluation and writes. -/
theorem SignedReaderInstallAt.startup {b : JointSchedule.{0} s (E+1) dlog Q A B j}
    {physical : UniversalMachine.Program} {adv : ℕ → ℕ} {c k factor degree U n : ℕ}
    (h : SignedReaderInstallAt (aux:=aux) (q:=q) cube b physical adv c k factor degree U n)
    {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field scanTeams scanSites scanEntries : ℕ}
    (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active)
    (fit : active ≤ SeedPlan.profileReserve (stretch b.ρ n) n)
    (emit : Frame ((X ⊕ Fin (SeedPlan.profileReserve (stretch b.ρ n) n)) ⊕ P) (Fin o × Fin field))
    (x : X → Bool) (fieldPos : 1 ≤ field) (desc : ℕ)
    (receipt : NativeGeometryReceipt U degree n (stretch b.ρ n) (b.physical.word n)
      scanTeams scanSites scanEntries hist order fit emit x) :
    let raw := geometryTable hist order fit emit x
    let ceiling := geometryGateCeiling U degree (stretch b.ρ n) n
    SignedTableStartupAt (aux:=aux) (q:=q) cube b physical adv c k factor n
      raw.size (raw.reserve ceiling).size ceiling o field desc := by
  exact h hist order fit emit x fieldPos receipt desc

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
/-- Install the very same true table, header, program, literal, common field
packet and free description directory when the evaluator returns its measured
receipt. The share includes the actual lower-memory geometry endpoint. -/
theorem JointSchedule.eventually_install_signed_receipts (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv)
    (c k factor degree U : ℕ) (deg : E+2 ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, SignedReaderInstallAt (aux:=aux) (q:=q) cube b physical adv c k factor degree U n := by
  filter_upwards [b.eventually_common_route_header (aux:=aux) (q:=q) cube adv poly c k,
    b.eventually_signed_profile_placement cube deg physical,
    b.eventually_signed_profile_clock (aux:=aux) (q:=q) adv poly c k factor,
    b.physical.eventually_nativePackets (G:=e) (aux:=aux) (q:=q) adv poly c k 1]
    with n header place clock short
  unfold SignedReaderInstallAt
  intro r₀ W₀ reserve₀ X Y P _ _ _ active o field scanTeams scanSites scanEntries hist order fit emit x fieldPos receipt
    desc ceiling source
  unfold SignedTableStartupAt
  intro r W R ξ link lit start V T entries reserve cap input first free l size ord common chart _ _ reader small
    dim len arena ell dir fresh
  let table := source.reserve ceiling
  have gates : table.size=ceiling := receipt.2.1
  have tablePaid : GeometryAdviceRate.ticks table.size reserve o field W+
      packetWords table.size reserve o field*W ≤ r*width n (95/100:ℝ) := by
    rw [gates]
    exact receipt.2.2.2
  have ready := header.2 chart reader small
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have bit := short chart reader small loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at bit
  rw [one_mul,reader.packetAt_length] at bit
  have copied : reader.packetBitCount ≤ r := by omega
  have fits := place desc len reader.packetBitCount reserve table.size o field ready.2.1 copied fieldPos
    ((Nat.le_add_left ..).trans tablePaid)
  exact ⟨receipt.1,gates,copied,ready.1,fits.1,fits.2,fun L f a mem procs teams peers =>
    clock chart reader small L f a _ mem procs teams peers ((Nat.le_add_right ..).trans tablePaid)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- The common threshold precedes the chart, the later pins and the emitted
gate choices. The canonical header includes the declarations and *all* team
subtotal words. Its exact reserved table fits the frozen geometry stripe and
native RAM, with the full signed reference packet and arbitrary fixed clock
share. The emitter may contain absolute addresses computed from the ceiling. -/
theorem JointSchedule.eventually_charged_signed_packet (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv)
    (c k factor degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n
      let ξ := (s.τ:ℝ)/5
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let rows := routingRows (boundary S start T) cells entries ((R+1)*V)
      let reserve := SeedPlan.profileReserve r n
      let cap := declarationCap cube.pred (alphabet s.α n)
        (blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b) ((alphabet s.α n)^(cube.pred+1))) cube.b cube.h cube.width
      let input := adv (adviceScale b.σ b.ρ n)
      let first := freeStartWith physical r 32 64 W n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (input+6)),
        reader.charge ≤ c*(input+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred (alphabet s.α n) cap (R+1) dim (b.physical.tally n)
        let arena : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
          (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
          (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
          1 ≤ field → ((mult*hist.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
          hist.size+emit.size+o*field ≤ mult*hist.size+U*rows*(logWidth r n)^degree →
          let ceiling := geometryGateCeiling U degree r n
          let table := (geometryTable hist order fit emit x).reserve ceiling
          let ell := stripeWidth (packetWords table.size reserve o field*W) r
          ∀ desc : ℕ, let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
            let fresh := arena.next+7*dir.candidates
            table.size = ceiling ∧ reader.packetBitCount ≤ r ∧ 0 < len ∧
              JointRoom dir first free (signedBootStripe first) (Allocation.stripe fresh reserve table.size o field (lit/4) ell) ∧
              Allocation.stop fresh reserve table.size o field W < 2^W ∧
              ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame : ℕ), f.Fits W frame →
                f.processors = r → f.teams = R+1 → f.link = TeamScales.link ξ (R+1) n →
                factor*(jointBudget (reader.packetAt loc).bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*lit)+1)+
                  GeometryAdviceRate.ticks table.size reserve o field W)) ≤ TeamScales.ticks ξ r n := by
  have deg : E+2 ≤ dlog := (Nat.le_add_left ..).trans power
  filter_upwards [b.eventually_install_signed_receipts (aux:=aux) (q:=q) cube physical adv poly c k factor degree U deg,
    b.eventually_reserved_geometry_charge degree U power] with n deploy charge
  intro r W R ξ link lit start V T entries cells rows reserve cap input first free
    l size ord common chart _ _ reader small dim len arena X Y P _ _ _ active o field mult
    hist order fit emit x fieldPos paid cost ceiling table ell desc
  exact (deploy hist order fit emit x fieldPos (charge hist order fit emit x fieldPos paid cost) desc chart reader small).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalibratedSignedOutput.lean
section

/-! # A single choice of public table ceiling and signed directory bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- Choose the size constant of the actual public geometry table before the
two stretch exponents or any later field data. At every sufficiently large
degree both the native interpretation window and the slot/word certificates
for the same real signed output are available together. -/
theorem EpochScales.exists_signed_output_calibration {a extra : ℕ} (scales : EpochScales S a extra) (g E controlsCap : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j), 5*(E+2) ≤ deg →
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      NativeGeometryWindow (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2)) n r
        (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
        (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,selected⟩ := scales.exists_frozen_packet_bounds g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b power
  let U := 8*(11920000+1500000+16008100*A+controlsCap)
  have measured := b.eventually_native_geometry_window U (4*(E+2)) (by omega)
  filter_upwards [measured,selected b] with n window inputs
  exact ⟨window,inputs⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChargedFrozenOutput.lean
section

/-! # The actual signed geometry table, input literal and paid reader on one schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit Packing.Inherited FrozenTape
open ExternalSew TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open _root_.OAI.Computability.BorderVNP.Cube VPVNP TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- The public descriptor directory of the selected signed startup. Its site
and entry counts are the original grid size and full replicated bundle count. -/
noncomputable def JointSchedule.signedStartupDirectory {a x e₀ deg Q a₀ b₀ j : ℕ} {scale : EpochScales S a x}
    (b : JointSchedule scale e₀ deg Q a₀ b₀ j) (n desc : ℕ) : Directory.Layout :=
  let r := stretch b.ρ n
  let sites := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
  freeDirectory (b.physical.teamsPred n) r (literal scale.α n) (b.physical.link n)
    sites (blockWidth (r*n) sites) ((epochCopies S)^epochs scale.τ n*sites) desc

/-- Select the geometry ceiling once, before the field reader or the candidate
word. The resulting receipt installs the actual lowered table of the frozen
signed program at its designated free literal and computes the native stop
and branch-clock share on that same startup arena and free directory. -/
theorem EpochScales.exists_charged_signed_output {extra : ℕ} (cube : FixedCube K)
    (scales : EpochScales S (cube.pred+1) extra) (φ : K →+* F) (q E : ℕ) :
    let g := Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j), 5*(E+2) ≤ deg →
    ∀ adv : ℕ → ℕ, PolynomiallyBounded adv → ∀ c k factor : ℕ, ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r
        (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
        (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
      SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e) adv c k factor
        (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n ∧
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (desc : ℕ) (number : e.Entry → ℕ),
        let dir := b.signedStartupDirectory n desc
        let physical : Directory.Layout := {dir with sites := tiles, entries := (fan S)^T*tiles}
        physical = dir ∧ SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  intro g
  obtain ⟨A,selected⟩ := scales.exists_signed_output_calibration g E 37
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b power adv poly c k factor
  let U := 8*(11920000+1500000+16008100*A+37)
  have installed := b.eventually_install_signed_receipts (aux:=φ ∘ cube.table) (q:=q) cube
    (cube.signedSiteProgram e) adv poly c k factor (4*(E+2)) U (by omega)
  filter_upwards [selected b power,installed] with n checked deploy
  refine ⟨checked.1,deploy,?_⟩
  intro teams time pins link inner Edge G order position desc number dir physical
  let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
  let d := start-1
  have positive : 1 ≤ start := Nat.succ_pos _
  have depth : d+1=start := by dsimp only [d]; omega
  have grid : GridHosts.tileCount axes d=CoverScale.sites (Cube D) start := by
    rw [←depth]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  refine ⟨?_,checked.2 G order position dir number⟩
  dsimp only [physical,dir,JointSchedule.signedStartupDirectory,freeDirectory]
  rw [show GridHosts.tileCount axes (CoverScale.initialDepth (Cube D) (stretch b.ρ n) n-1) =
    CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) (stretch b.ρ n) n) from grid]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedTaskArena.lean
section

/-! # Length-only scalar choices for the owned cells and the residue-entry query

The three-word call directory, compact seven-word tasks, scratch and burst
windows lie above all original routed inputs. The materialized cell and cube
reports lie above those windows. The Fourier query uses the one length-only
address reached by the aligned tally computation on every accepted history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation

/-- Remaining public geometry, finite report and compiled task dimensions. -/
structure Parameters where
  /-- Length-only upper bounds on report sites, bits, vertices and supplemental words. -/
  report : Bounds
  /-- Absolute sorted primary descriptor word base, reconstructed from the geometry. -/
  sorted : ℕ
  /-- Width of the primary descriptor sort. -/
  padded : ℕ
  /-- First stop marker of the primary descriptor sort. -/
  stops : ℕ
  /-- Absolute result bank of the marked bundle sort. -/
  bundlePayload : ℕ
  /-- Absolute inverse-rank bank of the marked bundle sort. -/
  bundleInverse : ℕ
  /-- Reserved use and count bits between supplied data and opaque originals. -/
  privateGap : ℕ
  /-- Scratch words reserved for each potential cell. -/
  scratchStride : ℕ
  /-- Burst words reserved for each potential cell. -/
  burstStride : ℕ
  /-- Width of each original-site scalar field. -/
  siteWidth : ℕ
  /-- Length-only upper bound on the opaque body of an original box. -/
  bodyCap : ℕ
  /-- Number of curve parameters preceding the gadget-count coordinates. -/
  parameters : ℕ

/-- The physical placement combines the cube, fixed signed table and sparse report bounds. -/
structure Layout where
  /-- Cube, shared routing and host-input allocation. -/
  cube : CubeArena.Layout
  /-- Position IDs in the fixed cube identity. -/
  id : TableEntry cube.n cube.b cube.h cube.K cube.s → ℕ
  /-- Report and geometry scalar dimensions. -/
  p : Parameters

/-- Reserve genuine cable and free-literal fragments, their stable bucket
and the compact external payloads below all typed windows. -/
noncomputable def Layout.fragments (l : Layout) : FragmentArena.Layout :=
  ⟨CubeConstants.arenaEnd l.cube.stop l.id,l.cube.cables,l.cube.maxRows,l.cube.cells,l.p.scratchStride⟩

/-- Before the owned-cell scan, allocate its true counters, supplemental outputs,
six- and four-word rows and original bundle ordinal tables. -/
noncomputable def Layout.before (l : Layout) : BeforeTasks :=
  ⟨l.fragments.limit,l.p.report⟩

/-- The sparse fragment and report ranges lie above all fixed cube operands. -/
theorem Layout.constants_le_before (l : Layout) : CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.start := by
  change l.fragments.start ≤ l.fragments.limit
  rw [l.fragments.footprint]
  omega

/-- Windows matching the native seven-word task producer. -/
noncomputable def Layout.tasks (l : Layout) (team frame offsets control : ℕ) : TypedTaskBuilder.Layout :=
  let empty : TypedTaskBuilder.Layout := {
    frame := frame, team := team, cells := l.cube.cells, cables := l.cube.cables,
    calls := 0, banks := l.cube.hostDirectory, offsets := offsets, tasks := 0, control := control,
    sorted := l.p.sorted, padded := l.p.padded, stops := l.p.stops, scratch := 0, bursts := 0,
    scratchStride := 0, burstStride := 0, tails := l.before.tailWidths }
  empty.windows l.before.limit l.p.scratchStride l.p.burstStride

/-- Runtime operand buffers start after every task scratch and burst interval. -/
noncomputable def Layout.after (l : Layout) : AfterTasks :=
  let t := l.tasks 0 0 0 0
  ⟨t.windowsEnd l.before.limit l.p.scratchStride l.p.burstStride,l.p.report⟩

/-- The exact 37 natural values emitted as constant geometry output columns. -/
noncomputable def Layout.controls (l : Layout) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let core : ℕ → ℕ
    | 0 => l.p.sorted | 1 => l.p.padded | 2 => l.p.stops
    | 3 => t.scratch | 4 => t.bursts | 5 => t.scratchStride | 6 => t.burstStride
    | 8 => l.p.privateGap | 9 => l.cube.cellBank | 10 => l.cube.cellStride
    | 20 => l.p.bundlePayload | 21 => l.p.bundleInverse | _ => 0
  l.fragments.controls (l.after.controls l.p.siteWidth l.p.bodyCap (l.before.controls core))

/-- Coordinate dimension of the signed residue matrix query. -/
def Layout.dim (l : Layout) := l.p.parameters+l.p.report.gadgets

/-- This absolute source is encoded once in the supplied entry-reader circuit
and is valid for every realized operand count and cube selector choice. -/
noncomputable def Layout.tallyBits (l : Layout) :=
  l.after.localBase+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1

/-- The source encoded in the literal packet equals the true native serializer’s
output, even though the realized number of report and cube records can vary. -/
theorem Layout.tallyBits_actual (l : Layout) {e : ℕ} (fit : e ≤ l.p.report.operands)
    (raw team width w : ℕ) :
    ((l.after.arenaFor e raw l.dim l.cube.teams team width).bitFrame w).dst=l.tallyBits :=
  (l.after.fixed_outputs fit raw l.dim l.cube.teams team width w).2.2.2

/-- Initial tally fields. The operand and vertex counts are subsequently set
by the native cell, cube and sparse suffix scans. -/
noncomputable def Layout.reportFields (l : Layout) (raw team subtotalWidth : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let base : ℕ → ℕ
    | 33 => l.dim | 35 => 0 | 36 => raw | 38 => l.cube.teams | 39 => team | 40 => subtotalWidth
    | 46 => 0 | 89 => t.tasks | 90 => 0 | 95 => l.p.parameters | i => old i
  l.after.frameFields base

/-- True extended literal words for all lookup, receiving-cell, and tally
scalars, preserving the independently placed geometry and static cube header. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (raw team subtotalWidth : ℕ)
    (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  let cube := l.cube.extension old
  let previous : ℕ → ℕ := fun k ↦ (cube ⟨min (k-31) 80,by omega⟩).val
  TeamTapeInputEmit.word w (l.reportFields raw team subtotalWidth previous (31+j.val))

/-- Ordinary operand entries 15 and 16 designate the true call and count
words while the existing contiguous routing-address operands are supplied
from the same cube arena. -/
noncomputable def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 15 => some l.before.limit
  | 16 => some l.cube.cells
  | i => l.cube.bootOperand frame i

/-- Physical consumer directories agree on the bank, stride and supplemental
locations. These equalities also pin the two marked bundle-sort result bases. -/
theorem Layout.consumer_words (l : Layout) :
    l.controls 7=l.before.tailWidths ∧ l.controls 8=l.p.privateGap ∧
    l.controls 9=l.cube.cellBank ∧ l.controls 10=l.cube.cellStride ∧
    l.controls 17=l.before.six ∧ l.controls 18=l.before.ranges ∧ l.controls 19=l.before.bundleTable ∧
    l.controls 20=l.p.bundlePayload ∧ l.controls 21=l.p.bundleInverse ∧
    l.controls 25=l.after.packed ∧ l.controls 26=l.after.refs :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderArena.lean
section

/-! # Physical addresses of the row, column and tally operands of the chosen reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM ResidueEntryInput TeamContraction.ProcessorSlots

/-- Place gate valuations immediately after all serialized tally digits. -/
noncomputable def Layout.valuation (l : Layout) (w : ℕ) := l.tallyBits+l.dim*w+1

/-- Start of the six header words, three words per gate, and the actual gather addresses. -/
noncomputable def Layout.entry (l : Layout) (w u v k : ℕ) := gateBase (l.valuation w) u v+k

/-- One-past high-water word of the entire signed computation. -/
noncomputable def Layout.endAddress (l : Layout) (w u v k : ℕ) :=
  l.entry w u v k+(6+3*k+u)

/-- The matrix circuit's advised addresses are the same real row and column
arrays as the raw pin preparation, and the fixed output of the aligned tally. -/
noncomputable def Layout.readerPlacement {w : ℕ} (l : Layout) (A : StartupArena) (u v k raw team subt : ℕ)
    (old : Fin 81 → Word w) : Diagonal.ReaderPlacement w :=
  Diagonal.ReaderPlacement.inArena A (l.valuation w) (l.entry w u v k) l.tallyBits
    (l.extension raw team subt old)

/-- All true gather addresses lie before the entry valuation bank, including
all full-width tally digits at their actual native stride. -/
theorem Layout.source_lt_valuation {J : Type*} [Fintype J] (l : Layout) {w pin row col : ℕ}
    (g : Fintype.card J=l.p.report.gadgets)
    (rows : row+(l.p.parameters+2)*pin ≤ l.tallyBits)
    (cols : col+(l.p.parameters+2)*pin ≤ l.tallyBits) (x : Board.Physical l.p.parameters pin w J) :
    sourceAddress row col l.tallyBits x < l.valuation w := by
  have bit (k : ℕ) (hk : k<l.dim) (j : Fin w) :
      l.tallyBits+k*w+j.val<l.valuation w := by
    have t := Nat.mul_le_mul_right w hk
    rw [Nat.succ_mul] at t
    have := j.isLt
    unfold valuation
    omega
  rcases x with ⟨side,j⟩ | ⟨i | t,j⟩
  · cases side <;> simp only [sourceAddress,ite_false,ite_true,Bool.false_eq_true,valuation] <;>
      have := j.isLt <;> omega
  · exact bit _ (by have := i.isLt; unfold dim; omega) j
  · apply bit
    have hi := (Fintype.equivFin J t).isLt
    unfold dim
    omega

/-- A single physical end bound and the actual delivered packet's lower
location give the complete native entry layout, including every source probe. -/
theorem Layout.reader_layout {J : Type*} [Fintype J] (l : Layout) {w pin row col dense v k : ℕ}
    (g : Fintype.card J=l.p.report.gadgets)
    (rows : row+(l.p.parameters+2)*pin ≤ l.tallyBits)
    (cols : col+(l.p.parameters+2)*pin ≤ l.tallyBits) :
    let u := Fintype.card (Board.Physical l.p.parameters pin w J)
    let src := fun i : Fin u ↦ sourceAddress row col l.tallyBits ((Fintype.equivFin _).symm i)
    dense+(6+3*k+u)*w ≤ l.tallyBits → l.endAddress w u v k < 2^w →
      DiagonalResidueRAM.Layout (l.valuation w) (l.entry w u v k) dense src v k w := by
  intro u src low high
  have vst : l.valuation w ≤ l.entry w u v k := by unfold entry gateBase; omega
  have cap : l.entry w u v k < 2^w := by unfold endAddress at high; omega
  have denseSt : dense+(6+3*k+u)*w ≤ l.entry w u v k := by
    apply low.trans
    exact (show l.tallyBits ≤ l.valuation w by unfold valuation; omega).trans vst
  have all (i : Fin u) : src i < l.valuation w := l.source_lt_valuation g rows cols _
  exact ⟨le_rfl,high,denseSt.trans_lt cap,.inl denseSt,fun i ↦ (all i).trans_le (vst.trans cap.le),
    fun i ↦ .inl (all i),fun i ↦ .inl ((all i).trans_le vst)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedArenaRate.lean
section

/-! # A single word bound for the routed signed task, tally and entry arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open DiagonalTallyAllocation Filter

/-- All addresses after the fixed finite cube tables fit a fixed cubic
polynomial in the actual source-format and sparse window maxima. -/
theorem Layout.end_le (l : Layout) (W u v k q : ℕ) (report : l.p.report.Le q)
    (cells : l.cube.cells ≤ q) (teams : l.cube.teams ≤ q) (cables : l.cube.cables ≤ q)
    (rows : l.cube.maxRows ≤ q) (params : l.p.parameters ≤ q)
    (scratch : l.p.scratchStride ≤ q) (burst : l.p.burstStride ≤ q)
    (word : W ≤ q) (query : u ≤ q) (guess : v ≤ q) (gates : k ≤ q) :
    l.endAddress W u v k ≤ CubeConstants.arenaEnd l.cube.stop l.id + 192*(q+1)^3 := by
  let x := CubeConstants.arenaEnd l.cube.stop l.id
  have fr : l.before.start ≤ x+32*(q+1)^2 :=
    l.fragments.polynomial_room cables rows cells scratch
  have pr : l.before.limit ≤ l.before.start+23*(q+1)^2 := l.before.polynomial_room report
  have stages : l.after.start = l.before.limit + 3*l.cube.cells+7*l.cube.cells+
      l.p.scratchStride*l.cube.cells+l.p.burstStride*l.cube.cells := rfl
  have hr := l.after.polynomial_room (K:=q) report
  have pair := Nat.mul_le_mul scratch cells
  have bpair := Nat.mul_le_mul burst cells
  have op : l.p.report.operands ≤ q*q+q+q := by
    unfold Bounds.operands
    have cg := Nat.mul_le_mul report.cells report.gadgets
    have hu := report.uses
    have hv := report.vertices
    omega
  have dim : l.dim ≤ 2*q := by unfold Layout.dim; have := report.gadgets; omega
  have td := Nat.mul_le_mul teams dim
  have dw := Nat.mul_le_mul dim word
  change l.after.fresh+2*l.p.report.operands+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1+
    l.dim*W+1+2+u+v+k+(6+3*k+u) ≤ x + 192*(q+1)^3
  nlinarith only [fr,pr,hr,stages,pair,bpair,op,dim,td,dw,cells,query,guess,gates,
    Nat.zero_le (q*q*q),Nat.zero_le (q*q),Nat.zero_le q]

variable {ι : Type*} {scale : ι → ℕ}

/-- The numeric inputs may range over different histories and batch sizes. The
two envelopes here cover the preceding arena and the input/output dimensions.
The concrete final address has one exponent over the entire family. -/
theorem polynomial_end (L : ι → Layout) (W u v k q : ι → ℕ)
    (base : CubeArena.Poly scale (fun i ↦ CubeConstants.arenaEnd (L i).cube.stop (L i).id))
    (bound : CubeArena.Poly scale q) (report : ∀ i,(L i).p.report.Le (q i))
    (scalar : ∀ i, (L i).cube.cells ≤ q i ∧ (L i).cube.teams ≤ q i ∧ (L i).cube.cables ≤ q i ∧
      (L i).cube.maxRows ≤ q i ∧ (L i).p.parameters ≤ q i ∧ (L i).p.scratchStride ≤ q i ∧
      (L i).p.burstStride ≤ q i ∧ W i ≤ q i ∧ u i ≤ q i ∧ v i ≤ q i ∧ k i ≤ q i) :
    CubeArena.Poly scale (fun i ↦ (L i).endAddress (W i) (u i) (v i) (k i)) := by
  apply (base.add ((CubeArena.Poly.const 192).mul ((bound.add (CubeArena.Poly.const 1)).pow 3))).mono
  intro i
  obtain ⟨c,r,m,rows,par,sc,bu,hw,hq,hv,hk⟩ := scalar i
  exact (L i).end_le _ _ _ _ _ (report i) c r m rows par sc bu hw hq hv hk

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedSelectedRoom.lean
section

/-! # A single physical word for all selected signed-stage memory addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

/-- Common scalar bounds for the true report dimensions, sparse encodings
and final residue circuit, independent of the observed operand counts. -/
structure Layout.ScalarRoom (l : Layout) (W u v gates S : ℕ) : Prop where
  /-- All report maxima, including full source slots and checked owned vertices. -/
  reports : l.p.report.Le S
  /-- Curve parameter count. -/
  parameters : l.p.parameters ≤ S
  /-- Private argument scratch stride, also bounding the sparse exterior encoding. -/
  scratch : l.p.scratchStride ≤ S
  /-- Maximum private burst window. -/
  burst : l.p.burstStride ≤ S
  /-- Machine word width. -/
  word : W ≤ S
  /-- Number of input pins in the selected residue circuit. -/
  query : u ≤ S
  /-- Number of free residue choices. -/
  choices : v ≤ S
  /-- Number of actual supplied Boolean gates. -/
  gates : gates ≤ S

/-- Every native stage through the final actual residue reader has its entire
address space below the physical word bound. The same cutoff works for all
batch sizes and length-only public layouts at the selected geometric and
curve-size ceilings. -/
theorem eventually_signed_word (n b h K s C D E : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let S := C*(r*t+1)^D
      ∀ (p : CubeArena.Sizes) (l : Layout) (W u v gates : ℕ), p.Le S →
        l.cube = p.selected n b h K s → l.ScalarRoom W u v gates S →
        l.endAddress W u v gates < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := CubeArena.uniform_exponent n b h K s
  let table := 2+(CubeConstants.recipes n b h K s).length+2^(argumentWidth n b h K s)
  let A := (C+2)^e+table+192*(C+1)^3
  let F := max (D*e) (D*3)
  filter_upwards [Diagonal.eventually_polynomial_words A F E] with t room
  intro r hr S p l W u v gates sizes geometry fit
  let z := r*t+1
  let P := z^D
  have zp : 0 < z := by dsimp [z]; omega
  have hp : 1 ≤ P := Nat.one_le_pow _ _ zp
  have xs : S+2 ≤ (C+2)*P := by change C*P+2 ≤ _; rw [Nat.add_mul]; omega
  have ys : S+1 ≤ (C+1)*P := by change C*P+1 ≤ _; rw [Nat.add_mul]; omega
  have cubed : l.cube.stop ≤ (C+2)^e*z^F := by
    rw [geometry]
    have q := (he S p sizes).trans (Nat.pow_le_pow_left xs e)
    rw [mul_pow] at q
    exact q.trans (Nat.mul_le_mul_left _ (show P^e≤z^F by
      dsimp only [P,F]; rw [← pow_mul]; exact Nat.pow_le_pow_right zp (le_max_left _ _)))
  have cost : 192*(S+1)^3 ≤ (192*(C+1)^3)*z^F := by
    have q := Nat.pow_le_pow_left ys 3
    rw [mul_pow] at q
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _ (show P^3≤z^F by
      dsimp only [P,F]; rw [← pow_mul]; exact Nat.pow_le_pow_right zp (le_max_right _ _))))
  have shapes : l.cube.n=n ∧ l.cube.b=b ∧ l.cube.h=h ∧ l.cube.K=K ∧ l.cube.s=s := by
    rw [geometry]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have size : CubeConstants.arenaEnd l.cube.stop l.id = l.cube.stop+table := by
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn,
      shapes.1,shapes.2.1,shapes.2.2.1,shapes.2.2.2.1,shapes.2.2.2.2,table,Nat.add_assoc]
  have counts : l.cube.cells ≤ S ∧ l.cube.teams ≤ S ∧ l.cube.cables ≤ S ∧ l.cube.maxRows ≤ S := by
    rw [geometry]; exact ⟨sizes.2.2.2.1,sizes.2.2.2.2.2.2.1,sizes.2.2.2.2.1,sizes.2.2.2.2.2.1⟩
  have actual := l.end_le W u v gates S fit.reports counts.1 counts.2.1 counts.2.2.1 counts.2.2.2
    fit.parameters fit.scratch fit.burst fit.word fit.query fit.choices fit.gates
  rw [size] at actual
  have constant : table ≤ table*z^F := Nat.le_mul_of_pos_right _ (Nat.pow_pos zp)
  apply (actual.trans _).trans_lt (room r hr)
  change _ ≤ A*z^F
  dsimp only [A]
  rw [Nat.add_mul,Nat.add_mul]
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPhysicalRoomParameters.lean
section

/-! # Length-only parameters for the physical signed-task allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube.Tally DiagonalTallyAllocation
open private small_width from OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec

/-- Addresses and lengths supplied by the public geometry compiler for its
primary descriptor sort and marked bottom-bundle sort. -/
structure GeometryDirectories where
  /-- Absolute start of the physically sorted primary descriptor words. -/
  sorted : ℕ
  /-- Padded length preceding the primary inverse-ordinal directory. -/
  padded : ℕ
  /-- First raw ordinal of the exclusive cell stop markers. -/
  stops : ℕ
  /-- Absolute word bank of the secondary marked-bundle sort. -/
  bundlePayload : ℕ
  /-- Absolute bank of the secondary inverse row ordinals. -/
  bundleInverse : ℕ

/-- Report arrays are sized from the global original bundle roster, its
single-copy site bound, the exact source power-slot count and the actual
candidate vertex directory. -/
noncomputable def reportBounds (cube : CubeArena.Layout) (bundles marked params expBits gadgets w : ℕ) : Bounds :=
  ⟨cube.cells,bundles,marked,cube.teams*(params*expBits),gadgets,w,cube.vertexCap,
    argumentWidth cube.n cube.b cube.h cube.K cube.s,bundles*(9*marked+6)⟩

/-- Control values for the real fixed descriptor layout. The reserved
quadratic gap precedes the opaque descriptions in each supplied bank. -/
noncomputable def physicalParameters (cube : CubeArena.Layout) (g : GeometryDirectories)
    (n bundles marked params expBits gadgets w header body : ℕ) : Parameters where
  report := reportBounds cube bundles marked params expBits gadgets w
  sorted := g.sorted
  padded := g.padded
  stops := g.stops
  bundlePayload := g.bundlePayload
  bundleInverse := g.bundleInverse
  privateGap := n^2
  scratchStride := scratchWindow n
  burstStride := burstWindow n
  siteWidth := header
  bodyCap := body
  parameters := params

/-- The directory bound covers all real supplemental records of an assigned
cell, including the length-six base record for each retained bundle. -/
theorem report_supplement (cube : CubeArena.Layout) (bundles marked params expBits gadgets w : ℕ)
    {C : ℕ} (owner : Fin bundles → Fin C) (cell : Fin C) (source : Fin bundles → DiagonalTallyCellReports.ReportBundle)
    (room : ∀ i, (source i).positions.length ≤ marked) :
    DiagonalTallyCellReports.supplementWords ((Packing.BundleDirectory.sourceRows owner cell.val).map source) ≤
      (reportBounds cube bundles marked params expBits gadgets w).supplementStride := by
  apply (DiagonalTallyCellReports.supplementWords_le _ marked ?_).trans
  · apply Nat.mul_le_mul_right
    simpa only [List.length_map,List.length_finRange,Packing.BundleDirectory.sourceRows] using
      (List.length_filter_le (l:=List.finRange bundles) (p:=fun i => decide ((owner i).val=cell.val)))
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact room i

/-- Genuine per-cell exterior extent certified by the private parser fits
the allocated gap for its report and use tail. -/
theorem report_tail_in_gap {n ext : ℕ} (f : SparseExterior.Field) (hn : 1≤n)
    (room : f.width+f.tail.length≤ext) (small : ext≤TeamScales.width n (1/4)) : f.tail.length ≤ n^2 := by
  exact ((Nat.le_add_left ..).trans (room.trans (small.trans (small_width hn (1/4) (by norm_num))))).trans
    (Nat.le_self_pow (by decide) _)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPhysicalRoomRate.lean
section

/-! # Uniform polynomial size of the chosen signed report and task windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally

private theorem vertex_before_stop (c : CubeArena.Layout) : c.vertexCap ≤ c.stop := by
  obtain ⟨_,_,v,p,b,s⟩ := c.separated
  omega

/-- A single polynomial envelope covers the chosen geometry, all report
slots and the private scratch and burst windows. The coefficients depend
only on the fixed cube format. -/
theorem parameters_polynomial (dim b h K sym : ℕ) :
    ∃ C D : ℕ, ∀ (n z : ℕ) (p : CubeArena.Sizes), 1 ≤ z → n+1 ≤ z → p.Le (4*z^2) →
      let arena := p.selected dim b h K sym
      ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (g : GeometryDirectories)
        (bundles marked params expBits gadgets w header body u v gates : ℕ),
        bundles ≤ z → marked ≤ 2*(4*z)^60 → p.teams*(params*expBits) ≤ z →
        params ≤ z → gadgets ≤ z → w ≤ z → u ≤ z → v ≤ z → gates ≤ z →
        let l : Layout := ⟨arena,id,physicalParameters arena g n bundles marked params expBits gadgets w header body⟩
        p.Le (C*z^D) ∧ l.ScalarRoom w u v gates (C*z^D) := by
  obtain ⟨e,stop⟩ := CubeArena.uniform_exponent dim b h K sym
  let D := max 61 (2*e)
  let C := max (max 8 (6^e)) (max (18*4^60+6) (argumentWidth dim b h K sym))
  refine ⟨C,D,?_⟩
  intro n z p hz hn source arena id g bundles marked params expBits gadgets w header body u v gates
    bundle mark uses par labels hw hu hv hg l
  let scale := z^D
  have c8 : 8 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have c6 : 6^e ≤ C := (le_max_right ..).trans (le_max_left ..)
  have cs : 18*4^60+6 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cw : argumentWidth dim b h K sym ≤ C := (le_max_right ..).trans (le_max_right ..)
  have e61 : 61 ≤ D := le_max_left ..
  have e2 : 2*e ≤ D := le_max_right ..
  have raises (a : ℕ) (leD : a ≤ D) : z^a ≤ scale := Nat.pow_le_pow_right hz leD
  have pos : 1 ≤ scale := Nat.one_le_pow _ _ hz
  have linear : z ≤ scale := by simpa using raises 1 (by omega)
  have quadratic := raises 2 (by omega)
  have const : 4*scale ≤ C*scale := Nat.mul_le_mul_right _ (show 4 ≤ C from le_trans (by decide : 4≤8) c8)
  have simple := (Nat.le_mul_of_pos_left scale (lt_of_lt_of_le (by decide : 0<8) c8))
  have thin := linear.trans simple
  have small := (Nat.mul_le_mul_left 4 quadratic).trans const
  have bits := Nat.le_mul_of_pos_right (argumentWidth dim b h K sym) (show 0<scale by omega)
  have width : argumentWidth dim b h K sym ≤ C*scale := bits.trans
    (Nat.mul_le_mul_right _ cw)
  have p2 : 1 ≤ z^2 := Nat.one_le_pow _ _ hz
  have A : 4*z^2+2 ≤ 6*z^2 := by omega
  have V := (vertex_before_stop arena).trans ((stop _ p source).trans (Nat.pow_le_pow_left A e))
  rw [Nat.mul_pow,←pow_mul] at V
  have vertex := V.trans (Nat.mul_le_mul c6 (raises _ e2))
  rw [Nat.mul_pow] at mark
  have mBound : marked ≤ (2*4^60)*z^60 := by rwa [Nat.mul_assoc]
  have markedRoom := mBound.trans (Nat.mul_le_mul (le_trans (by decide : 2*4^60≤18*4^60+6) cs) (raises 60 (by omega)))
  have z60 : 1 ≤ z^60 := Nat.one_le_pow _ _ hz
  have add : 9*marked+6 ≤ (18*4^60+6)*z^60 := by rw [Nat.add_mul]; omega
  have supp := Nat.mul_le_mul bundle add
  rw [show z*((18*4^60+6)*z^60)=(18*4^60+6)*z^61 by ring] at supp
  have finalSupp := supp.trans (Nat.mul_le_mul cs (raises 61 e61))
  have cell := source.2.2.2.1.trans small
  obtain ⟨ab,sy,tr,ce,ca,ro,te,st⟩ := source
  refine ⟨⟨ab.trans small,sy.trans small,tr.trans small,ce.trans small,ca.trans small,ro.trans small,
    te.trans small,st.trans small⟩,⟨?_,par.trans thin,?_,?_,hw.trans thin,hu.trans thin,hv.trans thin,hg.trans thin⟩⟩
  · exact ⟨cell,bundle.trans thin,markedRoom,uses.trans thin,labels.trans thin,hw.trans thin,vertex,width,finalSupp⟩
  · exact (Nat.pow_le_pow_left hn 2).trans (quadratic.trans simple)
  · exact hn.trans thin

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPhysicalRoom.lean
section

/-! # The complete selected signed-task address space on the joint diagonal schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- A single cutoff precedes the choice of the actual chart, its reader
board, every owned cell, and every terminal history. It fits the complete
signed allocation selected from the physical seed and public geometry.
The input ceiling on the preceding geometry is its allocated high-water
address, as supplied by the selected cover workspace theorem. -/
theorem JointSchedule.eventually_signed_physical_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (next profile program outputs codeWidth : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile program outputs codeWidth W
        base≤2*r*n →
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,parameters⟩ := parameters_polynomial cube.pred cube.b cube.h cube.copies cube.width
  refine ⟨C,power,?_⟩
  filter_upwards [b.eventually_signed_source_sizes cube,b.eventually_reader_physical_room (aux:=aux) (q:=q) f hf c k,
    eventually_signed_word cube.pred cube.b cube.h cube.copies cube.width C power E,eventually_ge_atTop 1]
    with n primitive readers word hn
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed dir next profile
    program outputs codeWidth base baseFits p arena id geo size ord common chart prime alg reader charge
    par expBits labels query guesses params task envelope
  have hr := stretch_one b.ρ n
  have data := primitive dir next profile program outputs codeWidth baseFits
  have board := (readers l eqn chart reader charge).1
  have markedRoom := mark_room_of_seed s hn hr seed
  have nz : n+1≤r*n+1 := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hr) 1
  obtain ⟨cubeFit,allFit⟩ := parameters n (r*n+1) p (Nat.succ_pos _) nz data.1 id geo bundles marked par
    expBits labels W (headerFactor*logWidth r n) body query guesses reader.gates data.2 markedRoom
    board.powerSlots board.parameters board.gadgets board.word board.queryBits board.choiceBits board.gates
  have fitted := word r hr p task W query guesses reader.gates cubeFit rfl allFit
  have wordSize : W=logWidth r n^(E+2) := (b.sizes hn).2.2.1
  exact ⟨cubeFit,allFit,fitted.trans_eq (congrArg (fun k : ℕ => 2^k) wordSize.symm)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPhysicalRoomStartup.lean
section

/-! # Fitting the signed arena from the actual startup fields and geometry packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- The real length-only startup, physical processor slots, and public
geometry packet bound give the signed allocation directly. The final
address bound and the common scalar ceiling precede every chart and
terminal execution. -/
theorem JointSchedule.eventually_signed_from_startup {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (len copied slots profile program outputs codeWidth : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0<slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams=R → dir.processors=r → dir.entries=bundles → dir.fields≤2 →
        dir.block=blockWidth slots V → dir.literal=literal s.α n → 1≤codeWidth →
        GeometryAdviceRate.packetWords program profile outputs codeWidth*W ≤ r*width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile program outputs codeWidth W
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,physical⟩ := b.eventually_signed_physical_room (aux:=aux) (q:=q) cube f hf c k headerFactor
  refine ⟨C,power,?_⟩
  filter_upwards [physical,b.eventually_cube_startup_workspace cube] with n selected workspace
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed
    dir len copied slots profile program outputs codeWidth lenFit copiedFit positive enough slotBound
    teams processors entries fields block literals widthFit packet initial base p arena id dirs size ord
    common chart prime alg reader charge
  have ready := workspace dir len copied slots profile program outputs codeWidth lenFit copiedFit positive
    enough slotBound teams processors entries fields block literals widthFit packet
  exact selected l eqn seed dir initial.next profile program outputs codeWidth ready.2.1 id dirs chart reader charge

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedPostRate.lean
section

/-! # Budget of the physical tally rectangle and the lead reader on the same batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch Cover TeamScales PackedHistoryCircuit.Normalized VPVNP
open scoped Classical

variable {F : Type} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single length threshold pays both the allocator's actual rectangular
team/coordinate/word scan and the native residue reader including its guard.
The size bound on the reader precedes all choices of common field and chart. -/
theorem JointSchedule.eventually_signed_post_rectangle (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n+1
      let w := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart teams r w w w (T+6)), reader.charge ≤ c*(T+1)^k →
          let dim := pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ ι)
          512*(teams+1)*(dim+1)*(w+1)+(7+reader.charge) ≤ r := by
  filter_upwards [b.physical.eventually_nativePackets (G:=G) (aux:=aux) (q:=q) f hf c k 4096,
    b.eventually_word_capacity 1 1] with n packets words
  intro l eqn
  subst n
  intro r teams w T size ord common chart prime alg reader bound dim
  have teamPos : 0<teams := Nat.succ_pos _
  have wordPos : 0<w := by
    have room : 1*(r*(l+1)+1)^1 < 2^w := words.2.2.1
    by_contra! no
    rw [show w=0 by omega] at room
    simp at room
  have pPos : 0 < pairedTableParameters (l+1) size := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨Sum.inl (0,⟨0,by omega⟩)⟩
  have dimPos : 0<dim := pPos.trans_le (Nat.le_add_right ..)
  have paid := packets chart reader bound 0 0 0 0 0 (fun _ => 0)
  change 4096*(_+_+reader.charge+1+teams*(dim*w)) < r at paid
  have scaled : 512*(teams+1)*(dim+1)*(w+1) ≤ 4096*(teams*(dim*w)) := by
    calc
      _ ≤ 512*(2*teams)*(2*dim)*(2*w) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 512 (by omega)) (by omega)) (by omega)
      _ = _ := by ring
  omega

open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena
open PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Both post-call budgets on the very signed arena used in the chosen startup.
Its exponent digits, parameter entries and gadget axes come from the same
field chart and reader as the real header. -/
theorem JointSchedule.eventually_startup_post_rates {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n+1
      let w := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      let expBits := Nat.clog 2 (r*(2*l+1)+1)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart teams r w w w (T+6)), reader.charge ≤ c*(T+1)^k →
        ∀ base traffic cells cables candidates profile bundles marked header body : ℕ,
        let sizes := selectedSizes base (BorderVNP.Cube.alphabet s.α n) traffic cells cables candidates teams r n profile
        let a₀ := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ id (geometry : GeometryDirectories),
        let params := physicalParameters a₀ geometry n bundles marked (pairedTableParameters (l+1) size) expBits
          (Fintype.card (G.Entry ⊕ ι)) w header body
        let ar : SignedTaskArena.Layout := ⟨a₀,id,params⟩
        ar.cube.teams*(ar.p.parameters*expBits) ≤ r ∧
          512*(ar.cube.teams+1)*(ar.dim+1)*(w+1)+(7+reader.charge) ≤ r := by
  filter_upwards [b.eventually_signed_post_rectangle (G:=G) (aux:=aux) (q:=q) f hf c k,
    b.eventually_reader_physical_room (G:=G) (aux:=aux) (q:=q) f hf c k] with n rectangle slots
  intro l hn r teams w T expBits size ord common chart fact alg reader charged
    base traffic cells cables candidates profile bundles marked header body sizes a₀ id geometry params ar
  exact ⟨(slots l hn chart reader charged).2.2.le,rectangle l hn chart reader charged⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPhysicalRoomDirectories.lean
section

/-! # The five selected geometry addresses as actual output columns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open CellPacketGeometry

/-- Read addresses in the joint private-packet geometry and the marked
bundle sort. The former starts after both banks of the public-word sort.
The latter starts after the 37 scalar controls and their preceding
additional output columns. -/
def GeometryDirectories.published (wordBase publicBits descriptorBits cells chunks
    control preceding bundleBits : ℕ) : GeometryDirectories where
  sorted := descriptorBank wordBase publicBits
  padded := 2^descriptorBits
  stops := cells+3*chunks
  bundlePayload := control+37+preceding
  bundleInverse := control+37+preceding+2^bundleBits

/-- The actual first and exclusive-stop ordinals used by the primary
task builder are the two markers of this same descriptor-sort section. -/
theorem GeometryDirectories.published_markers {cells chunks d : ℕ}
    (wordBase publicBits control preceding bundleBits : ℕ) (c : Fin cells)
    (fit : cells+(Schema.coords chunks).length+cells≤2^d) :
    let g := GeometryDirectories.published wordBase publicBits d cells chunks control preceding bundleBits
    g.sorted+g.padded+c.val=descriptorBank wordBase publicBits+2^d+(Markers.start fit c).val ∧
    g.sorted+g.padded+(g.stops+c.val)=descriptorBank wordBase publicBits+2^d+(Markers.stop fit c).val ∧
      g.stops+cells≤g.padded := by
  rw [Schema.coords_length] at fit
  simp only [published,Markers.start,Markers.stop,Schema.coords_length,fit,and_self]

/-- Both read bases of the native six-word retained-bundle directory are
the physically emitted payload and inverse banks. -/
theorem GeometryDirectories.published_bundle (wordBase publicBits descriptorBits cells chunks
    control preceding bundleBits : ℕ) :
    let g := GeometryDirectories.published wordBase publicBits descriptorBits cells chunks control preceding bundleBits
    g.bundlePayload=control+37+preceding ∧ g.bundleInverse=g.bundlePayload+2^bundleBits := ⟨rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderSources.lean
section

/-! # The residue-reader controls and both bit indices on physical startup paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots Pins

variable {w : ℕ}

private theorem word_of_value (x : Word w) {v : ℕ} (hx : x.val=v) : x=word w v := by
  subst v
  exact Fin.ext (by simp [word])

/-- The real booted packet and the actual ordinary entry pointer supply
exactly the four word operands consumed by the final reader. -/
theorem boot_controls {d : ℕ} {L : Pins.Layout} {F : ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w d} {pub : Arg → Word w}
    {hdr : List Bool} {st : Bank w} {m : Memory w} (loaded : BootHeaderState F f A p pub hdr st m)
    {start : ℕ} (operand : pub 20=word w start) :
    packFrame pub m A.dst start p.entry.length := by
  obtain ⟨hd,hc,hw⟩ := loaded.frame.extension
  exact ⟨word_of_value _ hd,(loaded.core 19).trans operand,word_of_value _ hc,word_of_value _ hw⟩

/-- Pointwise survival of the four scalar reads and all genuine packed bits
transports the actual staged circuit and its operands to the final memory. -/
theorem reader_packet_after {d : ℕ} {L : Pins.Layout} {F : ProcessorFields L} {f : BroadcastFrame}
    {A : AdviceLayout} {p : ReferencePacket w d} {pub : Arg → Word w} {hdr : List Bool} {st : Bank w}
    {boot out : Memory w} (loaded : BootHeaderState F f A p pub hdr st boot)
    {start : ℕ} (operand : pub 20=word w start)
    (fields : ∀ k ∈ ([19,28,29,30] : List ℕ), out ((pub 0).val+k) = boot ((pub 0).val+k))
    (bytes : ∀ j < p.entry.length*w, out (A.dst+j)=boot (A.dst+j)) :
    packFrame pub out A.dst start p.entry.length ∧
      DiagonalTallyBits.WordsAt out A.dst (p.entry.map wordBits) := by
  obtain ⟨hd,hs,hc,hw⟩ := boot_controls loaded operand
  refine ⟨⟨(fields 28 (by decide)).trans hd,(fields 19 (by decide)).trans hs,
    (fields 29 (by decide)).trans hc,(fields 30 (by decide)).trans hw⟩,?_⟩
  apply DiagonalTallyBits.words_congr boot out A.dst w (p.entry.map wordBits) loaded.entry
  · intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact length_wordBits v
  · intro j low high
    rw [List.length_map] at high
    have eq : A.dst+(j-A.dst)=j := by omega
    simpa only [eq] using bytes (j-A.dst) (by omega)

/-- Every physical return of the lead team's index preparation on its observed
guess tape contains both the guessed row and the independent live column. -/
theorem lead_pin_words {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (pin guess : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields 0 pin ext ibase hbase starbase).ContainsInput m)
    (frame : Frame (G.pinLayout 0 ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0+24 < 2^w) (hs : (G.pinLayout 0 ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t)<2^w) (room : d≤r*(G.program.length+t))
    (fit : LoopFits w (G.pinLayout 0 ibase hbase starbase))
    (sep : Separated (G.pinLayout 0 ibase hbase starbase))
    (actual : Pins.Return pub mac s m) (guessed : actual.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess) :
    (∀ j, actual.val.2.2 (ibase+j.val)=wordBit w (guess j)) ∧
      (∀ j, actual.val.2.2 (hbase+j.val)=wordBit w (pin j)) := by
  obtain ⟨es,z,mz,run,_,choices,sub,col⟩ := G.preparePinIndices 0 pin guess ext ibase hbase starbase
    pub mac m s physical frame hframe hs hc room fit sep
  let a : Pins.Return pub mac s m := ⟨⟨es,z,mz⟩,run⟩
  have same : actual=a := Pins.return_eq_of_stream (u:=[]) (v:=[]) (by
    change actual.val.1.flatMap TeamRAM.Event.choices++[] = es.flatMap TeamRAM.Event.choices++[]
    simpa only [List.append_nil,guessed,ite_true] using choices.symm)
  rw [same]
  refine ⟨fun j ↦ ?_,fun j ↦ col rfl j⟩
  simpa [a,liveBit,j.isLt,wordBit,TeamTapeInputEmit.word] using sub j.val (j.isLt.trans_le room)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

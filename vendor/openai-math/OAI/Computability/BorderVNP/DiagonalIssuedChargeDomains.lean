-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCalendarPacketNumerals
import OAI.Computability.BorderVNP.DiagonalCalendarMeanPairCapacity
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection
import OAI.Computability.BorderVNP.DiagonalCalendarIssuedFullReturnPrivateFields
import OAI.Computability.BorderVNP.DiagonalCalendarOriginalRunsAtNext
import OAI.Computability.BorderVNP.DiagonalOwnedReportExtentRows

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalCalendarOpeningBundleFit.lean
section

/-! # Native scanner bounds for the original bundles of a signed calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Packing Packing.DeckGrid Packing.BottomReports
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales
open Branch ExternalSew

open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < m} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)

local_atom "r₁" => stretch b.ρ (l+1)
local_atom "size₁" => stretch b.σ (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "short₁" => 60*logWidth r₁ (l+1)
local_atom "T₁" => epochs scales.τ (l+1)
local_atom "d₁" => CoverScale.initialDepth (Cube D) r₁ (l+1)-1
local_atom "axes" => Fintype.card (Cube D)
local_atom "copies₁" => TeamScales.width (l+1) scales.α
local_atom "J₁" => (fan S)^T₁*GridHosts.tileCount axes d₁
local_atom "desc₁" => seedDescriptionWidth (l+1) r₁ axes d₁ (header*logWidth r₁ (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) r₁ axes d₁ (Fintype.card (Direction axes))))

variable (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

attribute [local irreducible] Nat.clog TeamScales.logWidth Fintype.equivFin ChosenReader.charge stretch
  Branch.pairedTableParameters
set_option maxRecDepth 7000 in
set_option maxHeartbeats 3500000 in
/-- The scan of the original bundles fits the native word, from the sorted cell keys
through every selected copy count and original source interval. -/
theorem SignedCalendarAt.frozenOpeningBundleFit :
    let task := cal.frozenTask (ord:=ord) (common:=common) oper.grid qpos position chart reader chargeFit
    let shapes : Fin J₁ → BundleSort.Shape := cal.frozenWitness.frozenBundleShapes position ((fan S)^T₁) copies₁
    task.cube.cells < 2^short₁ ∧ desc₁ < 2^w₁ ∧ 2^Nat.clog 2 J₁*desc₁ < 2^w₁ ∧
      (∀ i, (shapes i).copies < 2^w₁) ∧
      ∀ i, bottomStride ((shapes i).fine+(shapes i).incoming) (shapes i).cap < 2^w₁ := by
  intro task shapes
  have packet := (cal.frozenPacketInputs oper.grid position oper.grid.sites_pos).2.1
  have fit := oper.bundleSortRoom w₁ packet.2.2.2.1 0 (Nat.zero_le _)
  have keys : task.cube.cells < 2^short₁ := by
    change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁) < _
    rw [←oper.grid.depth_eq]
    exact (Nat.le_succ _).trans_lt packet.2.2.2.2.1
  refine ⟨keys,fit.2.2.1,fit.2.2.2.1,fun _ => fit.1,?_⟩
  intro i
  let order := (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
  exact (cal.frozenWitness.seedBundleShape_stride position (order (finProdFinEquiv.symm i).2) copies₁).trans_lt fit.2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedPostCharges.lean
section

/-! # Joining the front and post-call charges on issued returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  {routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v}

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
variable {task : SignedTaskArena.Layout} {A : StartupArena} {cost : PhaseCharges}
    {entryWords indexBits tallyDim subt P L₀ F H : ℕ}

attribute [local irreducible] PinStart.ChargedPost PinStart.ChargedVisit routedBareTuple

local_atom "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report

/-- The issued field fixes the exterior and the full team tuple for both clock bounds. -/
theorem routedBareTuple.chargedVisitsOfPost
    (early : ∀ f : Issued, let z := routedBareTuple routed f
      let U := fun v => (B z.1 v).start
      ∀ u, let v := PinStart.visits id U (z.2 u)
        (B z.1 u).used+traceCost ((U u).pins (z.2 u).1).val.1+
          traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ cost.core+cost.before)
    (post : ∀ f : Issued, let z := routedBareTuple routed f
      let U := fun v => (B z.1 v).start
      ∀ u, PinStart.ChargedPost id U cost.argumentsCalls task A entryWords indexBits tallyDim subt P L₀ F H z.2 u) :
    ∀ f : Issued, let z := routedBareTuple routed f
      ∀ u, PinStart.ChargedVisit id (fun v => (B z.1 v).start) (fun v => (B z.1 v).used)
        cost task A entryWords indexBits tallyDim subt P L₀ F H z.2 u := by
  intro f z u
  exact (post f u).withFront (early f u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedChargeDomains.lean
section

/-! # The three measured families on the same issued route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  {routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v}

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
variable {task : SignedTaskArena.Layout} {A : StartupArena} {cost : PhaseCharges}
    {entryWords indexBits tallyDim subt P L₀ F H : ℕ}

attribute [local irreducible] PinStart.ChargedPost PinStart.ChargedVisit routedBareTuple

local_atom "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report

set_option cleanup.letToHave false

variable (B id cost routed)

/-- The real public boot, pin, profile and routing traces at every field
and team of one issued family. -/
def AllIssuedFront : Prop :=
  ∀ f : Issued, let z := routedBareTuple routed f
    let U := fun v => (B z.1 v).start
    ∀ u, let v := PinStart.visits id U (z.2 u)
      (B z.1 u).used + traceCost ((U u).pins (z.2 u).1).val.1 +
        traceCost v.profile.val.1 + traceCost v.routing.val.1 ≤ cost.core + cost.before

variable (task A entryWords indexBits tallyDim subt P L₀ F H)

/-- The per-team private and terminal receipts on the same full original
tuple recovered from its issued field. -/
def AllIssuedPost : Prop :=
  ∀ f : Issued, let z := routedBareTuple routed f
    let U := fun v => (B z.1 v).start
    ∀ u, PinStart.ChargedPost id U cost.argumentsCalls task A
      entryWords indexBits tallyDim subt P L₀ F H z.2 u

/-- Every issued field carries the combined physical charge at each team
of its recovered start and original register bank. -/
def AllIssuedChargedVisits : Prop :=
  ∀ f : Issued, let z := routedBareTuple routed f
    ∀ u, PinStart.ChargedVisit id (fun v => (B z.1 v).start) (fun v => (B z.1 v).used)
      cost task A entryWords indexBits tallyDim subt P L₀ F H z.2 u

variable {B id cost routed task A entryWords indexBits tallyDim subt P L₀ F H}

set_option maxHeartbeats 1400000 in
/-- Join the two charged families at the original routed fields, preserving
the entire phase clock and physical boot and reader inputs. -/
theorem AllIssuedPost.withFront
    (post : AllIssuedPost (B:=B) (id:=id) (routed:=routed) (cost:=cost) (task:=task) (A:=A)
      (entryWords:=entryWords) (indexBits:=indexBits) (tallyDim:=tallyDim) (subt:=subt)
      (P:=P) (L₀:=L₀) (F:=F) (H:=H))
    (front : AllIssuedFront (B:=B) (id:=id) (routed:=routed) (cost:=cost)) :
    AllIssuedChargedVisits (B:=B) (id:=id) (routed:=routed) (cost:=cost) (task:=task) (A:=A)
      (entryWords:=entryWords) (indexBits:=indexBits) (tallyDim:=tallyDim) (subt:=subt)
      (P:=P) (L₀:=L₀) (F:=F) (H:=H) := by
  unfold AllIssuedFront at front
  unfold AllIssuedPost at post
  unfold AllIssuedChargedVisits
  exact routedBareTuple.chargedVisitsOfPost (B:=B) (id:=id) (cost:=cost) (routed:=routed) front post

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

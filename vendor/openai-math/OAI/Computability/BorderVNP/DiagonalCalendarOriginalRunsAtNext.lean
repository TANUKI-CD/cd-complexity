-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalOpenedPacketBody

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalCalendarOriginalRunsAtNext.lean
section

/-! # The original prefix source on the actual prepared decoder continuation -/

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
local_atom "R₁" => b.physical.teamsPred (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "ξ₁" => (scales.τ:ℝ)/5
local_atom "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local_atom "prog₁" => cube.signedSiteProgram paid
local_atom "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local_atom "originalLayout" => cal.frozenLayout chart reader chargeFit
local_atom "originalStartup" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (originalLayout).header

local_atom "groups₁" => BorderVNP.Cube.alphabet scales.α (l+1)
local_atom "blocks₁" => BorderVNP.Cube.Physical.blocksFor
  ((R₁+1)*TeamScales.exterior ξ₁ r₁ (l+1) : ℕ) (cube.h*cube.b) (groups₁^(cube.pred+1))
local_atom "capacity₁" => BorderVNP.Cube.Physical.declarationCap
  cube.pred groups₁ blocks₁ cube.b cube.h cube.width

-- The header size and the startup arena depend only on the static calendar.
private noncomputable def originalSettings : ℕ × StartupArena :=
  (capacity₁, originalStartup)

open Lean Meta Elab Command

set_option maxHeartbeats 32000000
set_option maxRecDepth 24000

-- Reuse the type of the prepared runner up to the capacity argument.
-- The original header takes exactly its prefix through the matrices,
-- followed by the history and route. The source trace stays unapplied.
private def originalRunner : MetaM (Expr × Expr) := do
  let prepared ← getConstInfo ``SignedCalendarAt.frozenPreparedRunAtCapacity
  forallTelescope prepared.type fun params envelope => do
    let names ← params.mapM fun x => x.fvarId!.getUserName
    let matricesAt := names.findIdx (· == `values)
    let gridAt := names.findIdx (· == `grid)
    let orderAt := names.findIdx (· == `ord)
    unless params.size == 55 && names.back! == `capacity &&
        matricesAt == 49 && gridAt == 39 && orderAt == 42 do
      throwError "expected calendar, matrices, pin, entries, validity, continuation and capacity"
    let settings := mkAppN (mkConst ``originalSettings)
      (params.extract 0 gridAt ++ params.extract orderAt matricesAt)
    let capacity := mkProj ``Prod 0 settings
    let ready := mkApp (mkAppN (mkConst prepared.name) params.pop) capacity
    let held := envelope.replaceFVar params.back! capacity
    let header := mkAppN (mkConst ``SignedCalendarAt.frozenOriginalHeader)
      (params.extract 0 (matricesAt + 1))
    forallBoundedTelescope held (some 6) (whnfType := true) fun xs rest => do
      unless xs.size == 6 do throwError "expected base, owners, issued data, raw input, history and route"
      let .forallE _ _ afterHeader _ := rest | throwError "expected a source header"
      let actual := mkApp2 header xs[4]! xs[5]!
      let .forallE _ startupType afterStartup _ ← whnf (afterHeader.instantiate1 actual)
        | throwError "expected the startup function"
      let .forallE _ site _ binder ← whnf startupType | throwError "expected a startup site"
      let startup := mkLambda `u binder site (mkProj ``Prod 1 settings)
      let vars := params.pop ++ xs
      let ty ← mkForallFVars vars (afterStartup.instantiate1 startup)
      let result ← mkLambdaFVars vars (mkApp2 (mkAppN ready xs) actual startup)
      return ShareCommon.shareCommon' (ty, result)

run_cmd liftTermElabM do
  let (ty, result) ← originalRunner
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenOriginalRunsAtPreparedNext
  addDecl (.defnDecl {
    name, levelParams := [], type := ty, value := result
    hints := .regular 0, safety := .safe })
  modifyEnv fun env => addNoncomputable env name
  addDocStringCore name "Fix the continuation and its real prepared inverse before supplying
the owner table or issued data. The returned function still takes the original
source trace on that same inverse."

end Diagonal

end BorderVNP
end Computability
end OAI

end

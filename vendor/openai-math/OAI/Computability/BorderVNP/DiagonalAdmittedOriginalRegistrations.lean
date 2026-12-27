-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport
import OAI.Computability.BorderVNP.DiagonalCanonicalIndividualReturns

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalRoutedReportCutPinned.lean
section

/-! # Actual report inputs at the positive pinned preparation -/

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
variable (wire : RawBroadcast ar → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local_atom "pubAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local_atom "macAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local_atom "regAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local_atom "memAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)


set_option maxHeartbeats 400000
set_option maxRecDepth 7800

/-- The restored physical source follows the same pin digits, register bank
and memory as the positive preparation. Its report scanner and sparse
argument launcher realize the original report assignment on that prefix. -/
theorem routedPinnedPreparations_reportCut
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let full := E.symm ⟨q,reports⟩
    let ext := (headers).symm ⟨p(full.1),full.2.1⟩
    let starts := U ext
    let prefixes := fun u => (⟨_,full.2.2 u⟩ : (starts u).Prefix id)
    ∃ cur desc, Nonempty (ReportArgumentCut ((starts u).visited (prefixes u)).reports (reports u) cur desc) := by
  intro E full ext starts prefixes
  let retitle (k : RawBroadcast ar) : runs(k) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt k :=
    Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
  let accepted := fun k z => checked k ((retitle k).symm z)
  let relay := allBroadcastPreparedEquiv G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source
  let observe (z : Σ c : RawBroadcast ar, runs(c)) :=
    let x := (headers).symm ⟨p(z.1),z.2.1⟩
    let pr : (U x u).Prefix id := ⟨_,z.2.2 u⟩
    ∃ cur desc, Nonempty (ReportArgumentCut ((U x u).visited pr).reports (reports u) cur desc)
  let read (z : Σ k : RawBroadcast ar, BroadcastPreparations ar id wire head pubAt macAt regAt memAt k) :=
    ∃ cur desc, broadcastReportCutAt ar id wire head pubAt macAt regAt memAt u (reports u) cur desc z
  have move (z : Σ k : RawBroadcast ar, BroadcastPreparations ar id wire head pubAt macAt regAt memAt k) :
      observe ((Equiv.sigmaCongrRight retitle).symm z) = read z := by
    obtain ⟨k,x,r⟩ := z
    rfl
  have restore : full=(Equiv.sigmaCongrRight retitle).symm (relay.symm ⟨q,reports⟩) := by
    dsimp only [full,E,routedPinnedPreparations,relay,accepted,retitle]
    simp only [Equiv.symm_trans_apply]
  change observe full
  apply ((congrArg observe restore).trans (move _)).mpr
  exact allBroadcastPreparedEquiv_exists_reportCut G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source q reports u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedReportCut.lean
section

/-! # Reading report inputs on an admitted joint preparation -/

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
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

/-- Read the native control and report outputs on a single positive
joint preparation, using its own parsed cube, external wire and pin. -/
def pinnedReportCutAt (full : Σ c : RawBroadcast ar, runs(c)) (u : Fin (R+1))
    {l : ReportLayout} {cs : List (ReportCell l)} (rows : ReportAssignments cs) : Prop :=
  let ext := (headers).symm ⟨p(full.1),full.2.1⟩
  let pr : (U ext u).Prefix id := ⟨_,full.2.2 u⟩
  ∃ cur desc, Nonempty (ReportArgumentCut ((U ext u).visited pr).reports rows cur desc)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 380000 in
/-- The admitted frame recovers the native scanner and sparse inputs for
every source proposal on its jointly restored preparation. -/
theorem AdmittedPinnedFrames.reportCut
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    (v : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual v.val) (u : Fin (R+1)) :
    pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
      ((candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
        S rawPin profile claim allowed template entries checked honest).symm ⟨v,reports⟩) u (reports u) :=
  routedPinnedPreparations_reportCut G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
    S rawPin profile claim candidates.wire candidates.extent allowed checked honest candidates.frame
    candidates.builder candidates.source v reports u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedFrameOwnedState.lean
section

/-! # Reading the native ownership return on the source of an admitted frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports
open FiniteEvaluator SignedTaskArena Scatter.Assignment

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
local_atom "cap" => declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s
variable (width : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (S : SourceReports sa.cube owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local_atom "Fields" => PositiveFields reserve sa.cube.n sa.cube.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local_atom "head" => fun c : RawBroadcast sa.cube => (p(c)).bits
local_atom "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (allowed : RawBroadcast sa.cube → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
    (F : AdmittedPinnedFrames G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id
      owners S rawPin profile claim allowed template entries)

local_atom "wire" => F.wire
local_atom "extent" => F.extent
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local_atom "pubAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local_atom "macAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local_atom "regAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local_atom "memAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "sourceBroadcast(" x ")" => routeBroadcast sa.cube owners x
set_option maxHeartbeats 700000
set_option maxRecDepth 9000

/-- The actual source ownership return reconstructed for this proposed
route and report. It records the public registers and the full native trace,
register bank, and memory on the admitted broadcast. -/
noncomputable def AdmittedPinnedFrames.sourceOwnedState
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w :=
    let c := routeBroadcast sa.cube owners q.val
    let original := (PreparationFrame.sourceEquiv (G:=G) (L:=wire (sourceBroadcast(q.val)).val) (ar:=sa.cube)
      (decl:=decodedBroadcast sa.cube (sourceBroadcast(q.val)).val) (header:=head (sourceBroadcast(q.val)).val) (pin:=live)
      (pub:=pubAt (sourceBroadcast(q.val)).val) (mac:=macAt (sourceBroadcast(q.val)).val) (reg:=regAt (sourceBroadcast(q.val)).val) (mem:=memAt (sourceBroadcast(q.val)).val)
      (id:=sa.id) (owners:=owners) fixed S (F.frame (sourceBroadcast(q.val)) (honest q.val)) (F.builder (sourceBroadcast(q.val)) (honest q.val))
      (F.source (sourceBroadcast(q.val)) (honest q.val))).symm
      ⟨⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩,reports⟩
    let v := (visitsEquiv sa.id (pubAt c.val original.1 u) (macAt c.val original.1 u)
      (regAt c.val original.1 u) (memAt c.val original.1 u)).symm (original.2 u)
    (pubAt c.val original.1 u,v.owned.val)

/-- Restoring the admitted frame's report preparation gives the exact
ownership return observed on its source-equivalence inverse. -/
theorem AdmittedPinnedFrames.pinned_ownedSourceState
    (checked : ∀ c, ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth sa.id rawPin
      ⟨profile,c,claim⟩ → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let E := F.preparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners S
      rawPin profile claim allowed template entries checked honest
    pinnedOwnedStateAt G args live L fixed hw size base fit sa width U ib hb sb pinWidth rawPin profile claim
      (E.symm ⟨q,reports⟩) u = F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth
      owners S rawPin profile claim allowed template entries honest q reports u := by
  have seen := routedPinnedPreparations_ownedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth
    owners S rawPin profile claim F.wire F.extent allowed checked honest F.frame F.builder F.source q reports u
  dsimp only [AdmittedPinnedFrames.preparations, AdmittedPinnedFrames.sourceOwnedState]
  dsimp only at seen
  with_reducible exact seen

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedSourceIssuance.lean
section

/-! # Ownership and the retained site evidence at a single admitted route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports
open SignedTaskArena

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable (width : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (S : SourceReports sa.cube owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

variable (allowed : RawBroadcast sa.cube → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
    (F : AdmittedPinnedFrames G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id
      owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 700000
set_option maxRecDepth 9000

/-- The admitted source is the source of its chosen frame, with the same
builder and report assignment. This identifies the source state used by
a selected site's native prefix issuer. -/
theorem AdmittedPinnedFrames.sourceOwnedState_at
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let c := routeBroadcast sa.cube owners q.val
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // S.pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩
    F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S rawPin profile claim
        allowed template entries honest q reports u =
      (F.frame c (honest q.val)).sourceOwnedAt fixed S (F.builder c (honest q.val)) (F.source c (honest q.val))
        lifted reports u := by
  dsimp only [AdmittedPinnedFrames.sourceOwnedState,PreparationFrame.sourceOwnedAt]

local notation3 (prettyPrint := false) "PF(" c "," l "," e ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth rawPin profile claim c l e

/-- The lookup sites and replay evidence retained when the admitted frames
were selected belong to the exact frame whose ownership return the decoder
recovers. Both may be eliminated together at the canonical broadcast. -/
theorem AdmittedPinnedFrames.selectOwnedSource
    (K : ∀ (c : CheckedBroadcast sa.cube) (_ : allowed c.val) (l : WireLayout (R+1) r link)
      (e : l.header=L.header) (frame : PF(c.val,l,e)), frame.Builders fixed sa.id owners → Prop)
    (held : ∀ c a, K c a (F.wire c.val) (F.extent c.val) (F.frame c a) (F.builder c a))
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let c := routeBroadcast sa.cube owners q.val
    let a := honest q.val
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // S.pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩
    K c a (F.wire c.val) (F.extent c.val) (F.frame c a) (F.builder c a) ∧
      F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S rawPin profile claim
        allowed template entries honest q reports u =
      (F.frame c a).sourceOwnedAt fixed S (F.builder c a) (F.source c a) lifted reports u := by
  exact ⟨held _ _,F.sourceOwnedState_at G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S
    rawPin profile claim allowed template entries honest q reports u⟩

variable {G args live L fixed hw size base fit width U ib hb sb pinWidth owners S rawPin profile claim allowed template entries}

/-- Project the physical source directly from a concrete admitted frame
family. The task layout fixes its ID table while the selected family supplies
the pin dictionary, site layout, source reports, and actual builder. -/
theorem AdmittedPinnedFrames.sourceOwnerView
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let c := routeBroadcast sa.cube owners q.val
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // S.pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩
    F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S rawPin profile claim
        allowed template entries honest q reports u =
      (F.frame c (honest q.val)).sourceOwnedAt fixed S (F.builder c (honest q.val)) (F.source c (honest q.val))
        lifted reports u :=
  F.sourceOwnedState_at G args live L fixed hw size base fit sa width U ib hb sb pinWidth
    owners S rawPin profile claim allowed template entries honest q reports u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedCanonicalSource.lean
section

/-! # The registered native ownership return on a uniform source family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports
open SignedTaskArena

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable (width : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    {Shape : Type} (sources : Shape → SourceReports sa.cube owners) {physical uniform : Shape} (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

variable (allowed : RawBroadcast sa.cube → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
    (F : AdmittedPinnedFrames G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id
      owners (sources physical) rawPin profile claim allowed template entries)

variable {G args live L fixed hw size base fit width U ib hb sb pinWidth owners rawPin profile claim allowed template entries}

/-- Equality of the two ownership observations on the same proposed
report tape, spelling the second one on the installed common frame. -/
def AdmittedPinnedFrames.OwnedStateOnUniform (alignment : physical=uniform)
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // (sources physical).pins v})
    (reports : (sources physical).actual q.val) (u : Fin (R+1)) : Prop :=
    let c := routeBroadcast sa.cube owners q.val
    let ok := honest q.val
    let issued := F.frame c ok
    let b := F.builder c ok
    let agreement := (congrArg (fun f => issued.SourceAgreement fixed (sources f) b) alignment).mp (F.source c ok)
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // (sources uniform).pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,
        (congrArg (fun f => (sources f).pins q.val) alignment).mp q.property⟩
    let tape := cast (congrArg (fun f => (sources f).actual q.val) alignment) reports
    F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners (sources physical)
        rawPin profile claim allowed template entries honest q reports u =
      issued.sourceOwnedAt fixed (sources uniform) b agreement lifted tape u

set_option maxHeartbeats 1000000 in
/-- The checked builder and the common report directory recover the original
owned event list, public arguments, final registers and memory. -/
theorem AdmittedPinnedFrames.uniformSourceOwnerView (alignment : physical=uniform)
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // (sources physical).pins v})
    (reports : (sources physical).actual q.val) (u : Fin (R+1)) : F.OwnedStateOnUniform sa sources alignment honest q reports u := by
  cases alignment
  exact F.sourceOwnerView sa honest q reports u

/-- The native ownership observations of one issued report tuple. -/
structure UniformOwnedReadback (w : ℕ) where
  /-- Original processor's public arguments, event trace, registers and RAM. -/
  original : (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w
  /-- The same observation supplied by the checked common-frame builder. -/
  source : (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w
  /-- Restoring the issued tuple preserves all four components. -/
  restored : original=source

/-- Return the two named physical observations and their checked agreement
without exposing the type parameters of the entire calendar in the result type. -/
noncomputable def AdmittedPinnedFrames.uniformOwnedReadback (alignment : physical=uniform)
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // (sources physical).pins v})
    (reports : (sources physical).actual q.val) (u : Fin (R+1)) : UniformOwnedReadback w :=
    let c := routeBroadcast sa.cube owners q.val
    let ok := honest q.val
    let issued := F.frame c ok
    let b := F.builder c ok
    let agreement := (congrArg (fun f => issued.SourceAgreement fixed (sources f) b) alignment).mp (F.source c ok)
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // (sources uniform).pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,
        (congrArg (fun f => (sources f).pins q.val) alignment).mp q.property⟩
    let tape := cast (congrArg (fun f => (sources f).actual q.val) alignment) reports
    ⟨F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners (sources physical)
        rawPin profile claim allowed template entries honest q reports u,
      issued.sourceOwnedAt fixed (sources uniform) b agreement lifted tape u,
      F.uniformSourceOwnerView sa sources alignment honest q reports u⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedReportedRouteData.lean
section

/-! # The jointly prepared route and its own physical report inputs -/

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
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 460000 in
/-- Package the actual source equivalence together with the scanner and
argument input realized by its very same inverse. Retyping the entire
package preserves the association between the returned route and its data. -/
noncomputable def AdmittedPinnedFrames.reportRouteData
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val) :
    {e : (Σ c : RawBroadcast ar, runs(c)) ≃
        Σ v : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}, S.actual v.val //
      ∀ v reports u, pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
        rawPin profile claim (e.symm ⟨v,reports⟩) u (reports u)} := by
  refine ⟨candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
    owners S rawPin profile claim allowed template entries checked honest,?_⟩
  exact candidates.reportCut G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
    rawPin profile claim allowed template entries checked honest
/-- The executable route of this package is exactly the admitted joint
preparation equivalence; projection preserves its inverse on every input. -/
theorem AdmittedPinnedFrames.reportRouteData_val
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val) :
    (candidates.reportRouteData G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries checked honest).val =
    candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries checked honest := rfl


end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedReindexedReportData.lean
section

/-! # Transporting a physical report and its route through one source equivalence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports


/-- A source report assignment together with the physical layout and the
precise ordered list of cells to which it applies. -/
abbrev ReportInputKey := (l : ReportLayout) × (cells : List (ReportCell l)) × ReportAssignments cells

/-- Record the layout, cell sequence and the sampled values in that order. -/
def ReportInputKey.ofRows {l : ReportLayout} {cells : List (ReportCell l)} (rows : ReportAssignments cells) :
    ReportInputKey := ⟨l,cells,rows⟩

private theorem reindexObservation {A B X Teams Key : Type*}
    (original : X ≃ A) (recode : A ≃ B) (read : X → Teams → Key → Prop)
    (aKey : A → Teams → Key) (bKey : B → Teams → Key)
    (same : ∀ b u, aKey (recode.symm b) u=bKey b u)
    (known : ∀ a u, read (original.symm a) u (aKey a u)) (b : B) (u : Teams) :
    read ((original.trans recode).symm b) u (bKey b u) :=
  (congrArg (read (original.symm (recode.symm b)) u) (same b u)).mp (known (recode.symm b) u)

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
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 800000 in
/-- Reindex the source of the complete route-and-report package. The
directory and the actual report bits move together, so this applies even
when the two source indices use different dependent representations. -/
noncomputable def AdmittedPinnedFrames.reportRouteDataReindex
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    {Route : Type} {Report : Route → Type}
    (recode : S.Proposals ≃ (Σ v : Route, Report v))
    (key : (Σ v : Route, Report v) → Fin (R+1) → ReportInputKey)
    (same : ∀ z u, ReportInputKey.ofRows ((recode.symm z).2 u)=key z u) :
    {e : (Σ c : RawBroadcast ar, runs(c)) ≃ (Σ v : Route, Report v) //
      ∀ v reports u, pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
        rawPin profile claim (e.symm ⟨v,reports⟩) u ((key ⟨v,reports⟩ u).2.2)} := by
  let data := candidates.reportRouteData G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
    owners S rawPin profile claim allowed template entries checked honest
  let input (a : S.Proposals)
      (u : Fin (R+1)) := ReportInputKey.ofRows (a.2 u)
  let observed (full : Σ c : RawBroadcast ar, runs(c)) (u : Fin (R+1)) (k : ReportInputKey) :=
    pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
      rawPin profile claim full u k.2.2
  have recorded : ∀ a u, observed (data.val.symm a) u (input a u) := by
    rintro ⟨q,rs⟩ u
    dsimp only [observed,input,ReportInputKey.ofRows]
    exact data.property q rs u
  exact ⟨data.val.trans recode,fun v r u => reindexObservation data.val recode observed input key same recorded ⟨v,r⟩ u⟩

/-- Projecting the reindexed package changes only the naming of its
source. The underlying physical preparation is the original admitted one. -/
theorem AdmittedPinnedFrames.reportRouteData_reindex_val
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    {Route : Type} {Report : Route → Type}
    (recode : S.Proposals ≃ (Σ v : Route, Report v))
    (key : (Σ v : Route, Report v) → Fin (R+1) → ReportInputKey)
    (same : ∀ z u, ReportInputKey.ofRows ((recode.symm z).2 u)=key z u) :
    (candidates.reportRouteDataReindex G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
      owners S rawPin profile claim allowed template entries checked honest recode key same).val =
    (candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
      owners S rawPin profile claim allowed template entries checked honest).trans recode := rfl


end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedEquatedReportCut.lean
section

/-! # Report readback on an identified preparation equivalence -/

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
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 1000000 in
/-- Observing the tuple selected by the original route equivalence recovers the
report at each team, including when the arithmetic source uses another indexing. -/
theorem AdmittedPinnedFrames.preparedReportCut
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    {Route : Type} {Report : Route → Type}
    (recode : S.Proposals ≃ (Σ v : Route, Report v))
    (key : (Σ v : Route, Report v) → Fin (R+1) → ReportInputKey)
    (same : ∀ z u, ReportInputKey.ofRows ((recode.symm z).2 u)=key z u)
    (original : (Σ c : RawBroadcast ar, runs(c)) ≃ (Σ v : Route, Report v))
    (identified : original = (candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb
      pinWidth id owners S rawPin profile claim allowed template entries checked honest).trans recode)
    (v : Route) (reports : Report v) (u : Fin (R+1)) :
    pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
      (original.symm ⟨v,reports⟩) u ((key ⟨v,reports⟩ u).2.2) := by
  let package := candidates.reportRouteDataReindex G args live L fixed hw size base fit ar width U ib hb sb
    pinWidth id owners S rawPin profile claim allowed template entries checked honest recode key same
  have align := candidates.reportRouteData_reindex_val G args live L fixed hw size base fit ar width U ib hb sb
    pinWidth id owners S rawPin profile claim allowed template entries checked honest recode key same
  rw [identified,←align]
  exact package.property v reports u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedPreparedReportRows.lean
section

/-! # Reading the original physical rows after reindexing the source -/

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
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 1000000 in
/-- Read the chronological report on its owning cell list, using the actual source
assignment as the result index. This also recovers tentative count and use bits. -/
theorem AdmittedPinnedFrames.preparedReceivedRowsCut
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    {Route : Type} {C : ℕ} {charts : Fin (R+1) → ReportLayout} (rows : Route → ReceivedRows charts C)
    (recode : S.Proposals ≃ (Σ v : Route, (u : Fin (R+1)) → ReportAssignments ((rows v).cells u)))
    (same : ∀ z u, ReportInputKey.ofRows ((recode.symm z).2 u)=ReportInputKey.ofRows (z.2 u))
    (original : (Σ c : RawBroadcast ar, runs(c)) ≃ (Σ v : Route, (u : Fin (R+1)) → ReportAssignments ((rows v).cells u)))
    (identified : original = (candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb
      pinWidth id owners S rawPin profile claim allowed template entries checked honest).trans recode)
    (v : Route) (reports : (u : Fin (R+1)) → ReportAssignments ((rows v).cells u)) (u : Fin (R+1)) :
    pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
      (original.symm ⟨v,reports⟩) u (reports u) :=
  candidates.preparedReportCut G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
    rawPin profile claim allowed template entries checked honest recode (fun z t => ReportInputKey.ofRows (z.2 t))
    same original identified v reports u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedBareReportCut.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The original assigned reports on an admitted bare routed prefix -/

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
local_atom "C" => plan.compiled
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
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local_atom "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "rows" => (C).privateSiteRows key seeds
local_atom "oldPorts" => privatePorts S key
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
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Routing CellMacro.Generator RoutingISA.CompactMachine
local_atom "Hist" => (packHistory leaf plan.compiled.machine.epoch T).Index
local notation3 (prettyPrint := false) "core(" h ")" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "rsrc(" h ")" => plan.signedReportSources (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits frame origin
local notation3 (prettyPrint := false) "recv(" h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits frame origin v
local_atom "routes" => fun h : Hist => (core(h)).Route cube.width
local_atom "proposals" => fun (_ : Fin pins → Bool) (h : Hist) (v : (core(h)).Route cube.width) =>
  (u : Fin (R+1)) → ReportAssignments ((recv(h,v.val)).cells u)
variable {clockWidth headerCap tallyWidth columns : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
    (layout : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0<clockWidth)
    (agreeWidth : ∀ u, (args u).header = layout.header) (base : Fin (R+1) → ℕ)
local_atom "headers" => JointHeader.PositiveFields.width profileBits cube.pred
  (BorderVNP.Cube.alphabet α (k+1)) headerCap (R+1) columns tallyWidth
local_atom "claims" => Fin ((R+1)*columns*tallyWidth) → Bool
local_atom "nativeCap" =>
  declarationCap (arena).n (arena).header.d (arena).header.blocks (arena).b (arena).h (arena).s

local notation3 (prettyPrint := false) "eligible(" q ")" =>
  plan.signedBroadcastAllowed p fit W position code sites edges ports table words good free count hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits

set_option maxHeartbeats 3200000 in
/-- Decode the report at this team directly on the matching admitted prefix. The routed
history, claimed field bits and original assigned rows are fixed before private checking. -/
private theorem signedAdmittedBareReportCutProof
    {room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u)}
    (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      nativeCap (R+1) columns tallyWidth)
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (i : Fin pins → Bool) (q : Hist) (claim : claims) (admitted : plan.AdmitsSignedPackets cube α ξ count calibrated)
    (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ) :
    ∀ (candidates : AdmittedPinnedFrames G₁ args readerPin layout fixed hw agreeWidth base room arena hdr (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries)
      (checked : ∀ c, ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
        (fun _ _ => rfl) (cube.cubeID e) i ⟨enc q,c,claim⟩ → LocalRow.declarationInRange c ∧ (eligible(q)) c),
      ∀ (v : (core(q)).Route cube.width) (rs : proposals i q v) (u : Fin (R+1)),
        pinnedReportCutAt G₁ args readerPin layout fixed hw agreeWidth base room arena hdr (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) (cube.cubeID e) i (enc q) claim
          ((plan.signedAdmittedRouting (R:=R) (r:=r) (pins:=pins) (k:=k) (tallyWidth:=tallyWidth) (columns:=columns)
        p fit W position code sites edges ports table words good seeds free count pos num hp cube α ξ calibrated lit hd
        number parameters arenaBase profileBits frame origin pub reg args readerPin layout fixed hw agreeWidth base
        (room:=room) hdr enc B₀ i q claim admitted template entries candidates checked).symm ⟨v,rs⟩) u (rs u) := by
  intro candidates checked v rs u
  have honest := plan.signedBroadcastAllowed_honest p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits admitted
  have prepared := plan.signedAdmittedRouting_eq_reindexed (R:=R) (r:=r) (pins:=pins) (k:=k) (tallyWidth:=tallyWidth) (columns:=columns)
        p fit W position code sites edges ports table words good seeds free count pos num hp cube α ξ calibrated lit hd
        number parameters arenaBase profileBits frame origin pub reg args readerPin layout fixed hw agreeWidth base
        (room:=room) hdr enc B₀ i q claim admitted template entries candidates checked
  -- Infer the source-indexed observation before comparing its dependent
  -- arena and report fields with the goal.
  let observed := (candidates.preparedReceivedRowsCut G₁ args readerPin layout fixed hw agreeWidth base room arena hdr (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
    (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries checked honest
    (Route:=(core(q)).Route cube.width) (fun v => recv(q,v.val))
    (plan.signedPinnedReportProposals p fit W position code sites edges ports table words good seeds free count pos num hp
      q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin)
    (plan.signedPinnedReportProposals_key p fit W position code sites edges ports table words good seeds free count pos num hp
      q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin)
    (plan.signedAdmittedRouting (R:=R) (r:=r) (pins:=pins) (k:=k) (tallyWidth:=tallyWidth) (columns:=columns)
        p fit W position code sites edges ports table words good seeds free count pos num hp cube α ξ calibrated lit hd
        number parameters arenaBase profileBits frame origin pub reg args readerPin layout fixed hw agreeWidth base
        (room:=room) hdr enc B₀ i q claim admitted template entries candidates checked) prepared v rs u)

  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      goal.assign (← Lean.Meta.getFVarFromUserName `observed)
      Lean.Elab.Tactic.replaceMainGoal []

/-- The observation for every admitted bare prefix on the installed route. -/
abbrev SignedAdmittedReportObservation : Prop := type_of% (@signedAdmittedBareReportCutProof)

/-- Each physical return on the admitted route carries its assigned report rows. -/
theorem signedAdmittedBareReportCut : SignedAdmittedReportObservation := by
  run_tac
    let proof ← Lean.mkConstWithLevelParams ``signedAdmittedBareReportCutProof
    (← Lean.Elab.Tactic.getMainGoal).assign proof
    Lean.Elab.Tactic.replaceMainGoal []

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedReportCutDecoder.lean
section

/-! # Recovering the full starting machine and prefix from the supported decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local_atom "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


private theorem pair_of_start_digits_return {A A' : PinStart gen n w}
    (eqn : A=A') (p : A.Prefix id) (q : A'.Prefix id)
    (digits : List.ofFn p.1=List.ofFn q.1) (ending : p.2.val=q.2.val) :
    (⟨A,p⟩ : Σ M : PinStart gen n w, M.Prefix id) = ⟨A',q⟩ := by
  subst A'
  have hd := List.ofFn_injective digits
  obtain ⟨pd,pr⟩ := p
  obtain ⟨qd,qr⟩ := q
  change pd=qd at hd
  subst qd
  obtain rfl : pr=qr := Subtype.ext ending
  rfl

set_option maxHeartbeats 450000 in
/-- Even for an abstract bare decoder, its recovered exterior, pin digits
and chronological return determine the whole supported positive prefix.
This identifies every intermediate report or argument return on that prefix. -/
theorem PreparedHistoryDecoder.supported_restored_pair
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)

    (i : Fin d → Bool) (q : Hist) (v : Route q) (c : Fin ((R+1)*dim*tally) → Bool)
    (a : Report i q v) (u : Fin (R+1)) :
    let team := supportedTeam id B limit burst room next
    let found := decoder.supported limit burst room next Route Report routed
    let z := found.val.symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let hdr := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let ext := hdr.symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (B ext u).start.Prefix id := ⟨_,seen.2.2 u⟩
    (⟨(team z.1 u).start,z.2 u⟩ : Σ M : PinStart gen n w, M.Prefix id)=⟨(B ext u).start,original⟩ := by
  intro team found z seen hdr ext original
  have h := found.property i q v c a
  have e : (⟨z.1.val,z.1.property.1⟩ : {x // PositiveExterior G args pin w x})=ext := Subtype.ext h.1
  have starts := (supportedTeam_start id B limit burst room next z.1 u).trans (congrArg (fun y => (B y u).start) e)
  exact pair_of_start_digits_return gen id starts (z.2 u) original ((h.2 u).2) ((h.2 u).1)


open RoutingISA.Evaluator.SignedPrep DiagonalTallyCellReports

set_option maxHeartbeats 450000 in
/-- Use the report and argument input observed on this route directly
on the corresponding prefix of the selected supported machine. -/
theorem PreparedHistoryDecoder.supported_reportCut
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)

    (i : Fin d → Bool) (q : Hist) (v : Route q) (c : Fin ((R+1)*dim*tally) → Bool)
    (a : Report i q v) (u : Fin (R+1)) {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (cur : ReportCursor) (desc : ℕ) :
    let team := supportedTeam id B limit burst room next
    let found := decoder.supported limit burst room next Route Report routed
    let z := found.val.symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let hdr := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let ext := hdr.symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (B ext u).start.Prefix id := ⟨_,seen.2.2 u⟩
    Nonempty (ReportArgumentCut ((B ext u).start.visited original).reports rows cur desc) →
      Nonempty (ReportArgumentCut ((team z.1 u).start.visited (z.2 u)).reports rows cur desc) := by
  let observation (s : Σ M : PinStart gen n w, M.Prefix id) :=
    Nonempty (ReportArgumentCut (s.1.visited s.2).reports rows cur desc)
  exact (congrArg observation (PreparedHistoryDecoder.supported_restored_pair gen id G pub reg pin L headerWidth code args fixed hw size base fit B
    decoder limit burst room next Route Report routed i q v c a u)).mpr

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRegisteredReportCut.lean
section

/-! # Report inputs on the registered family of physical decoder routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


/-- The fitted report scanner and sparse argument program belonging to one
team of a jointly supported physical prefix. -/
def jointReportCutAt {R n w axes boxes lanes copies symbols : ℕ} {X : Type} {gen : Fragment IO}
    {id : TableEntry axes boxes lanes copies symbols → ℕ}
    (T : X → Fin (R+1) → PositiveTeam id gen n w) (z : JointBeforeCells T) (u : Fin (R+1))
    {l : ReportLayout} {cs : List (ReportCell l)} (rows : ReportAssignments cs) : Prop :=
  ∃ cur desc, Nonempty (ReportArgumentCut ((T z.1 u).start.visited (z.2 u)).reports rows cur desc)

variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (hdr : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports ar (owners h))

local_atom "I" => Fin d → Bool
local_atom "Claim" => Fin ((R+1)*dim*width) → Bool
local_atom "U" => fun x u => (B x u).start
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local_atom "routes" => fun h : Hist =>
  {v : Routed (b:=ar.b) (s:=ar.s) (owners h) // (source h).pins v}
local_atom "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast ar → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit ar hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=ar.b) (s:=ar.s) (owners h)), allowed i h c (routeBroadcast ar (owners h) v).val)

set_option maxHeartbeats 300000 in
/-- The route supplied to the decoder at each pin, history and subtotal is
the joint preparation equivalence of the admitted physical frame. -/
noncomputable def admittedReportRoutes (i : I) (h : Hist) (c : Claim) :
    (Σ v : RawBroadcast ar, ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits id i
      ⟨code h,v,c⟩) ≃ Σ v : routes h, proposals i h v :=
  (frames i h c).preparations G args pin L fixed positive size base fit ar hdr U ib hb sb digits id
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c) (checked i h c) (honest i h c)

local_atom "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit ar id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

set_option maxHeartbeats 400000 in
private theorem supportedOnRoute
    (routed : ∀ i h c, (Σ v : RawBroadcast ar,
      ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits id i ⟨code h,v,c⟩) ≃
      Σ v : routes h, proposals i h v)
    (i : I) (h : Hist) (v : routes h) (c : Claim) (reports : proposals i h v) (u : Fin (R+1)) :
    pinnedReportCutAt G args pin L fixed positive size base fit ar hdr U ib hb sb digits id i (code h) c
        ((routed i h c).symm ⟨v,reports⟩) u (reports u) →
      jointReportCutAt (supportedTeam id B limit burst room next)
        ((decoder.supported limit burst room next routes proposals routed).val.symm ⟨i,h,v,c,reports⟩) u (reports u) := by
  rintro ⟨cur,desc,cut⟩
  exact ⟨cur,desc,PreparedHistoryDecoder.supported_reportCut gen id G pub reg pin L hdr code args fixed positive size base fit B
    decoder limit burst room next routes proposals routed i h v c reports u (reports u) cur desc cut⟩

set_option maxHeartbeats 700000 in
/-- Every unscreened report and subtotal on the registered decoder reaches
the genuine scanner and argument launcher on its supported positive team. -/
theorem PreparedHistoryDecoder.admitted_reportCut (i : I) (h : Hist) (v : routes h) (c : Claim)
    (reports : proposals i h v) (u : Fin (R+1)) :
    jointReportCutAt (supportedTeam id B limit burst room next)
      ((decoder.supported limit burst room next routes proposals registered).val.symm ⟨i,h,v,c,reports⟩) u (reports u) := by
  apply supportedOnRoute gen G pub reg pin L args fixed positive size base fit ar id hdr code B owners source
    decoder limit burst room next registered i h v c reports u
  dsimp only [admittedReportRoutes]
  have cut := (frames i h c).reportCut G args pin L fixed positive size base fit ar hdr U ib hb sb digits id
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c)
    (checked i h c) (honest i h c) v reports u
  with_reducible exact cut

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedOwnedSourceState.lean
section

/-! # Original ownership states in the admitted supported route decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable
    (hdr : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports sa.cube (owners h))

local_atom "I" => Fin d → Bool
local_atom "Claim" => Fin ((R+1)*dim*width) → Bool
local_atom "U" => fun x u => (B x u).start
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local_atom "routes" => fun h : Hist =>
  {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h) // (source h).pins v}
local_atom "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast sa.cube → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit sa.cube hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h)), allowed i h c (routeBroadcast sa.cube (owners h) v).val)

local_atom "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit sa.cube sa.id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen sa.id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) sa.id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation sa.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

/-- Read the entire ownership stage of an already fixed supported prefix. -/
noncomputable def jointOwnedStateAt {R n w axes boxes lanes copies symbols : ℕ} {X : Type} {gen : Fragment IO}
    {id : TableEntry axes boxes lanes copies symbols → ℕ}
    (T : X → Fin (R+1) → PositiveTeam id gen n w) (z : JointBeforeCells T) (u : Fin (R+1)) :
    (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w :=
  ((T z.1 u).pub,(prefixVisits (T z.1 u) (z.2 u)).owned.val)

local_atom "T" => supportedTeam sa.id B limit burst room next

set_option maxHeartbeats 450000 in
private theorem ownedOnRoute
    (routed : ∀ i h c, (Σ v : RawBroadcast sa.cube,
      ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits sa.id i ⟨code h,v,c⟩) ≃
      Σ v : routes h, proposals i h v)
    (i : I) (h : Hist) (v : routes h) (c : Claim) (reports : proposals i h v) (u : Fin (R+1)) :
    jointOwnedStateAt T ((decoder.supported limit burst room next routes proposals routed).val.symm ⟨i,h,v,c,reports⟩) u =
      pinnedOwnedStateAt G args pin L fixed positive size base fit sa hdr U ib hb sb digits i (code h) c
        ((routed i h c).symm ⟨v,reports⟩) u := by
  let observe (p : Σ M : PinStart gen n w, M.Prefix sa.id) := (p.1.pub,(p.1.visited p.2).owned.val)
  exact congrArg observe (PreparedHistoryDecoder.supported_restored_pair gen sa.id G pub reg pin L hdr code args fixed
    positive size base fit B decoder limit burst room next routes proposals routed i h v c reports u)

set_option maxHeartbeats 850000 in
/-- Each registered decoder tuple runs on the supported team's own public
words. Its complete ownership return is precisely the one reconstructed by
the admitted frame from that same tuple's routed report. -/
theorem PreparedHistoryDecoder.admitted_ownedSourceState (i : I) (h : Hist) (v : routes h) (c : Claim)
    (reports : proposals i h v) (u : Fin (R+1)) :
    jointOwnedStateAt T ((decoder.supported limit burst room next routes proposals registered).val.symm ⟨i,h,v,c,reports⟩) u =
      (frames i h c).sourceOwnedState G args pin L fixed positive size base fit sa hdr U ib hb sb digits
        (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c) (honest i h c) v reports u := by
  have restore := ownedOnRoute gen G pub reg pin L args fixed positive size base fit sa hdr code B owners source decoder
    limit burst room next registered i h v c reports u
  have native := (frames i h c).pinned_ownedSourceState G args pin L fixed positive size base fit sa hdr U ib hb sb digits
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c)
    (checked i h c) (honest i h c) v reports u
  let routed := (frames i h c).preparations G args pin L fixed positive size base fit sa.cube hdr U ib hb sb digits
    sa.id (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c) (checked i h c) (honest i h c)
  have equal : registered i h c = routed := rfl
  let observe (E : (Σ v : RawBroadcast sa.cube,
      ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits sa.id i
        ⟨code h,v,c⟩) ≃ Σ v : routes h, proposals i h v) :=
    pinnedOwnedStateAt G args pin L fixed positive size base fit sa hdr U ib hb sb digits i (code h) c (E.symm ⟨v,reports⟩) u
  with_reducible exact restore.trans ((congrArg observe equal).trans native)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedOriginalRegistrations.lean
section

/-! # Evaluating all issued original-prefix registrations on the admitted route decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable
    (hdr : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports sa.cube (owners h))

local_atom "I" => Fin d → Bool
local_atom "Claim" => Fin ((R+1)*dim*width) → Bool
local_atom "U" => fun x u => (B x u).start
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local_atom "routes" => fun h : Hist =>
  {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h) // (source h).pins v}
local_atom "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast sa.cube → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit sa.cube hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h)), allowed i h c (routeBroadcast sa.cube (owners h) v).val)

local_atom "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit sa.cube sa.id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen sa.id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) sa.id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation sa.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

local_atom "T" => supportedTeam sa.id B limit burst room next


local_atom "restore" => (decoder.supported limit burst room next routes proposals registered).val
local notation3 (prettyPrint := false) "atReturn(" i "," h "," v "," cc "," src "," u ")" =>
  (frames i h cc).sourceOwnedState G args pin L fixed positive size base fit sa hdr U ib hb sb digits
    (owners h) (source h) i (code h) cc (allowed i h cc) (template i h cc) (entries i h cc)
    (honest i h cc) v src u

set_option maxHeartbeats 800000 in
/-- Each chosen frame evaluates its registered native continuation on every
report proposal and all subtotal words. Its ownership state is the one read
on the original supported decoder, including the register bank, RAM and
ordered trace. -/
theorem PreparedHistoryDecoder.admitted_originalPrefixRuns
    (i : I) (h : Hist) (v : routes h)
    (result : proposals i h v → Claim → Fin (R+1) → Prop)
    (issued : ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
      let start := (restore).symm ⟨i,h,v,cc,src⟩
      let team := T start.1 u
      RegisteredOriginalPrefix (team.pub,(prefixVisits team (start.2 u)).owned.val)
        atReturn(i,h,v,cc,src,u) (result src cc u)) :
    ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)), result src cc u := by
  intro src cc u
  exact (issued src cc u).atSource (decoder.admitted_ownedSourceState gen G pub reg pin L args fixed positive
    size base fit sa hdr code B owners source allowed template entries frames checked honest limit burst room
    next i h v cc src u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

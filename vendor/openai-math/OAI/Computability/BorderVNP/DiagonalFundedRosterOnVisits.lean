-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCanonicalCandidateReplay
import OAI.Computability.BorderVNP.DiagonalBareTupleReportCut
import OAI.Computability.BorderVNP.DiagonalReturnedSourceHostOnPrefix
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate
import OAI.Computability.BorderVNP.DiagonalReplayOpeningReadback
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.DiagonalCanonicalIndividualReturns
import OAI.Computability.BorderVNP.DiagonalAdmittedOriginalRegistrations
import OAI.Computability.BorderVNP.DiagonalNativeInputAt

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalOriginalObservedCandidateReports.lean
section

/-! # Recovering the actual candidate geometry at an original observed owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (count : ℕ) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local_atom "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))
local_atom "total" => count+t.cube.header.d.choose 2


set_option maxHeartbeats 1600000 in
/-- The observed routing on the original fields supplies the physical
delivery, the same substitutions and the actual terminal owner scan. This
recovers the source families on the native visit before any private check. -/
theorem PreparationFrame.CandidateReportsOnReplay.atOriginalOwner
    (K : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      count origin state siteID edgeID portID geom input original live host hdr body factors slot)
    (operands : SharedWords t.cube decl) (q : Matching t.cube owns decl operands.val)
    (scan : TeamRows.Returns (Fin (R+1)) t.cube w)
    (seen : F.OwnedRouteOn fixed t.id owns template total operands q scan) :
    let anchor := (F.replay fixed operands).1
    ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
    ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
      Nonempty (ReturnedCandidateReports N t cell recv size raw (site anchor) origin state siteID edgeID portID geom
        original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=scan.pub) (em:=scan.macros)
        (er:=scan.finalRegs) (out:=scan.output) digits (outputs:=outputs) (x:=input anchor) q.val) := by
  obtain ⟨H,delivery,ht,hr,writes,history,substitutions,stored,handoff,owned⟩ := seen
  let same : Matching t.cube owns decl (delivery.receivedRows F.rows F.group) :=
    ⟨q.val,q.property.1,q.property.2.trans stored.symm⟩
  exact K operands H delivery ht hr writes history substitutions stored same scan handoff owned

set_option maxHeartbeats 1600000 in
/-- Use the very native return identified by the parsed field. The candidate
keeps the original report bank and source counts on that return. -/
theorem PreparationFrame.CandidateReportsOnReplay.atOriginalVisit
    (K : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      count origin state siteID edgeID portID geom input original live host hdr body factors slot)
    (operands : SharedWords t.cube decl) (q : Matching t.cube owns decl operands.val)
    (scan : TeamRows.Returns (Fin (R+1)) t.cube w)
    (seen : F.OwnedRouteOn fixed t.id owns template total operands q scan)
    (after : TeamRows.Returns (Fin (R+1)) t.cube w) (atVisit : after=scan) :
    let anchor := (F.replay fixed operands).1
    ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
    ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
      Nonempty (ReturnedCandidateReports N t cell recv size raw (site anchor) origin state siteID edgeID portID geom
        original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=after.pub) (em:=after.macros)
        (er:=after.finalRegs) (out:=after.output) digits (outputs:=outputs) (x:=input anchor) q.val) := by
  subst after
  exact PreparationFrame.CandidateReportsOnReplay.atOriginalOwner (K:=K) (seen:=seen)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRegisteredHostPrefix.lean
section

/-! # Original host bytes of the registered candidate on its own true native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (count : ℕ) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local_atom "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))
local_atom "total" => count+t.cube.header.d.choose 2

local notation3 (prettyPrint := false) "opening(" z "," q "," rows ")" =>
  CandidateReportOpening N t cell recv size raw (site z) origin state host hdr body factors slot q
    (b:=b) (ep:=(rows).pub) (em:=(rows).macros) (er:=(rows).finalRegs) (out:=(rows).output)
local notation3 (prettyPrint := false) "delivered(" z "," q "," rows ")" =>
  CandidateBundleDelivery N t cell recv size raw (site z) origin state host hdr body factors (fun _ _ _ => false)
    slot (fun _ _ _ _ => false) q (out:=(rows).output)
local notation3 (prettyPrint := false) "arguments(" z "," q "," rows ")" =>
  CandidateReportArguments N t cell recv size raw (site z) origin state host hdr body factors (fun _ _ _ => false)
    slot (fun _ _ _ _ => false) q (ep:=(rows).pub) (em:=(rows).macros) (er:=(rows).finalRegs) (out:=(rows).output)

open CompactMachine
set_option maxRecDepth 6500 in
set_option maxHeartbeats 2300000 in
/-- The registered candidate supplies every visited original site on the very same
native owner scan that selected its report memories. -/
theorem PreparationFrame.CandidateReportsOnReplay.hostAtRegisteredVisit
    (K : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw
      positive site template count origin state siteID edgeID portID geom input original live host hdr body factors slot)
    (operands : SharedWords t.cube decl) (q : Matching t.cube owns decl operands.val)
    {inputSize : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver inputSize w)
    (active : PinStart.JointPrefix t.id U)
    (scan : TeamRows.Returns (Fin (R+1)) t.cube w)
    (same : PinStart.ownedVisits (ar:=t.cube) U active=scan)
    (seen : F.OwnedRouteOn fixed t.id owns template total operands q scan) :
    let anchor := (F.replay fixed operands).1
    let report := fun u => reportLayout t.before t.after (pub anchor u 0).val
      (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
    let key := fun v : N.Site => (cell v).val
    let semantic := routedSourceReports t.cube N cell owns slot label report host frozen
      (fun c => suppliedSize N key c) (fun c => guessedSize N key c + siteSize N key c (fun v => (state v).size))
    ∀ u : Fin (R+1), ∀ j : Fin d.entries, (∃ c ∈ semantic.cells q.val u, c.number=(host j).val) →
      (frozen j).delivered (report u) d.description
        (FiniteEvaluator.OpenSuffix.hostImage ((U u).pub 0).val (readings (PinStart.visits t.id U (active u)).owned.val.2.2)) ∧
        (frozen j).SiteRoom (report u) w d.description := by
  intro anchor report key semantic u
  obtain ⟨bank,digits,⟨actual⟩⟩ := PreparationFrame.CandidateReportsOnReplay.atOriginalVisit
    (K:=K) (seen:=seen) (atVisit:=same)
  exact actual.sourceHostAtOwnPrefix (U:=U) (active:=active) (u:=u)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateAtReturnedSource.lean
section

/-! # The actual returned report certificate of the chosen source prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local_atom "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))

variable (builders : F.Builders fixed t.id (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size)) (agree : F.SourceAgreement fixed (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))) builders)
  (q : {v : Declared t.cube (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))) // (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).pins v.val}) (reports : (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).actual q.val.val)
  (publication : F.LookupPublication t)
local_atom "slots" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length+t.cube.header.d.choose 2
local_atom "operands" => declaredWords t.cube owns decl q.val
local_atom "replayZ" => F.replay fixed operands
local_atom "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local_atom "vis" => fun u => (visitsEquiv t.id (pub full.1 u) (mac full.1 u)
  (reg full.1 u) (mem full.1 u)).symm (full.2 u)
local_atom "scan" => visitedOwnedScans (ar:=t.cube) vis

set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option autoImplicit false

/-- The candidate selected by the admitted frame on the replay's actual
owned row run is available on the exact control state of this source inverse.
It carries the actual writer, typed source roster and per-team sparse program
used by the same machine before any report check. -/
theorem PreparationFrame.sourceEquiv_returnedCandidate
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      (publication.directory.directory publication.privatePlacement publication.livePlacement).length origin
      state siteID edgeID portID geom input original live host hdr body factors slot)
    (common : ∀ u,readings (pub replayZ.1 u) 0=publication.frame)
    (room : t.after.packed ≤ 2^w) (values : CubeConstants.valueBound t.id<2^w)
    (space : t.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1),t.cube.ScannerWords (readings (pub replayZ.1 u) 0) u.val (decl).1.val
      (fun j => (F.group j).val) (readings (pub replayZ.1 u)) (F.source replayZ.1 u) (decl).2)
    (constant : ∀ u,CubeConstants.Fields
      (CubeConstants.inArena template t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (readings (pub replayZ.1 u) 0) (CubeConstants.idBase t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (F.source replayZ.1 u))
    (scheduled : F.group=owns q.val.val.1) :
    ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
      ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
        Nonempty (ReturnedCandidateReports N t cell recv size raw (site full.1) origin state siteID edgeID portID geom
          original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=(scan).pub) (em:=(scan).macros)
          (er:=(scan).finalRegs) (out:=(scan).output) digits (outputs:=outputs) (x:=input full.1) q.val.val) := by
  let record (anchor : HeaderExterior L header) (route : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns)
      (run : TeamRows.Returns (Fin (R+1)) t.cube w) :=
    ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
      ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
        Nonempty (ReturnedCandidateReports N t cell recv size raw (site anchor) origin state siteID edgeID portID geom
          original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=run.pub) (em:=run.macros)
          (er:=run.finalRegs) (out:=run.output) digits (outputs:=outputs) (x:=input anchor) route)
  exact F.sourceEquiv_recovered_candidate t fixed source builders agree q reports publication template record
    reached common room values space scanner constant scheduled

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalFramePrefixRun.lean
section

/-! # The original selected signed finish from the admitted frame and its native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local_atom "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))

variable (builders : F.Builders fixed t.id (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size)) (agree : F.SourceAgreement fixed (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))) builders)
  (q : {v : Declared t.cube (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))) // (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).pins v.val}) (reports : (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).actual q.val.val)
  (publication : F.LookupPublication t)
local_atom "slots" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length+t.cube.header.d.choose 2
local_atom "operands" => declaredWords t.cube owns decl q.val
local_atom "replayZ" => F.replay fixed operands
local_atom "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local_atom "vis" => fun u => (visitsEquiv t.id (pub full.1 u) (mac full.1 u)
  (reg full.1 u) (mem full.1 u)).symm (full.2 u)
local_atom "scan" => visitedOwnedScans (ar:=t.cube) vis

set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option autoImplicit false


open RoutingISA.CompactMachine CellMacro.Generator ProcessorSlots JointHeader Physical.NativeLedger
open FiniteEvaluator Physical.NativeAssignments SignedTaskArena Packing.Inherited Packing.Inherited.Placement

variable (T : PositiveTeam t.id SparseExterior.driver n w) (pr : T.Prefix)
local_atom "orig" => prefixVisits T pr
local_atom "fr" => (T.pub 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "frameCast(" u "," h ")" => congrArg (fun v => report(v,u)) h
local notation3 (prettyPrint := false) "ownedBy(" eqn ")" => (finCongr eqn) ∘ owns q.val.val.1
local notation3 (prettyPrint := false) "observedPath(" programs "," hidden ")" => rawPath N cell edgeID programs owns q.val.val hidden

private theorem mappedNumber {a b : ℕ} (h : a=b) (i : Fin a) : ((finCongr h) i).val=i.val := by
  subst b
  rfl

/-- Continue this declared source with its genuine owned register state, the
real candidate report writer, the original boot's lookup arrays, and the
actual emitted sparse roster. This gives exactly the original-prefix input
to the outer canonical-proposal elimination. -/
theorem PreparationFrame.sourceEquiv_originalPrefixRunOnOwned
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      (publication.directory.directory publication.privatePlacement publication.livePlacement).length origin
      state siteID edgeID portID geom input original live host hdr body factors slot)
    (common : ∀ u,readings (pub replayZ.1 u) 0=publication.frame)
    (room : t.after.packed ≤ 2^w) (values : CubeConstants.valueBound t.id<2^w)
    (space : t.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1),t.cube.ScannerWords (readings (pub replayZ.1 u) 0) u.val (decl).1.val
      (fun j => (F.group j).val) (readings (pub replayZ.1 u)) (F.source replayZ.1 u) (decl).2)
    (constant : ∀ u,CubeConstants.Fields
      (CubeConstants.inArena template t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (readings (pub replayZ.1 u) 0) (CubeConstants.idBase t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (F.source replayZ.1 u))
    (scheduled : F.group=owns q.val.val.1)
    (u : Fin (R+1)) (teamCount : t.cube.teams=R+1)
    (same : (T.pub,(orig).owned.val)=(pub full.1 u,((vis) u).owned.val))
    (programs : Site.Programs N)
    (hidden : (c : Fin t.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → Fin t.p.report.gadgets)
    (ids : ∀ e,t.id e=(gid e).val)
    (fEq : initialBase=fr) (r : ReceivedRows (fun _ : Fin t.cube.teams => report(initialBase,u)) t.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (startup : Fin t.cube.teams → StartupArena)
    (hdr₀ : PositiveFields t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap t.cube.teams t.dim w)
    (cc : Fin (t.cube.teams*t.dim*w) → Bool)
    (installed : (pub replayZ.1 u 0).val=(startup (finCongr teamCount.symm u)).frame)
    (sourceDeck : CubePacket.WordPrepared (gadgetLookup t (pub full.1 u)
      (Fin.valEmbedding ∘ owns q.val.val.1) u.val D
      (Scatter.Assignment.bankData q.val.val.2 t.cube.header.packetBase t.cube.singleBank))
      t.id (pub full.1 u) ((vis) u).owned.val.2.2)
    (sourceHeader : HeaderSeed t (hdr₀.withSubtotals cc) (pub full.1 u)
      (rawAddress (startup (finCongr teamCount.symm u)) t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap)
      u.val ((vis) u).owned.val.2.2)
    (axis : Fin (t.cube.n+1))
    (allocation : ReportAllocation t.before t.after (t.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) t.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : t.FinishAddresses (startup (finCongr teamCount.symm u)) (ctl(u)) t.cube.header.profile t.cube.n t.cube.header.d
      t.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ input : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster t (t.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (d.teams*d.sites)) (readings parts.1.val.2.2) patch locations extras input)
    (cap : d.candidates ≤ t.cube.maxRows) :
    OriginalPrefixRun t hdr₀ gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) initialBase (ctl(u))
      t.p.siteWidth t.p.bodyCap startup r (finCongr teamCount.symm u) T pr proposed cc := by
  obtain ⟨bank,digits,⟨actual⟩⟩ := F.sourceEquiv_returnedCandidate fixed t N cell recv size raw positive site template
    origin state siteID edgeID portID geom input original live host hdr body factors slot builders agree q reports
    publication reached common room values space scanner constant scheduled
  have samePub : T.pub=pub full.1 u := congrArg Prod.fst same
  have currentFrame : ((scan).pub u 0).val=fr := (congrArg (fun p => (p 0).val) samePub).symm
  have sameMem := (congrArg (fun p => p.2.2.2) same).symm
  have number := mappedNumber teamCount.symm u
  have nuOwner : Fin.val ∘ (ownedBy(teamCount.symm))=Fin.valEmbedding ∘ owns q.val.val.1 :=
    funext fun j => mappedNumber teamCount.symm (owns q.val.val.1 j)
  let data := Scatter.Assignment.bankData q.val.val.2 t.cube.header.packetBase t.cube.singleBank
  let readsDeck (p : (Arg → Word w) × Memory w) :=
    CubePacket.WordPrepared (gadgetLookup t p.1 (Fin.valEmbedding ∘ owns q.val.val.1) u.val D data)
      t.id p.1 p.2
  have transfer := congrArg (fun z => (z.1,z.2.2.2)) same
  have deck := (congrArg readsDeck transfer).mpr sourceDeck
  let namedHeader (p : (Arg → Word w) × Memory w) := HeaderSeed t (hdr₀.withSubtotals cc) p.1
    (rawAddress (startup (finCongr teamCount.symm u)) t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap)
    (finCongr teamCount.symm u).val p.2
  have originalHeader : namedHeader (pub full.1 u,((vis) u).owned.val.2.2) := by
    dsimp only [namedHeader]
    rw [number]
    exact sourceHeader
  have copied := (congrArg namedHeader transfer).mpr originalHeader
  have extEq : full.1=replayZ.1 := Subtype.ext rfl
  have installedFrame : fr=(startup (finCongr teamCount.symm u)).frame :=
    currentFrame.symm.trans ((congrArg (fun ex => (pub ex u 0).val) extEq).trans
      installed)
  apply actual.originalPrefixRun N t cell recv size raw (site full.1) origin state siteID edgeID portID geom
    original live host hdr body factors bank slot digits T pr u (finCongr teamCount.symm u) number
    currentFrame sameMem cap gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) initialBase fEq r
    proposed startup hdr₀ cc installedFrame copied ?_ axis allocation marks query guesses gates addresses
    observed patch locations extras ?_ ids
  · rw [rawPath_banks,number,nuOwner]
    exact deck
  · simpa only [number] using roster

/-- Recover both immutable inputs from the same selected boot and continue the original prefix. -/
theorem PreparationFrame.sourceEquiv_originalPrefixRun
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      (publication.directory.directory publication.privatePlacement publication.livePlacement).length origin
      state siteID edgeID portID geom input original live host hdr body factors slot)
    (common : ∀ u,readings (pub replayZ.1 u) 0=publication.frame)
    (room : t.after.packed ≤ 2^w) (values : CubeConstants.valueBound t.id<2^w)
    (space : t.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1),t.cube.ScannerWords (readings (pub replayZ.1 u) 0) u.val (decl).1.val
      (fun j => (F.group j).val) (readings (pub replayZ.1 u)) (F.source replayZ.1 u) (decl).2)
    (constant : ∀ u,CubeConstants.Fields
      (CubeConstants.inArena template t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (readings (pub replayZ.1 u) 0) (CubeConstants.idBase t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (F.source replayZ.1 u))
    (scheduled : F.group=owns q.val.val.1)
    (u : Fin (R+1)) (teamCount : t.cube.teams=R+1)
    (same : (T.pub,(orig).owned.val)=(pub full.1 u,((vis) u).owned.val))
    (boot : F.BootLookupAt t fixed source builders q u)
    (programs : Site.Programs N)
    (hidden : (c : Fin t.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → Fin t.p.report.gadgets)
    (ids : ∀ e,t.id e=(gid e).val)
    (fEq : initialBase=fr) (r : ReceivedRows (fun _ : Fin t.cube.teams => report(initialBase,u)) t.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (startup : Fin t.cube.teams → StartupArena)
    (hdr₀ : PositiveFields t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap t.cube.teams t.dim w)
    (cc : Fin (t.cube.teams*t.dim*w) → Bool)
    (sameArena : boot.arena=startup (finCongr teamCount.symm u))
    (headerBits : (hdr₀.withSubtotals cc).bits=header)
    (sendAt : (boot.args u).dst=boot.arena.broadcastBase)
    (axis : Fin (t.cube.n+1))
    (allocation : ReportAllocation t.before t.after (t.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) t.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : t.FinishAddresses (startup (finCongr teamCount.symm u)) (ctl(u)) t.cube.header.profile t.cube.n t.cube.header.d
      t.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ input : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster t (t.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (d.teams*d.sites)) (readings parts.1.val.2.2) patch locations extras input)
    (cap : d.candidates ≤ t.cube.maxRows) :
    OriginalPrefixRun t hdr₀ gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) initialBase (ctl(u))
      t.p.siteWidth t.p.bodyCap startup r (finCongr teamCount.symm u) T pr proposed cc := by
  have sourceDeck := boot.prepared t fixed source F builders agree q reports D
  have rawHeader := boot.ownedHeader t fixed source F builders agree q reports (hdr₀.withSubtotals cc)
    (headerBits.trans (replayZ.1.property fixed).symm) sendAt
    ((congrArg StartupArena.header sameArena).trans addresses.headerSize) teamCount
    (teamCount ▸ addresses.teamsFit) addresses.wordPos addresses.endFit
  apply F.sourceEquiv_originalPrefixRunOnOwned fixed t N cell recv size raw positive site template origin state
    siteID edgeID portID geom input original live host hdr body factors slot builders agree q reports publication
    T pr reached common room values space scanner constant scheduled u teamCount same programs hidden gid ids fEq
    r proposed startup hdr₀ cc (boot.head.trans (congrArg StartupArena.frame sameArena)) sourceDeck ?_ axis allocation
    marks query guesses gates addresses observed patch locations extras roster cap
  rw [←sameArena]
  exact rawHeader

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSitePrefixRun.lean
section

/-! # The original report and tally prefix on the chosen signed sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type} {bits : P → ℕ} [Fintype A] [Fintype P] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (recv : A → Fin task.cube.cells) (amount : A → ℕ)

variable (positive : 0<task.cube.header.d)
open MotifBase MeanChoice GroupWeights
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Diagonal.ExternalSew.Fragments
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open RoutingISA.CompactMachine CellMacro.Generator ProcessorSlots JointHeader Physical.NativeLedger
open FiniteEvaluator Physical.NativeAssignments SignedTaskArena Packing.Inherited Packing.Inherited.Placement
local_atom "label" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells)
  task.cube.n task.cube.header.d positive

set_option quotPrecheck false
local_atom "ar" => task.cube
local_atom "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local_atom "grp" => declaredTeam ar decl label recv amount R
local_atom "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local_atom "count" => (D.directory pp lp).length
local_atom "total" => count+task.cube.header.d.choose 2
local_atom "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local_atom "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

open RoutingISA.SignedTaskArena Physical.NativeLedger RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

variable (arena : StartupArena)
    (headerData : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      task.cube.teams task.dim w) (claim : Fin (task.cube.teams*task.dim*w) → Bool)
    (previous : Fin 81 → VPVNP.BurstRAM.Word w) (origin fresh geomGates outputs field off ell literalCtl : ℕ)
    (fixed : Routing.Block (R+1))
    (F : PreparationFrame G wire task.cube (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) header pin (pub ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mac ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (reg ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mem ∘ (HeaderExterior.changeLayout skeleton wire same header).symm))
    (origins : Fin (R+1) → ℕ)
    {cb lb widthO outCount ns np : ℕ} {σ : Type} [Fintype σ] (progState : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns task.cube.cables np task.cube.cells cb lb widthO σ)
    (geometryInput : HeaderExterior wire header → Fin (R+1) → σ → Bool)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (reportHost : Fin D.entries → Fin task.cube.cells) (hdr : Fin D.entries → BundleHeader)
    (body factors : Fin D.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))

local_atom "frozen" => fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout task.before task.after x (ctl(u)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local_atom "source" => routedSourceReports task.cube N cell own slot label
  (fun u => report(frame,u)) reportHost frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))

variable (builders : F.Builders fixed task.id (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount)) (agree : F.SourceAgreement fixed (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))) builders)
  (q : {v : Declared task.cube (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) // (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).pins v.val}) (reports : (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).actual q.val.val)

local_atom "packet" => headerData.withSubtotals claim
local_atom "rawBase" => rawAddress arena task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "old(" u ")" => routingExtension (task.extension rawBase (Fin.val u) w previous)
  D origin task.cube.cables task.cube.cells
local_atom "payload" => declaredWords ar own decl q.val
local_atom "replayed" => F.replay fixed payload
local_atom "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local_atom "vis" => fun u => (visitsEquiv task.id ((pub ∘ back) full.1 u)
  ((mac ∘ back) full.1 u) ((reg ∘ back) full.1 u) ((mem ∘ back) full.1 u)).symm (full.2 u)
variable (T : PositiveTeam task.id SparseExterior.driver n w) (pr : T.Prefix)
local_atom "orig" => prefixVisits T pr
local_atom "fr" => (T.pub 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origins u) task.cube.cables task.cube.cells D.entries
local notation3 (prettyPrint := false) "frameCast(" u "," h ")" => congrArg (fun v => report(v,u)) h
local notation3 (prettyPrint := false) "ownedBy(" eqn ")" => (finCongr eqn) ∘ own q.val.val.1
local notation3 (prettyPrint := false) "observedPath(" programs "," hidden ")" => rawPath N cell edgeID programs own q.val.val hidden

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000

/-- Register the public writer and ordinary report/kernel continuation on one
actually attained signed frame. Its public data, lookup deck, tally subtotal
and owned return all come from the chosen site's chronological prefix. -/
theorem PreparationFrame.SelectedLookupSites.originalPrefixRun
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (snap : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
              (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (sameReturn : (T.pub,(orig).owned.val)=((pub ∘ back) full.1 u,((vis) u).owned.val))
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (fEq : frame=fr) (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocation : ReportAllocation task.before task.after (task.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) task.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows) :
    OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim := by
  let x := back (replayed).1
  let memory := chosen.site x u
  have space : task.after.packed≤2^w := by
    apply Nat.le_trans _ addresses.endFit.le
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,DiagonalResidueRAM.gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits,AfterTasks.localBase,AfterTasks.fresh,
      AfterTasks.descriptors,AfterTasks.refs]
    omega
  have axes : task.cube.header.a=task.cube.n+1 := by rw [memory.input.geometry]; rfl
  let bank := bankData q.val.val.2 task.cube.header.packetBase task.cube.singleBank
  let numbering := Fin.valEmbedding ∘ own q.val.val.1
  have capacity := (CubeAllocation.team_count task.cube bank.axis numbering u.val).trans_eq addresses.vertices
  have shared := chosen.sharedCubeWords (fun y j => by
    obtain ⟨ret,seen,_⟩ := chosen.attained y j
    exact ⟨previous,origin,task.cube.cables,task.cube.cells,rawBase,w,seen.oldWords⟩) valid axes space
  have groups := F.groupMap ar label recv amount chosen.projection.groupNumber q.val
  have ready := PreparationFrame.SelectedLookupSites.signedOwnedReadback G skeleton header task D pp lp pin guess
    dst ib hb sb frame receivingBase owner word pub mac reg mem host key sizes N cell label recv amount wire same
    arena packet previous origin fresh geomGates outputs field off ell literalCtl fixed source F builders agree q reports
    snap charge tail chosen cube valid axes baseRoom addresses.headerSize addresses.position addresses.endFit space
    teamCount addresses.teamsFit addresses.wordPos values cubeRoom u dest dim capacity addresses.digitsFit.le
  exact F.sourceEquiv_originalPrefixRunOnOwned (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) fixed task N cell recv amount word positive
    (fun y j => chosen.site (back y) j) (task.lookupFrame 0) origins progState siteID edgeID portID geom geometryInput
    original live reportHost hdr body factors slot builders agree q reports chosen.publication T pr reached
    (chosen.commonFrame (replayed).1) space values cubeRoom (fun j => (shared (replayed).1 j).scanner)
    (fun j => (shared (replayed).1 j).fields (task.lookupFrame 0)) groups u teamCount sameReturn programs hidden
    gid ids fEq r proposed (fun _ => arena) headerData claim (memory.origin.trans baseRoom) ready.2.1 ready.2.2
    axis allocation marks query guesses gates addresses observed patch locations extras roster cap

/-- Register all issued report and continuation operands on the chosen frame.
The admitted route decoder supplies the remaining ownership equality uniformly
over every original source proposal and subtotal. -/
theorem PreparationFrame.SelectedLookupSites.registerOriginalPrefix
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (snap : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
              (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (fEq : frame=fr) (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocation : ReportAllocation task.before task.after (task.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) task.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows) :
    RegisteredOriginalPrefix (T.pub,(orig).owned.val) ((pub ∘ back) full.1 u,((vis) u).owned.val)
      (OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim) := by
  refine ⟨fun sameReturn => ?_⟩
  exact PreparationFrame.SelectedLookupSites.originalPrefixRun G skeleton header task D pp lp pin guess dst ib hb sb
    frame receivingBase owner word pub mac reg mem host key sizes N cell recv amount positive wire same arena
    headerData claim previous origin fresh geomGates outputs field off ell literalCtl fixed F origins progState siteID
    edgeID portID geom geometryInput original live reportHost hdr body factors slot builders agree q reports T pr
    snap charge tail chosen reached cube valid baseRoom values cubeRoom u teamCount sameReturn dest programs hidden
    gid ids fEq r proposed axis allocation marks query guesses gates addresses observed patch locations extras roster cap

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSourceIssuance.lean
section

/-! # Issuing the original prefix from the selected frame's reached report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type} {bits : P → ℕ} [Fintype A] [Fintype P] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (recv : A → Fin task.cube.cells) (amount : A → ℕ)

variable (positive : 0<task.cube.header.d)
open MotifBase MeanChoice GroupWeights
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Diagonal.ExternalSew.Fragments
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open RoutingISA.CompactMachine CellMacro.Generator ProcessorSlots JointHeader Physical.NativeLedger
open FiniteEvaluator Physical.NativeAssignments SignedTaskArena Packing.Inherited Packing.Inherited.Placement
local_atom "label" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells)
  task.cube.n task.cube.header.d positive

set_option quotPrecheck false
local_atom "ar" => task.cube
local_atom "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local_atom "grp" => declaredTeam ar decl label recv amount R
local_atom "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local_atom "count" => (D.directory pp lp).length
local_atom "total" => count+task.cube.header.d.choose 2
local_atom "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local_atom "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

open RoutingISA.SignedTaskArena Physical.NativeLedger RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

variable (arena : StartupArena)
    (headerData : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      task.cube.teams task.dim w) (claim : Fin (task.cube.teams*task.dim*w) → Bool)
    (previous : Fin 81 → VPVNP.BurstRAM.Word w) (origin fresh geomGates outputs field off ell literalCtl : ℕ)
    (fixed : Routing.Block (R+1))
    (F : PreparationFrame G wire task.cube (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) header pin (pub ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mac ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (reg ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mem ∘ (HeaderExterior.changeLayout skeleton wire same header).symm))
    (origins : Fin (R+1) → ℕ)
    {cb lb widthO outCount ns np : ℕ} {σ : Type} [Fintype σ] (progState : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns task.cube.cables np task.cube.cells cb lb widthO σ)
    (geometryInput : HeaderExterior wire header → Fin (R+1) → σ → Bool)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (reportHost : Fin D.entries → Fin task.cube.cells) (hdr : Fin D.entries → BundleHeader)
    (body factors : Fin D.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))

local_atom "frozen" => fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout task.before task.after x (ctl(u)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local_atom "source" => routedSourceReports task.cube N cell own slot label
  (fun u => report(frame,u)) reportHost frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))

variable (builders : F.Builders fixed task.id (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount)) (agree : F.SourceAgreement fixed (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))) builders)
  (q : {v : Declared task.cube (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) // (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).pins v.val}) (reports : (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).actual q.val.val)

local_atom "packet" => headerData.withSubtotals claim
local_atom "rawBase" => rawAddress arena task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "old(" u ")" => routingExtension (task.extension rawBase (Fin.val u) w previous)
  D origin task.cube.cables task.cube.cells
local_atom "payload" => declaredWords ar own decl q.val
local_atom "replayed" => F.replay fixed payload
local_atom "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local_atom "vis" => fun u => (visitsEquiv task.id ((pub ∘ back) full.1 u)
  ((mac ∘ back) full.1 u) ((reg ∘ back) full.1 u) ((mem ∘ back) full.1 u)).symm (full.2 u)
variable (T : PositiveTeam task.id SparseExterior.driver n w) (pr : T.Prefix)
local_atom "orig" => prefixVisits T pr
local_atom "fr" => (T.pub 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origins u) task.cube.cables task.cube.cells D.entries
local notation3 (prettyPrint := false) "frameCast(" u "," h ")" => congrArg (fun v => report(v,u)) h
local notation3 (prettyPrint := false) "ownedBy(" eqn ")" => (finCongr eqn) ∘ own q.val.val.1
local notation3 (prettyPrint := false) "observedPath(" programs "," hidden ")" => rawPath N cell edgeID programs own q.val.val hidden

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000


/-- Read the uncast source allocation, marked bits and report tape on the same
physical layout that issued them. The selected site's public register gives the
current processor frame when the decoded ownership return is identified. -/
theorem PreparationFrame.SelectedLookupSites.issueSourcePrefix
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (snap : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
              (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocation : ReportAllocation task.before task.after (task.cube.cellWriter frame (ctl(u)) axis)
      (report(frame,u)) (r.cells (finCongr teamCount.symm u)) task.after.reportCursor)
    (marks : ∀ c ∈ r.cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    (returned : ∃ cur descriptor, Nonempty (ReportArgumentCut (orig).reports
      (proposed (finCongr teamCount.symm u)) cur descriptor))
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows)
    (issued : (Arg → Word w) × List (TeamRAM.Event w) × RoutingISA.Bank w × Memory w)
    (identified : issued=F.sourceOwnedAt fixed source builders agree q reports u) :
    RegisteredOriginalPrefix (T.pub,(orig).owned.val) issued
      (OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim) := by
  subst issued
  refine ⟨fun matched => ?_⟩
  have registers : T.pub=(pub ∘ back) full.1 u := congrArg Prod.fst matched
  have atFrame : frame=fr := ((congrArg (fun z : Arg → Word w => (z 0).val) registers).trans
    (chosen.site (back full.1) u).origin).symm
  obtain ⟨cur,desc,observed⟩ := returned
  have allocation' := r.allocationAtFrame task (ctl(u)) task.p.siteWidth task.p.bodyCap atFrame
    (finCongr teamCount.symm u) (ctl(u)) axis allocation
  have marks' := r.marksAtFrame task (ctl(u)) task.p.siteWidth task.p.bodyCap atFrame (finCongr teamCount.symm u) marks
  have tape := r.cutAtLayout (frameCast(u,atFrame)) proposed (finCongr teamCount.symm u) (orig).reports observed.some
  have registration := PreparationFrame.SelectedLookupSites.registerOriginalPrefix G skeleton header task D pp lp
    pin guess dst ib hb sb frame receivingBase owner word pub mac reg mem host key sizes N cell recv amount positive
    wire same arena headerData claim previous origin fresh geomGates outputs field off ell literalCtl fixed F origins
    progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot builders agree
    q reports T pr snap charge tail chosen reached cube valid baseRoom values cubeRoom u teamCount dest programs hidden
    gid ids atFrame r proposed axis allocation' marks' query guesses gates addresses tape patch locations extras roster cap
  exact registration.atSource matched

/-- On the physical processor frame, combine its allocated report rows and
marked positions with the registered tape returned on the original candidate
and the sparse patch produced on the very same argument invocation. -/
theorem PreparationFrame.SelectedLookupSites.issueSourcePrefixAtFrame
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (snap : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
              (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (atFrame : frame=fr) (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocated :
      ReportAllocation task.before task.after (task.cube.cellWriter fr (ctl(u)) axis) (report(fr,u))
        ((r.atLayout (frameCast(u,atFrame))).cells (finCongr teamCount.symm u)) task.after.reportCursor ∧
      ∀ c ∈ (r.atLayout (frameCast(u,atFrame))).cells (finCongr teamCount.symm u),
        ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    (returned : ∃ cur descriptor, Nonempty (ReportArgumentCut (orig).reports
      ((r.assignmentsAtLayout (frameCast(u,atFrame)) proposed) (finCongr teamCount.symm u)) cur descriptor))
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ (Orig : Type) (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
        (geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2),
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows)
    (issued : (Arg → Word w) × List (TeamRAM.Event w) × RoutingISA.Bank w × Memory w)
    (identified : issued=F.sourceOwnedAt fixed source builders agree q reports u) :
    RegisteredOriginalPrefix (T.pub,(orig).owned.val) issued
      (OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim) := by
  obtain ⟨cur,desc,observed⟩ := returned
  obtain ⟨Orig,patch,locations,extras,built,produced⟩ := roster
  rw [identified]
  exact PreparationFrame.SelectedLookupSites.registerOriginalPrefix G skeleton header task D pp lp pin guess
    dst ib hb sb frame receivingBase owner word pub mac reg mem host key sizes N cell recv amount positive
    wire same arena headerData claim previous origin fresh geomGates outputs field off ell literalCtl fixed F
    origins progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot
    builders agree q reports T pr snap charge tail chosen reached cube valid baseRoom values cubeRoom u teamCount
    dest programs hidden gid ids atFrame r proposed axis allocated.1 allocated.2 query guesses gates addresses
    observed.some patch locations extras ⟨built,produced⟩ cap

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSourceReadIssuance.lean
section

/-! # Issuing the original selected prefix from its reported physical reads -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type} {bits : P → ℕ} [Fintype A] [Fintype P] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (recv : A → Fin task.cube.cells) (amount : A → ℕ)

variable (positive : 0<task.cube.header.d)
open MotifBase MeanChoice GroupWeights
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Diagonal.ExternalSew.Fragments
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open RoutingISA.CompactMachine CellMacro.Generator ProcessorSlots JointHeader Physical.NativeLedger
open FiniteEvaluator Physical.NativeAssignments SignedTaskArena Packing.Inherited Packing.Inherited.Placement
local_atom "label" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells)
  task.cube.n task.cube.header.d positive

set_option quotPrecheck false
local_atom "ar" => task.cube
local_atom "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local_atom "grp" => declaredTeam ar decl label recv amount R
local_atom "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local_atom "count" => (D.directory pp lp).length
local_atom "total" => count+task.cube.header.d.choose 2
local_atom "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local_atom "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

open RoutingISA.SignedTaskArena Physical.NativeLedger RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

variable (arena : StartupArena)
    (headerData : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      task.cube.teams task.dim w) (claim : Fin (task.cube.teams*task.dim*w) → Bool)
    (previous : Fin 81 → VPVNP.BurstRAM.Word w) (origin fresh geomGates outputs field off ell literalCtl : ℕ)
    (fixed : Routing.Block (R+1))
    (F : PreparationFrame G wire task.cube (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) header pin (pub ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mac ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (reg ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mem ∘ (HeaderExterior.changeLayout skeleton wire same header).symm))
    (origins : Fin (R+1) → ℕ)
    {cb lb widthO outCount ns np : ℕ} {σ : Type} [Fintype σ] (progState : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns task.cube.cables np task.cube.cells cb lb widthO σ)
    (geometryInput : HeaderExterior wire header → Fin (R+1) → σ → Bool)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (reportHost : Fin D.entries → Fin task.cube.cells) (hdr : Fin D.entries → BundleHeader)
    (body factors : Fin D.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))

local_atom "frozen" => fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout task.before task.after x (ctl(u)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local_atom "source" => routedSourceReports task.cube N cell own slot label
  (fun u => report(frame,u)) reportHost frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))

variable (builders : F.Builders fixed task.id (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount)) (agree : F.SourceAgreement fixed (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))) builders)
  (q : {v : Declared task.cube (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) // (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).pins v.val}) (reports : (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).actual q.val.val)

local_atom "packet" => headerData.withSubtotals claim
local_atom "rawBase" => rawAddress arena task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "old(" u ")" => routingExtension (task.extension rawBase (Fin.val u) w previous)
  D origin task.cube.cables task.cube.cells
local_atom "payload" => declaredWords ar own decl q.val
local_atom "replayed" => F.replay fixed payload
local_atom "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local_atom "vis" => fun u => (visitsEquiv task.id ((pub ∘ back) full.1 u)
  ((mac ∘ back) full.1 u) ((reg ∘ back) full.1 u) ((mem ∘ back) full.1 u)).symm (full.2 u)
variable (T : PositiveTeam task.id SparseExterior.driver n w) (pr : T.Prefix)
local_atom "orig" => prefixVisits T pr
local_atom "fr" => (T.pub 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origins u) task.cube.cables task.cube.cells D.entries
local notation3 (prettyPrint := false) "frameCast(" u "," h ")" => congrArg (fun v => report(v,u)) h
local notation3 (prettyPrint := false) "ownedBy(" eqn ")" => (finCongr eqn) ∘ own q.val.val.1
local notation3 (prettyPrint := false) "observedPath(" programs "," hidden ")" => rawPath N cell edgeID programs own q.val.val hidden

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000


/-- Issue the original prefix using the returned bank, memory and both actual
costs at the selected site. The frame's site table and writer projection are
the same ones carrying its checked sparse reports. -/
theorem PreparationFrame.SelectedLookupSites.issueSourcePrefixAtFrameOfReads
    {evidence : ∀ x : HeaderExterior skeleton header, (u : Fin (R+1)) → atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (snapshots : ∀ x u, ∃ (after : RoutingISA.Bank w) (memory : Memory w) (before elapsed : ℕ),
      (chosen.site x u).OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
        (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 after memory before elapsed)
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (atFrame : frame=fr) (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocated :
      ReportAllocation task.before task.after (task.cube.cellWriter fr (ctl(u)) axis) (report(fr,u))
        ((r.atLayout (frameCast(u,atFrame))).cells (finCongr teamCount.symm u)) task.after.reportCursor ∧
      ∀ c ∈ (r.atLayout (frameCast(u,atFrame))).cells (finCongr teamCount.symm u),
        ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    (returned : ∃ cur descriptor, Nonempty (ReportArgumentCut (orig).reports
      ((r.assignmentsAtLayout (frameCast(u,atFrame)) proposed) (finCongr teamCount.symm u)) cur descriptor))
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ (Orig : Type) (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
        (geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2),
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows)
    (issued : (Arg → Word w) × List (TeamRAM.Event w) × RoutingISA.Bank w × Memory w)
    (identified : issued=F.sourceOwnedAt fixed source builders agree q reports u) :
    RegisteredOriginalPrefix (T.pub,(orig).owned.val) issued
      (OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim) := by
  let Snapshot := (RoutingISA.Bank w × Memory w) × ℕ × ℕ
  let snap (_ : HeaderExterior skeleton header) (_ : Fin (R+1)) (a : Snapshot) := a.1
  let charge (_ : HeaderExterior skeleton header) (_ : Fin (R+1)) (a : Snapshot) := a.2
  let tail (x : HeaderExterior skeleton header) (u : Fin (R+1)) (_ : atSite(x,u)) (_ : Snapshot) := True
  let copied : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Snapshot, site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
          (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
          (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace) := by
    refine ⟨chosen.site,?_,chosen.projection⟩
    intro x u
    obtain ⟨after,memory,before,elapsed,trace⟩ := snapshots x u
    exact ⟨((after,memory),before,elapsed),trace,True.intro⟩
  exact PreparationFrame.SelectedLookupSites.issueSourcePrefixAtFrame G skeleton header task D pp lp pin guess
    dst ib hb sb frame receivingBase owner word pub mac reg mem host key sizes N cell recv amount positive
    wire same arena headerData claim previous origin fresh geomGates outputs field off ell literalCtl fixed F
    origins progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot
    builders agree q reports T pr snap charge tail copied reached cube valid baseRoom values cubeRoom u teamCount
    dest programs hidden gid ids atFrame r proposed axis allocated query guesses gates addresses returned roster cap
    issued identified

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBareAssignmentReturns.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Reconstructing chronological report assignments from all pointwise cuts -/

namespace TeamContraction.ProcessorSlots.BootedPinStart

open Cube.Physical RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve dim tally : ℕ} {ar : CubeArena.Layout}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local_atom "Fields" => PositiveFields reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : RawBroadcast ar,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}
local_atom "FieldsAt" => PreparedFields (Fin d → Bool) Hist
  (Fin ((R+1)*dim*tally) → Bool) Route Report

open DiagonalTallyCellReports

/-- The report cuts on the individual native prefixes of all original field tuples. -/
abbrev BareAssignmentReturns
    (key : ∀ (i : Fin d → Bool) (q : Hist), (Σ v : Route q, Report i q v) → Fin (R+1) → ReportInputKey)
    :=
  PLift (∀ (f : FieldsAt) (u : Fin (R+1)), let z := routedBareTuple routed f
    ∃ cur desc, Nonempty (ReportArgumentCut (((B z.1 u).start).visited (z.2 u)).reports
      ((key f.1 f.2.1 ⟨f.2.2.1, f.2.2.2.2⟩ u).2.2) cur desc))

/-- Assemble the chronological returns when every original source point supplies its own prior report. -/
noncomputable def bareReturnPackageOfPointCuts
    (key : ∀ (i : Fin d → Bool) (q : Hist), (Σ v : Route q, Report i q v) → Fin (R+1) → ReportInputKey)
    (cuts : ∀ (i : Fin d → Bool) (q : Hist) (c : Fin ((R+1)*dim*tally) → Bool)
        (v : Route q) (rs : Report i q v) (u : Fin (R+1)),
      pinnedReportCutAt G args pin L fixed hw size base fit ar headerWidth U ib hb sb guess id i (code q) c
        ((routed i q c).symm ⟨v,rs⟩) u ((key i q ⟨v,rs⟩ u).2.2)) : BareAssignmentReturns routed key :=
  PLift.up <| fun (f : FieldsAt) (u : Fin (R+1)) =>
    let k := key f.1 f.2.1 ⟨f.2.2.1,f.2.2.2.2⟩ u
    routedBareTuple_reportCut (ar:=ar) (B:=B) (code:=code) (Route:=Route) (Report:=Report) routed f u k.2.2
      (cuts f.1 f.2.1 f.2.2.2.1 f.2.2.1 f.2.2.2.2 u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFundedRosterOnVisits.lean
section

/-! # The funded roster on the actual sparse argument visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local_atom "pub" => (U agent).pub
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local_atom "visit" => PinStart.visits id U p
local_atom "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

local_atom "R" => a.controlRows team frame offsets ctl live ports
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)

/-- Read the roster and the call input from the same funded launch after
identifying the physical memory at the end of fragment generation. -/
theorem SparseEmission.NativeInputAt.rosterOnVisits {description : ℕ}
    (launch : SparseEmission.NativeInputAt id U p e patch row description)
    (atMemory : e.output=(stages).1.val.2.2) :
    ProducedRoster a R (readings (stages).1.val.2.2) patch.placed patch.geometry patch.extra launch.native.source :=
  congrArg (fun mem : Memory w =>
    ProducedRoster a R (readings mem) patch.placed patch.geometry patch.extra launch.native.source) atMemory ▸ launch.roster

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

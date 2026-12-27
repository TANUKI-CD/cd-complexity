-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalObservedDispatchReportRows
import OAI.Computability.BorderVNP.DiagonalReturnedPreparedOriginalRows
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalCalendarSortedOutputWords
import OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportOperation
import OAI.Computability.BorderVNP.DiagonalCalendarNativeRegisteredGeometry
import OAI.Computability.BorderVNP.DiagonalCalendarClockFromOriginalRequests
import OAI.Computability.BorderVNP.DiagonalSignedEmittedPrivateBudget
import OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.DiagonalCalendarOwnerReadTransport

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalReturnedDispatchOriginalRows.lean
section

/-! # The report source and sampled roster on a registered candidate's own return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local_atom "key" => fun v : N.Site => (cell v).val
local_atom "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
open CompactMachine
variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : PinStart.JointPrefix t.id U)
local notation3 (prettyPrint := false) "visit" u => PinStart.visits t.id U (active u)
variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot counts U active}
/-- All six issued-source report readbacks on the recorded calendar lookup's
own physical bank and digits, using its actual pin and returned emitter. -/
theorem ReturnedCandidateReports.reportsAtOwnDispatch
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2) counts (outputs:=outputs) (x:=x) q)
    {u : Fin (R+1)}
    {fit : (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (visit u).reports.val.2.2)).Fits w
      (readings (visit u).reports.val.2.2)}
    {cells : t.fragments.cells=(FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (visit u).reports.val.2.2)).cells}
    (emitted : FragmentRows.SparseEmission t _ (visit u).reports.val.2.2 fit cells)
    (pointer : readings (visit u).reports.val.2.2 (((U u).pub 0).val+92)=ctl(u)) :
    DispatchReportRows t u (ports:=d.teams*d.sites) (origin u) (base(u)) host (U u).pub
      (visit u).controls.val.2.2 (bodyAt(u)) (counts u)
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) d.description
      (readings (Packing.Directory.ISA.publish (site u).middle (base(u)) receiving (d.directory pp lp)))
      (readings emitted.output) ((source).cells q u) := by
  have initial := (site u).input
  rw [actual.literal u] at initial
  have entry := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims (site u).pad
    raw (site u).actual initial
  rw [actual.address u] at entry
  have stamped := (congrArg (fun m' : Memory w => NativeEntry t.cube (base(u)) (ctl(u))
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) R _ (readings m') _) (site u).actual).mp entry
  have prepared := ReturnedCandidateReports.preparedOriginalRows N t cell recv size raw site origin state
    siteID edgeID portID F original live host hdr body factors bank slot counts U active actual u
  exact (visit u).reportsAtMatchingFrame t u (origin u) (base(u)) host hdr body factors (bank u) (counts u)
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) d.description stamped (actual.opened.2 u)
    (actual.space u) ((source).cells q u) prepared emitted pointer

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalStoredReportContext.lean
section

/-! # The original funded report at the field and team of its payer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta

/-- Operands shared by the coordinate and mark proofs for an original report.
`payerType` is the type of the actual paying operation after its report argument. -/
structure StoredReportPoint where
  /-- Calendar operands with the original field decoder and its route checks. -/
  route : Array Expr
  /-- The calibration arguments through the charged chart. -/
  chart : Array Expr
  /-- The table arguments followed by the actual field's history. -/
  history : Array Expr
  /-- The issued field on the original route. -/
  field : Expr
  /-- The team returning this report. -/
  team : Expr
  /-- The emitted report with the payer's native schema and directory size. -/
  report : Expr
  /-- The remaining obligations of the selected payer after it receives the report. -/
  payerType : Expr
  /-- The retained-payload mark theorem specialized to this history. -/
  markBounds : Expr
  /-- The type of the bank recording the payload's marks. -/
  bankType : Expr

private def throughInput (inputs values : Array Expr) (key : Name) : MetaM (Array Expr) := do
  let some i ← inputs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == key) |
    throwError "the original calendar is missing its {key} operand"
  return values.extract 0 (i+1)

/-- Bind the actual field and team of the payer constructed from the original
route checks. Its report uses the directory cardinality of this history's
retained payload, and the port instance from the payer's own telescope. -/
def withStoredReportOnOriginalInputs (build : StoredReportPoint → MetaM Expr) : MetaM Expr :=
  withCheckedRouteOperands ``routeInputsOnOriginalReports fun inputs route => do
    let some oper ← inputs.findM? (fun x => return (← x.fvarId!.getDecl).userName == `oper) |
      throwError "the original calendar has no operative execution"
    let chargeInputs := route.pop ++ #[← mkProjection oper `post, route.back!]
    let payer := mkAppN (← mkConstWithLevelParams ``chargeReportOnOriginal) chargeInputs
    let (chart, tables) ← forallTelescope (← getConstInfo ``FrozenRouteChecks).type fun fields _ => do
      return (← throughInput fields route `chargeFit, ← throughInput fields route `values)
    withLocalDeclD `f (← nextIssuedInput payer) fun field => do
      withLocalDeclD `u (← nextIssuedInput (mkApp payer field)) fun team => do
        let history := tables.push (mkProj ``Sigma 0 (mkProj ``Sigma 1 field))
        let marks := mkAppN (← mkConstWithLevelParams ``frozenFundedReportMarksOfPayload) history
        let .forallE bank bankType _ _ ← whnf (← inferType marks) |
          throwError "the original payload is missing its bank"
        unless bank.eraseMacroScopes == `bank do throwError "expected the retained report bank"
        let .forallE _ directoryIndex _ _ ← whnf bankType |
          throwError "the original bank has no directory index"
        let some fin ← whnfUntil directoryIndex ``Fin |
          throwError "the original directory does not have a finite index"
        let issued := mkApp2 payer field team
        forallBoundedTelescope (← inferType issued) (some 4) fun schema remaining => do
          let .forallE size _ atSize _ ← whnf remaining | throwError "expected the report cardinality"
          unless size.eraseMacroScopes == `J do throwError "expected the original report's directory size"
          let .forallE name reportType body info ← whnf (atSize.instantiate1 fin.getAppArgs.back!) |
            throwError "the payer has no original report"
          withLocalDecl name info reportType fun report => do
            let point : StoredReportPoint := {
              route := route
              chart := chart
              history := history
              field := field
              team := team
              report := report
              payerType := body.instantiate1 report
              markBounds := marks
              bankType := bankType }
            mkLambdaFVars (#[field,team] ++ schema.push report) (← build point)

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedOwnedPrefixPacket.lean
section

/-! # The actual frozen prefix packet with its physical owner table and retained shape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 4500000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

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
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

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
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local_atom "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local_atom "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin
local_atom "bottom" =>
  plan.signedCellBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local_atom "coreBundle" =>
  plan.signedReportCoreBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local_atom "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

open BurstRAM CellDispatch CompactMachine SparseExterior CellMacro.Generator
open Site.Programs
local_atom "keyN" => fun v => ((B).cell v).val
local_atom "progs" => fun v => ((B).programs v).program




open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native


open FragmentRows TypedTaskBuilder Evaluator.ScheduleClock SignedTaskArena
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket CellPacket.Supplement

set_option quotPrecheck false
set_option maxHeartbeats 4600000 in
/-- Acquire the true source, owner words, logical pre-call input and held
placement from a single invocation of the actual selected packet compiler. -/
theorem ownedPrefixPacket (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (owners published : Fin (B).siteRows → ℕ)
    (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    (src : ∀ t,ReportAssignments ((received v).cells t))
    {tags hdr depth₀ depth₁ ctl offsets liveBase portCount : ℕ}
    (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ)
    {cursor : ReportCursor}
    (U : Fin (R+1) → PinStart SparseExterior.driver (k+1) rw)
    (active : PinStart.JointPrefix (cube.cubeID e) U) :
  let pub := (U u).pub
  let mac := CompactMachine.install SparseExterior.driver (k+1) (U u).routines
  let visit := PinStart.visits (cube.cubeID e) U (active u)
  let initial := visit.controls.val.2.2
  let report := visit.reports
  let parts := (Evaluator.ScheduleClock.argumentVisitsEquiv pub mac report.val.2.1 report.val.2.2).symm visit.arguments
  let head := readings pub 0
  let mem := readings report.val.2.2
  let f := FragmentRows.Layout.fromFrame head mem
  let scan := (task).controlRows u.val head offsets ctl liveBase portCount
  let top := descriptorBank (ctl+37) depth₀
  let span := (deliveries).description
  let inputSize := k+1
  let rl := charts u
  let reports := (received v).cells u
  let pubRoom := cells+1+directory.words.length+(cells+1) ≤ 2^depth₀
  let descRoom := cells+1+(Schema.coords (directory.referenceRows ptr).length).length+(cells+1) ≤ 2^depth₁
  let issuingTeam := fun c : Fin cells => (B).owners v.1
    ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1))
  ∀ {bound : ℕ} (axis : Fin ((task).cube.n+1))
    {args : Key → ℕ} (_out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (_addresses : ∀ i, args (ptr i)=(sourceSlot) i) (_alloc : ReportAllocation (task).before (task).after ((task).cube.cellWriter head ctl axis) rl reports cursor)
    (_seed : PreparedReportInput pub initial reports cursor span)
    (fragmentFit : (f).Fits rw mem) (_pointer : mem (head+92)=ctl)
    (_place : (task).SparsePlacement head ctl) (_sparseGeometry : SparseGeometry (task) f offsets ctl)
    (cc : mem (head+11)=(task).cube.cells) {readerIn readerGuess readerGates : ℕ} (_limit : (task).endAddress rw readerIn readerGuess readerGates<2^rw)
    (_geometry : TaskSourceGeometry (task) head offsets ctl mem (some u.val))
    (_fromControls : ∀ z, ctl+37 ≤ z → z<(task).cube.header.header → readings initial z=base z)
    (_frameEq : (rl).frame=head)
    (_sorted : (scan).sorted=top) (_padded : (scan).padded=2^depth₁)
    (_stops : (scan).stops=(task).cube.cells+1+(Schema.coords (directory.referenceRows ptr).length).length)
    (_tableRoom : top+2*(2^depth₁) ≤ (task).cube.header.header)
    (_ranks : ∀ j : Fin (2^depth₁), base (top+(2^depth₁+j.val))<2^depth₁)
    (_ordered : DescriptorRanks ((task).cube.cells+1) (scan).stops depth₁ (scan).sorted base)
    {source : ℕ → ℕ} (_controls : (scan).Room rw) (_image : readings initial=(scan).published source)
    (_numeric : ∀ i, (task).cube.cellBank ≤ (sourceSlot) i ∧ (sourceSlot) i+span ≤ (task).cube.stop)
    (_boxRoom : ∀ i, hdr+(boxBody (body i)).length ≤ span) (_widths : ∀ i, (boxBody (body i)).length<2^hdr)
    (_hw : 0<rw) (_hW : rw ≤ inputSize)
    (_scratch : scratchWindow (inputSize) ≤ (task).p.scratchStride) (_burst : burstWindow (inputSize) ≤ (task).p.burstStride)

    (emission : SparseEmission (task) f (report).val.2.2 fragmentFit cc.symm)
    (_size : (scan).before (readings emission.output) (scan).cells=(reports).length)
    (_ordinal : ∀ j : Fin (reports).length, (reports)[j].number=globalCell (scan).toLayout (readings emission.output) j.val)
    (_bodiesAt : ∀ c : Fin (task).cube.cells, (scan).owner (readings emission.output) c.val=(scan).team →
      ∀ i, Sum.inr i∈directory.cellBoxes c.castSucc → Delivered (description:=span) mem ((sourceSlot) i) hdr (body i))
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((scan).before (readings emission.output) (scan).cells)) →
      SparseCell (task) f (report).val.2.2 data i.val)
    (_rowOrder : ∀ i, (rows i).number.val=globalCell (scan).toLayout (readings emission.output) i.val)
    (_paid : ∀ (hf : pubRoom) (hs : descRoom),
      let places := Terminal.placeAt (signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr) directory ptr base sourceSlot body (scan) (readings emission.output) hf hs)
      let fields := SparseEmission.globalCells (team:=u.val) (frame:=head) (offsets:=offsets) (ctl:=ctl)
        («live»:=liveBase) (ports:=portCount) emission rows
      ∀ c < (scan).cells, (scan).owner (readings emission.output) c=(scan).team →
        let logical := SparseExterior.logicalCell (places c) (seedExtras reports cursor c) (fields c).field
        (CompactFrame.pack rw (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤ TeamScales.width (inputSize) (1/2) ∧ logical.directory.ProfileWidths ∧ SparseExterior.clock rw logical.directory
            logical.privateWires (fields c).field ≤ (inputSize)^25)
    (_atBank : emission.bank=(parts).1.val.2.1) (_atMemory : emission.output=(parts).1.val.2.2)
    (_outer : (scan).Fields mem) (_word : mem (head+30)=rw)
    (_callLimit : mem (head+14)=(task).before.limit) (_taskAt : mem (head+89)=((task).tasks u.val head offsets ctl).tasks)
    (_controlWords : ∀ i : Fin 37, mem (ctl+i.val)=(task).controls i.val)
    (_returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc))
    (fieldHeader : Fin (deliveries).entries → Packing.BottomReports.BundleHeader)
    (_openRoom : (task).OpenRoom head offsets ctl liveBase portCount (deliveries).entries (2^bound) rw)
    (_openPlace : FiniteEvaluator.OpenSuffix.Placement ((task).openInputs u.val head offsets ctl liveBase portCount
      (deliveries).entries bound home fieldHeader) (task).cube (task).before head (readings (visit).owned.val.2.2))
    (_openReady : FiniteEvaluator.OpenSuffix.Ready ((task).openInputs u.val head offsets ctl liveBase portCount
      (deliveries).entries bound home fieldHeader) head (readings (visit).owned.val.2.2) rw)
    (_ownedWord : ∀ c : Fin cells,readings (visit).owned.val.2.2 ((task).cube.hostDirectory+2*c.val)=(issuingTeam c).val)
    (_restored : ∀ i : Fin ((received v).cells u).length, let c := (received v).order ⟨u,i⟩
      ((emission.globalCells (team:=u.val) (frame:=head) (offsets:=offsets) (ctl:=ctl) («live»:=liveBase)
        (ports:=portCount) rows c.val).field).values=List.ofFn
          (pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin v c)++
          ((src u).val.get (Fin.cast (src u).length.symm i)).bits),
    let roster := received v
    let chosenReports := roster.physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs
      (B).owners (B).slot pin owners bottom v (fun _ _ => false) roster.cells (fun _ => rfl) src
    let want := roster.sourceCall net (B).cell (B).siteID (B).edgeID (B).portID (B).programs
      (B).owners (B).slot pin owners bottom v (fun _ _ => false) chosenReports u
    PinStart.OwnedPrefixOutput (Site:=Fin (deliveries).entries) (team:=u.val) (offsets:=offsets)
      (ctl:=ctl) («live»:=liveBase) (ports:=portCount) (description:=span)
      (task) (cube.cubeID e) U (active u) issuingTeam emission rows
      (fun i : Fin (roster.cells u).length => (roster.order ⟨u,i⟩).val) want
      (fun patch _ => ∃ (hf : pubRoom) (hs : descRoom),
        let pl := signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr) directory ptr base sourceSlot body
          (scan) (readings emission.output) hf hs
        patch.placed=Terminal.placeAt pl ∧ patch.extra=seedExtras (roster.cells u) cursor ∧ TypedBatch.SourceShape pl directory) := by
  intro pub mac visit initial report parts head mem f scan top span inputSize rl reports pubRoom descRoom issuingTeam
    bound axis args out addresses alloc seed fragmentFit pointer place sparseGeometry cc readerIn readerGuess readerGates
    limit geometry fromControls frameEq sorted padded stops tableRoom ranks ordered source controls image numeric boxRoom
    widths hw hW scratch burst emission size ordinal bodiesAt data rows rowOrder paid atBank atMemory outer word callLimit
    taskAt controlWords returned fieldHeader openRoom openPlace openReady ownedWord restored roster chosenReports want
  let packet := plan.issuedPrefixPacket p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u pin owners published agree src
    directory ptr base U active out addresses alloc seed fragmentFit pointer place sparseGeometry cc limit geometry fromControls
    rfl frameEq sorted padded stops tableRoom ranks ordered controls image numeric boxRoom widths hw hW scratch burst emission
    size ordinal bodiesAt rows rowOrder paid atBank atMemory outer word callLimit taskAt controlWords returned restored
  exact PinStart.issuedPrefixReceipt (Site:=Fin (deliveries).entries) (team:=u.val) (offsets:=offsets)
      (ctl:=ctl) («live»:=liveBase) (ports:=portCount) (who:=issuingTeam) (task) (cube.cubeID e) U (active u) home fieldHeader axis openRoom openPlace openReady
      seed alloc emission pointer atMemory rows ownedWord (fun i : Fin (roster.cells u).length => (roster.order ⟨u,i⟩).val) want
      (fun patch _ => ∃ (hf : pubRoom) (hs : descRoom),
        let pl := signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr) directory ptr base sourceSlot body (scan) (readings emission.output) hf hs
        patch.placed=Terminal.placeAt pl ∧ patch.extra=seedExtras (roster.cells u) cursor ∧ TypedBatch.SourceShape pl directory)
      packet

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportSourcePlacement.lean
section

/-! # Reading the same source and report from equal occupied placement rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical
open scoped Classical

variable {D R r w link V g C m n entries desc : ℕ}
    {N : Network D (FreeBlock R V) (fun _ => g)} {cell : N.Site → Fin C}
    {edgeID : N.Edge ↪ Fin m} {portID : FreeBlock R V ↪ Fin n} {hg : 0<g}
    {room : r*(2*w+R*link)≤V*g} {origin stride : ℕ} {input : FreePort R r w → Bool}
    {ends : Bool → LiveBit N cell → Bool} {mem : Fin C → ℕ → ℕ}
    {pp lp pp' lp' : ℕ → ℕ × ℕ}
local_atom "D₀" => freeDirectory R r w link V g entries desc

/-- Each actual literal uses one finite live destination. Agreement at the
directory's occupied keys therefore transports the entire physical source. -/
theorem SourceWords.withKeyPlacements
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends mem)
    (keys : ∀ k,(D₀).keyPlacement pp lp k=(D₀).keyPlacement pp' lp' k) :
    SourceWords N cell edgeID portID hg room lp' origin stride input ends mem := by
  refine ⟨words.crossing,?_⟩
  intro z a c
  have key : lp (a.1.1.val*V+a.1.2.val)=lp' (a.1.1.val*V+a.1.2.val) :=
    keys (.inr a.1)
  have address : laneAddress lp' a=laneAddress lp a := by
    unfold laneAddress
    rw [key]
  rw [address]
  exact words.free z

/-- Read on the same native owner even when one index was reconstructed by
inverting the compact roster and the other by the original public selector. -/
theorem SourceWords.reindexOwners {T : Type*} (read : T → ℕ → ℕ) {left right : Fin C → T}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => read (left c)))
    (same : ∀ c,left c=right c) :
    SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => read (right c)) := by
  rw [←funext same]
  exact words

end Diagonal.ExternalSew.Fragments

namespace RoutingISA.SignedTaskArena

open Packing VPVNP.BurstRAM

/-- Equality on the native directory's finite keys suffices to keep the
publication and every downstream retained report word at the same memory. -/
theorem ReportWords.withKeyPlacements {w head base : ℕ} {a : Layout} {D : Directory.Layout}
    {m : Memory w} {pp lp pp' lp' : ℕ → ℕ × ℕ} {written result : ℕ → ℕ} {signed : Bool}
    (ret : ReportWords a head (readings (Directory.ISA.publish m head base (D.directory pp lp))) written result signed)
    (bounds : D.DestinationBounds) (keys : ∀ k,D.keyPlacement pp lp k=D.keyPlacement pp' lp' k) :
    ReportWords a head (readings (Directory.ISA.publish m head base (D.directory pp' lp'))) written result signed := by
  rwa [←D.directory_congr_keys pp lp pp' lp' bounds keys]

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFundedReportWordPlacement.lean
section

/-! # Transport the original report along the same placements as the funded writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing VPVNP.BurstRAM

/-- Equal private and live placement functions name the same published directory
at the same RAM, frame, owned output, and signed report. -/
theorem ReportWords.withEqualPlacements {w frame first base : ℕ} {a : Layout} {D : Directory.Layout}
    {m : Memory w} {pp lp pp' lp' : ℕ → ℕ × ℕ} {written out : ℕ → ℕ} {signed : Bool}
    (ret : ReportWords a frame (readings (Directory.ISA.publish m first base (D.directory pp lp))) written out signed)
    (placements : pp=pp' ∧ lp=lp') :
    ReportWords a frame (readings (Directory.ISA.publish m first base (D.directory pp' lp'))) written out signed := by
  obtain ⟨rfl,rfl⟩ := placements
  exact ret

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

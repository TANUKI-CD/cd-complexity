-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalFrozenControlReportAllocation
import OAI.Computability.BorderVNP.DiagonalObservedDispatchReportRows
import OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate
import OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords
import OAI.Computability.BorderVNP.DiagonalCalendarFundedReportIntervals
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerSourceSlots
import OAI.Computability.BorderVNP.DiagonalCalendarIssuedCellDirectory

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalIssuedCandidateReportEmission.lean
section

/-! # Preparing every sampled sparse report on the selected native network -/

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
set_option maxHeartbeats 9000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

open DiagonalTallyCellReports

/-- The iterator's physical ordinal is the number of its semantic report
row once the emitted row map and the table's stable ordering agree. -/
private theorem emittedReportOrdinals {l : ReportLayout} {rs : List (ReportCell l)} {n totalCells : ℕ}
    {pick : Fin rs.length → Fin totalCells} {rows : Fin n → Fin totalCells} {numberAt : ℕ → ℕ}
    (count : n=rs.length) (numbered : ∀ i : Fin rs.length, rs[i].number=(pick i).val)
    (ordered : ∀ i, (rows i).val=numberAt i.val) (matchRow : ∀ i,rows i=pick (Fin.cast count i)) :
    ∀ i : Fin rs.length,rs[i].number=numberAt i.val := by
  subst n
  intro i
  exact (numbered i).trans ((congrArg Fin.val (matchRow i)).symm.trans (ordered i))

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

open BurstRAM CompactMachine SparseExterior CellMacro.Generator
open FiniteEvaluator FragmentRows TypedTaskBuilder SignedTaskArena
open Packing.RoutingOutputs CellAddressPhysical
open CellSparse CellSparse.Packet CellSparse.Packet.Source
local_atom "literalW" => (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a)
local_atom "pp" => NativeDemands.privatePair net (B).cell (B).edgeID port deliveries original live gap
local_atom "lp" => NativeDemands.livePair net (B).cell (B).edgeID port deliveries original live gap

open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellPacket CellPacket.Supplement Packing.InheritedBank
local_atom "keyN" => fun v => ((B).cell v).val
local_atom "progs" => fun v => ((B).programs v).program
local_atom "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

local_atom "charge" => S.publicProgramFactor^T*mass
local_atom "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)) charge
local_atom "prRows" => 16*(e.count+1)
local_atom "fifth" => TeamScales.width (k+1) (1/5)
local_atom "fourth" => TeamScales.width (k+1) (1/4)
set_option quotPrecheck false
set_option cleanup.letToHave false in
set_option maxHeartbeats 24000000 in
/-- On an actual control and report return, the selected writer's emitted
roster, delivered boxes, compact fields and per-call work bounds all hold
on the same original packet. This precedes the private argument scan. -/
theorem issuedCandidateReportEmission (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    {pub : Arg → Word rw} {mac : TeamOpcode.Macros rw 8} {regs : RoutingISA.Bank rw} {ownedMem : Memory rw}
    (H : OpenSuffix.Inputs)
    (opened : Evaluator.Returns Evaluator.SignedPrep.controls pub mac regs ownedMem)
    (report : Evaluator.Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {cursor : ReportCursor} {ctl offsets liveBase portCount : ℕ} {axis : Fin ((task).cube.n+1)}
    (hg : 0<seedBlock) (freeRoom : r*(2*literalW+R*link)≤tiles*seedBlock) (input : FreePort R r literalW → Bool)
    (owners published : Fin (B).siteRows → ℕ) (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    {tags hdr depth₀ depth₁ : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ) {args : Key → ℕ} :
    let initial := opened.val.2.2
    let banks := (task).cube.cellWriter (pub 0).val ctl axis
    let head := readings pub 0
    let mem := readings report.val.2.2
    let f := FragmentRows.Layout.fromFrame head mem
    let scan := (task).controlRows u.val head offsets ctl liveBase portCount
    let rr := received v
    let rl := charts u
    let reports := rr.cells u
    let who := fun c : Fin cells => (B).owners v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1))
    let ends := routedEnds net (B).cell (B).owners (B).slot v
    ∀ (_ready : OpenSuffix.Ready H (pub 0).val (readings ownedMem) rw)
    (_openedPlacement : OpenSuffix.Placement H (task).cube (task).before (pub 0).val (readings ownedMem))
    (_firstFrame : (pub 0).val+112≤(task).cube.header.header) (_fieldWidth : rl.fieldWidth=hdr)
    (_intervals : SiteIntervals (l:=rl) reports (deliveries).description (arena).cellStride)
    (_fromHost : ∀ j : Fin (deliveries).entries, (∃ c∈reports, c.number=(home j).val) →
      (bundle j).delivered rl (deliveries).description (OpenSuffix.hostImage (pub 0).val (readings ownedMem)) ∧
      (bundle j).SiteRoom rl rw (deliveries).description)
    (_originals : ∀ c : Fin cells, ∀ j, Sum.inr j∈directory.cellBoxes c.castSucc → home j=c)
    (_seed : PreparedReportInput pub initial reports cursor (deliveries).description)
    (_allocation : ReportAllocation (task).before (task).after banks rl reports cursor)
    (_headers : CellPacket.WordsAt (readings initial) rl.headers ((reports).flatMap ReportCell.headerWords))
    (fits : (f).Fits rw mem) (cc : mem (head+11)=(task).cube.cells)
    (emission : SparseEmission (task) f report.val.2.2 fits cc.symm)
    (_ownerAfter : ∀ c : Fin cells, (scan).owner (readings emission.output) c.val=((who) c).val)
    (_wiring : Fragments.CableRows net (B).cell (B).edgeID port (f).host mem)
    (_counts : ∀ c : Fin cells, mem ((f).supplied+c.val)=suppliedSize net (B).cell c)
    (_bases : ∀ c : Fin cells, mem ((f).host.cells+2*c.val+1)=(arena).cellBank+c.val*(arena).cellStride)
    (memories : Fin (R+1) → Memory rw) (_atTeam : memories u=report.val.2.2)
    (_source : Fragments.SourceWords net (B).cell (B).edgeID port hg freeRoom lp (arena).cellBank (arena).cellStride
      input ends (fun c => readings (memories ((who) c))))
    {rawBase : ℕ} {placed : Memory rw} {written : ℕ → ℕ} {I : Type*} [Fintype I]
    {host : I → Fin cells} {index : I ↪ ℕ} {width : I → ℕ} {pinRegion : RoutingISA.Pins.Layout}
    (_slotted : Evaluator.SlottedWriter arena deliveries pp lp pinRegion pub placed rawBase host index width)
    (_retained : ReportWords (task) head (readings (Directory.ISA.publish placed head rawBase ((deliveries).directory pp lp))) written mem true)
    (_arenaFit : (arena).stop<2^rw)
    (_scratch : (task).p.scratchStride=SignedTaskArena.scratchWindow (k+1))
    (_out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (_addresses : ∀ j,args (ptr j)=(sourceSlot) j)
    (_hm : 0 < m) (_hr : 0 < r) (_short : seedBlock≤link) (_gpos : 0 < parameters.report.gadgets)
    (_ids : ∀ z, num (pos z)≤parameters.report.gadgets-1) (_occupied : ∀ x, owners ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (_scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (_scheduled : PrivateCallsAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (_digits : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (_hw : 0<rw) (_hW : rw≤k+1)
    (_returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) rl.gadgets
          rl.countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc)),
    CellPacketGeometry.History.Native.ReportArgumentEmission (a:=task) (p:=depth₀) (d:=depth₁) (H:=hdr)
      (length:=k+1) (description:=(deliveries).description) (ctl:=ctl) (offsets:=offsets) (team:=u.val)
      («live»:=liveBase) (ports:=portCount) directory ptr base sourceSlot body reports cursor report emission := by
  intro initial banks head mem f scan rr rl reports who ends ready openedPlacement firstFrame fieldWidth intervals fromHost originals seed allocation headers fits cc emission
    ownerAfter wiring counts bases memories atTeam source rawBase placed written I inst host index width pinRegion
    slotted retained arenaFit scratch out addresses hm hr short gpos ids occupied cost breadth exponent steps scale
    scheduled digits hw hW returned
  unfold CellPacketGeometry.History.Native.ReportArgumentEmission
  intro emitted
  let bank := opened.val.2.1
  let freeBank := fillFree hg freeRoom input (fun _ => false)
  let data := Fragments.endData net (B).cell (B).edgeID port freeBank ends
  let elected := (assignedReportReturnEquiv seed mac bank).symm report
  let src (t : Fin (R+1)) : ReportAssignments (rr.cells t) :=
    if h : t=u then h.symm ▸ elected else ⟨rr.cells t,rfl⟩
  have choice : (assignedReportReturnEquiv seed mac bank).symm report=src u := by simp [src,elected]
  let hf := Classical.choose out
  let hs := Classical.choose (Classical.choose_spec out)
  let built :=
    plan.issuedCalibratedSparseFields p fit W position code sites edges ports table words good seeds free count pos num
      hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u src report hg freeRoom input
      owners published agree directory ptr base seed allocation headers choice fits cc emission ownerAfter rfl rfl wiring counts
      bases memories atTeam source slotted retained arenaFit scratch out addresses hf hs hm hr short gpos ids occupied scale
      scheduled digits hw hW returned
  let size := built.choose
  let rows := built.choose_spec.choose
  have fieldRead := built.choose_spec.choose_spec
  have orderRows := fieldRead.1
  have issued := fieldRead.2.1
  have sourceWidth := fieldRead.2.2.1
  have ordinal := emittedReportOrdinals (rs:=reports) (totalCells:=cells) (rows:=fun j => (rows j).number)
    (pick:=fun i => rr.order ⟨u,i⟩) (numberAt:=globalCell scan.toLayout emitted) size
    (fun i => rr.number u i) (fun i => orderRows i) (fun j => (issued j).1)
  have delivered := plan.issuedBareReportBodiesAt p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u H opened report ready
    openedPlacement firstFrame fieldWidth allocation seed intervals fromHost directory originals emission size ordinal
  exact And.intro size <| And.intro ordinal <| And.intro delivered <| by
    refine ⟨data,rows,orderRows,?_⟩
    exact plan.issuedReachedBudget p fit W position code sites edges ports table words good seeds free count pos num
      hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u owners published agree src
      directory ptr base report out addresses allocation fits cc emission size rows orderRows issued sourceWidth hm hr short
      gpos ids occupied scale scheduled digits hw hW returned

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarMarkedReportEmission.lean
section

/-! # Private argument capacity on one observed report of the selected frozen program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe u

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
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local_atom "frame₁" => fun u : Fin (R₁+1) => ((selectedSites).publicWords u 0).val
local_atom "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "ids" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "labelIDs" => (ParseTable.numberedLabelEquiv ord l size₁).toEmbedding.trans Fin.valEmbedding
local_atom "bounds" => cal.frozenSpliceBounds grid
local_atom "seeds" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local_atom "words" => (geoSeed).eval x₁
local_atom "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "coreAt(" vs "," h ")" =>
  (plan₁).signedCoreDirectory prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p.privateGap
local notation3 (prettyPrint := false) "rowsAt(" vs "," h "," rt "," frames ")" =>
  (plan₁).signedReceivedRows prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p arenaBase cap₁ frames (fun _ => origin₁) (Subtype.val rt)
local_atom "wiring₁" => SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁) (width:=w₁+1)
  prog₁ (geo₁).fits free₁ pins₁

local_atom "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "num₁" => (fun z : paid.Entry => cube.scalarNumber paid (.inl z))
open Packing.RoutingOutputs Diagonal.ExternalSew CellPacketGeometry TerminalCells
local_atom "hooks₁" => Fintype.card scalarIDs
local_atom "short₁" => 60*logWidth (r₁) (l+1)
local_atom "live₁" => (R₁+1)*tiles
local_atom "shape₁" => boundaryShape S (d₁+1) T₁
local_atom "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local_atom "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local_atom "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local_atom "tpl₁" =>
  CellPacketGeometry.History.template sources₁ last₁ (scheduledBoxes dir₁ rfl num₁ grid.sites_pos)
    (cal.frozenPacketTags grid position).1 (cal.frozenPacketTags grid position).2
    (FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))
    (FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))



local notation3 (prettyPrint := false) "bundleAt(" vs "," h ")" =>
  (plan₁).signedReportBundle prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs words
    (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids (bounds).2.1 h
    cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p arenaBase cap₁

open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena RoutingISA.FragmentRows
open Packing.RoutingOutputs RoutingISA.Pins DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 14000 in
set_option cleanup.letToHave false in
private noncomputable def fundedEmissionOfMarkedSite
    (funding : FrozenPrivateFundingAt cube b header (l+1)) (values : matrices) (hist : histAt(values))
    (rt : (coreAt(values,hist)).Route cube.width) (u : Fin (R₁+1))
    {pub : Arg → Word w₁} {mac : TeamOpcode.Macros w₁ 8} {regs : RoutingISA.Bank w₁} {ownedMem : Memory w₁}
    (stage : OpenSuffix.Inputs) (advance : Returns SignedPrep.controls pub mac regs ownedMem)
    (run : Returns prepareCellReports pub mac advance.val.2.1 advance.val.2.2)
    (axis : Fin (cube.pred+1))
    (input : FreePort R₁ r₁ ((UniversalMachine.programPrefix prog₁).length+(cutWidth (l+1)+extra₁)) → Bool)
    {ram : ℕ → ℕ} (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values hist ram) :=
  let planner := cal.frozenPlannerTask grid qpos position chart reader chargeFit
  let core := coreAt(values,hist)
  let dir := cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values hist
  let ptr := fun j : Fin J₁ => (Sum.inl (Sum.inr j) : (tpl₁).Fields)
  let tabs := bases origin₁ planner.cube.cables planner.cube.cells (directory₁).entries
  let liveCount := (directory₁).teams*(directory₁).sites
  let ctl := controlsBase origin₁ planner.cube.cables planner.cube.cells (directory₁).entries liveCount
  let assigned := cal.frozenPlannerPublishedSourceSlots grid qpos position chart reader chargeFit values hist marked
  let owners := cal.frozenIssuedOriginalReceiver grid qpos position chart reader chargeFit values hist marked
  let quotas := cal.frozenPrivateFunding grid qpos position chart reader chargeFit funding
  let intervals := cal.frozenFundedReportIntervals grid qpos position chart reader chargeFit funding values hist rt u
  let finished := cal.frozenIssuedDirectory_returned grid qpos position chart reader chargeFit values hist ram marked.1
  let anchor := (bounds).2.1.block
  let adj := GridHosts.gridRoom (V:=tiles) wiring₁ Fintype.card_pos
  let issue := (plan₁).issuedCandidateReportEmission prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁
    values words (leafAt(values)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 hist cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p
    arenaBase cap₁ frame₁ (fun _ => origin₁) rt.val u stage advance run anchor adj input core.owner core.owner (fun _ => rfl)
    (hdr:=header*logWidth r₁ (l+1)) (depth₀:=(tpl₁).publicDepth) (depth₁:=(tpl₁).chunkDepth)
    (axis:=axis) (cursor:=planner.after.reportCursor) (ctl:=ctl) (offsets:=tabs.ends) («liveBase»:=tabs.livePairs)
    (portCount:=liveCount) dir ptr ram (args:=assigned.choose)
  PLift.up <| fun ready place low fromHost seed alloc headers fit cc emission owned wiring counts address memories here wordsAt
    {rawBase : ℕ} {placed : Memory w₁} {written : ℕ → ℕ} {I : Type} [Fintype I]
    {host : I → Fin cells₁} {idx : I ↪ ℕ} {width : I → ℕ} {pins : RoutingISA.Pins.Layout} slotted keep arenaFit =>
    show ReportArgumentEmission (p:=(tpl₁).publicDepth) (d:=(tpl₁).chunkDepth) (H:=header*logWidth r₁ (l+1))
      («description»:=(directory₁).description) (length:=l+1) (ctl:=ctl) (offsets:=tabs.ends)
      (team:=u.val) («live»:=tabs.livePairs) (ports:=liveCount) dir ptr ram
      (fun j => (bundleAt(values,hist) j).header.siteSlot) (fun j => (bundleAt(values,hist) j).factors)
      ((rowsAt(values,hist,rt,frame₁)).cells u) planner.after.reportCursor run emission from
    issue ready place low rfl intervals.1 fromHost (fun c j inside => (owners c j).mp inside)
      seed alloc headers fit cc emission owned wiring counts address memories here wordsAt
      (rawBase:=rawBase) (placed:=placed) (written:=written) (host:=host) (index:=idx) (width:=width) (pinRegion:=pins)
      slotted keep arenaFit rfl assigned.choose_spec.1 assigned.choose_spec.2 hm quotas.1.batch quotas.1.short
      quotas.1.gadgets quotas.2.1 core.owner_site (by simpa only [one_mul] using quotas.1.scale)
      quotas.2.2.2.1 quotas.2.2.2.2.1 quotas.2.2.2.2.2.1 quotas.2.2.2.2.2.2.1
      (fun c => ⟨(finished c).1,(finished c).2 (header*logWidth r₁ (l+1))⟩)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 14000 in
/-- At the true original program and report layout the marked site directory supplies all
selected scalars, report sizes, receiver addresses, and private time bounds. -/
theorem SignedCalendarAt.frozenMarkedReportEmission
    (funding : FrozenPrivateFundingAt cube b header (l+1)) (values : matrices) (hist : histAt(values))
    (rt : (coreAt(values,hist)).Route cube.width) (u : Fin (R₁+1))
    {pub : Arg → Word w₁} {mac : TeamOpcode.Macros w₁ 8} {regs : RoutingISA.Bank w₁} {ownedMem : Memory w₁}
    (stage : OpenSuffix.Inputs) (advance : Returns SignedPrep.controls pub mac regs ownedMem)
    (run : Returns prepareCellReports pub mac advance.val.2.1 advance.val.2.2)
    (axis : Fin (cube.pred+1))
    (input : FreePort R₁ r₁ ((UniversalMachine.programPrefix prog₁).length+(cutWidth (l+1)+extra₁)) → Bool)
    {ram : ℕ → ℕ} (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values hist ram) :
    type_of% ((fundedEmissionOfMarkedSite cal grid qpos position chart reader chargeFit funding values hist rt u
      stage advance run axis input marked).down) :=
  (fundedEmissionOfMarkedSite cal grid qpos position chart reader chargeFit funding values hist rt u
    stage advance run axis input marked).down

end Diagonal

end BorderVNP
end Computability
end OAI

end

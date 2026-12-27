-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCompletedReader
import OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalRoutedCoreReadback.lean
section

/-! # Original routed source rows inside a complete native preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

/-- The report proposals of the jointly decoded source, indexed by actual
owner ordinals before its independent private bank bits are supplied. -/
abbrev Proposals (i : Raw) (q : Hist) (v : (B q).Route sym) :=
  (u : Fin (R+1)) → ReportAssignments ((received i q v).cells u)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)

variable {dims digits k w : ℕ} {id : TableEntry cn cb ch cK sym → ℕ}
    (S : X → Fin (R+1) → PositiveTeam id SparseExterior.driver k w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
    (team : (q : Hist) → (B q).Route sym → Fin (B q).cells → Fin (R+1))
    (owned : ∀ i q v u (j : Fin ((received i q v).cells u).length), team q v ((received i q v).order ⟨u,j⟩)=u)

local_atom "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)

variable (base : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received) → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received)) u,
      let p := prep.symm f
      OwnerTable (S p.1 u).pub ((S p.1 u).postMemory (p.2 u))
        ⟨u.val,base f u,(B f.2.1).cells⟩ (PositiveTeam.ownerWord (team f.2.1 f.2.2.1)))

/-- All the private generators reached on a given public/report proposal have
issued the true typed data of the source. They can be checked at the single
all-zero private vector because the private guesses occur after issuance. -/
abbrev Issued (f : Fields) :=
  let p := prep.symm f
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  ReceivedRows.NativeCallInputs (received i q v) (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID
    (B q).programs (B q).owners (B q).slot (pin i) (reported q) (bundles q) v.val (fun _ _ => false)
    (order(i,q,v,(fun _ _ => false)) f.2.2.2.2) (S p.1) p.2

variable (issued : ∀ f, Issued B pin reported bundles shape received S prep f)

local_atom "sizes" => fun q c => externalBase (N q) (B q).cell c (placedSize (N q) (B q).programs)
local_atom "count" => fun q => (B q).cells

include issued owned table in
/-- The physical calls determine the q-dependent widths before the source
private choices. This also identifies the width of every empty owned row. -/
theorem issuedWidths (f : Fields) (c : Fin (B f.2.1).cells) :
    let p := prep.symm f
    let u := team f.2.1 f.2.2.1 c
    (((S p.1 u).generated (p.2 u)).cell c.val).privateWires=sizes f.2.1 c := by
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  let p := prep.symm f
  exact (received i q v).joined_width (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) v.val (fun _ _ => false) (order(i,q,v,(fun _ _ => false)) f.2.2.2.2)
    (S p.1) p.2 (team q v) (base f) (table f) (owned i q v) (issued f) c

local_atom "widths" => issuedWidths B pin reported bundles shape received S prep team owned base table issued
local_atom "joined" => PreparedOwned.join S prep count team base table
local_atom "banks" => PreparedOwned.bank S prep count team base table sizes widths

/-- These are the original site directories, raw core choices and boundary
bits read by every cell of a positive preparation. The report order and bank
map are fixed by the native public prefix itself, uniformly over both reports
and claims, before the source guards are evaluated. -/
noncomputable def preparedRoutedRows (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank) :
    PreparedCellRows (Bank := fun h => (B h).Bank) S joined prep banks i q v := by
  let rr := received i q v.1
  let map := order(i,q,v.1,v.2)
  refine PreparedOwned.cellRows S prep count team base table sizes widths i q v (shape i q v.1)
    (src(i,q,v.1,v.2)) map ?_
  intro r claim f
  let p := prep.symm f
  let proposal := map.symm r
  have image := rr.physicalReportImage (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) v.1.val v.2 (S p.1) p.2 (team q v.1) (base f) (table f) (owned i q v.1)
    rr.cells (fun _ => rfl) proposal (widths f) (issued f)
  change (PreparedOwned.observed S prep count team base table f).ReportImage
    (((PreparedOwned.observed S prep count team base table f).bankEquiv (Equiv.refl _) (sizes q) (widths f)).symm v.2)
    (src(i,q,v.1,v.2)) (map proposal) at image
  simpa only [proposal,Equiv.apply_symm_apply] using image

/-- The actual candidate retains the source layout and all ordered issued
cells of this routed assignment, with the same dependent report types. -/
theorem preparedRoutedRows_source (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank) :
    let a := (preparedRoutedRows B pin reported bundles shape received S prep team owned base table issued i q v).candidate
    a.layout=shape i q v.1 ∧ HEq a.assigned (src(i,q,v.1,v.2)) := ⟨rfl,HEq.rfl⟩

/-- A surviving physical product forces the fixed source guard on the exact
routed assignment and original private bank recovered by the prefix decoder. -/
theorem preparedRoutedSound (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank)
    (ownerAt : ∀ x, reported q ((B q).siteID x)=((B q).cell x).val)
    (legal : ∀ x, ((B q).programs x).birth.Local ∧ ((B q).programs x).program.Schema ∧
      ((B q).programs x).program.RelativeBoxes ∧ ((B q).programs x).program.SignFree) :
    let A := (preparedRoutedRows B pin reported bundles shape received S prep team owned base table issued i q v).candidate
    ∀ rr claim, (A.joined rr claim (A.candidate rr claim).1).privateWeight (A.candidate rr claim).2 ≠ 0 →
      (B q).Guard (pin i) v := by
  intro A rr claim positive
  exact (B q).receivedSound (pin i) (reported q) (bundles q) ownerAt legal v A (received i q v.1)
    rfl rr claim positive

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedPinExecution.lean
section

/-! # The signed column from the booted machine, issued cells and protected finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ChosenReader

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots JointHeader
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.CellDispatch CellMacro.Generator
open VPVNP.BurstRAM BorderVNP.Cube Physical NativeAssignments Packing.BottomReports Packing.CellAddresses DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
    {t link inner : ℕ} {Edge : Type} {cn cd cb ch cK cs width reserve cap : ℕ}
    (id : TableEntry cn cb ch cK cs → ℕ)
    (wire : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (privateSize : TeamScales.width (k+1) (1/2) ≤ burst)

local_atom "I" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "dim" => pairedTableParameters (k+1) s + Fintype.card (G.Entry ⊕ ι)

variable {P Hist : Type} [Fintype P] [Fintype Hist] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ}
    (B : ∀ h,CoreDirectory (N h) cn cd (blocks h) cb ch cK R)
    (port : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Ports bits)
    (observed : ∀ h, Fin (B h).siteRows → ℕ) (original : ∀ h, Fin (B h).cells → List Bundle)
    (shape : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (h : Hist) → (B h).Route cs → Fin (R+1) → ReportLayout)
    (rows : ∀ i h v, ReceivedRows (shape i h v) (B h).cells)
    (owner : ∀ h, (B h).Route cs → Fin (B h).cells → Fin (R+1))
    (owned : ∀ i h v u (a : Fin ((rows i h v).cells u).length), owner h v ((rows i h v).order ⟨u,a⟩)=u)
    (siteOwner : ∀ h x, observed h ((B h).siteID x)=((B h).cell x).val)
    (legal : ∀ h x, ((B h).programs x).birth.Local ∧ ((B h).programs x).program.Schema ∧
      ((B h).programs x).program.RelativeBoxes ∧ ((B h).programs x).program.SignFree)
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type} [∀ i h, Fintype (Term i h)]
    (decode : ∀ i h, {v : (B h).Route cs × (B h).Bank // (B h).Guard (port i) v} ≃ Term i h)
    (assigned : ∀ i, (Σ h,Term i h) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)
    (fields : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (h : Hist) → (B h).Route cs × (B h).Bank →
      PositiveFields reserve cn cd cap (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) width)
    (j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))

local_atom "live" => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local_atom "reported" => CoreDirectory.Proposals B shape rows
local_atom "fType" => PreparedFields I Hist (Fin ((R+1)*dim*width) → Bool) (fun h => (B h).Route cs) reported
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock (k+1))

/-- Every value on the left is an execution of the original fixed program on
this live pin and exterior wiring. The inputs on the right of the construction
are the actual reached pre-call directories and protected canonical finishes.
The packet decoder need only invert the guarded source at a single public
history. Complete exterior bijectivity, all private signs and the live reader
image are supplied by the physical execution in this construction. -/
noncomputable def executionOfIssuedCells
    (boot : (x : {z // PositiveExterior wire args live w z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub reg args live x.val u)
    (used : ∀ x u,(boot x u).used≤limit) :
    let active := PinStart.preCallSupport (fun z u => (boot z u).start) id
    ∀ next : (x : {ext // PositiveExterior wire args live w ext ∧ active ext}) → (u : Fin (R+1)) →
      let a := boot ⟨x.val,x.property.1⟩ u
      PositiveContinuation id SparseExterior.driver (k+1) (pub u) mac a.start.bank a.memory a.pins a.used limit,
    let S := BootedPinStart.supportedTeam id boot limit burst privateSize next
    ∀ (prep : JointBeforeCells S ≃ fType) (base : fType → Fin (R+1) → ℕ)
      (table : ∀ (f : fType) u, let p := prep.symm f
        OwnerTable (S p.1 u).pub ((S p.1 u).postMemory (p.2 u)) ⟨u.val,base f u,(B f.2.1).cells⟩
          (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))
      (issued : ∀ f, CoreDirectory.Issued B port observed original shape rows S prep f),
    let actual := CoreDirectory.preparedRoutedRows B port observed original shape rows S prep owner owned base table issued
    (∀ i h v (ok : (B h).Guard (port i) v), let A := (actual i h v).candidate
      ∃ H : A.Completion (fields i h v), Nonempty (reader.CompletedPacket wire A H i live) ∧
        ∀ c, ∑ u,H.rows u c=∑ u,DiagonalTallyRAM.tallyRow ((assigned i ⟨h,decode i h ⟨v,ok⟩⟩).numberScalars
          (Fintype.equivFin (G.Entry ⊕ ι))) u c) →
    reader.WiredPinExecution id SparseExterior.driver wire args mac pub reg limit burst (fun i => Σ h,Term i h) assigned j := by
  intro active next S prep base table issued actual returned
  let sizes := fun h c => externalBase (N h) (B h).cell c (placedSize (N h) (B h).programs)
  let count := fun h => (B h).cells
  let room := CoreDirectory.issuedWidths B port observed original shape rows S prep owner owned base table issued
  let joined := PreparedOwned.join S prep count owner base table
  let banks := PreparedOwned.bank S prep count owner base table sizes room
  let guarded := fun i h => (B h).Guard (symbols:=cs) (port i)
  have sound := fun i h v => CoreDirectory.preparedRoutedSound B port observed original shape rows S prep
    owner owned base table issued i h v (siteOwner h) (legal h)
  choose H evidence using returned
  apply reader.executionOfBoots id SparseExterior.driver wire pub reg args limit burst privateSize _ assigned j boot next used joined
  exact NativeColumnFiber.ofCompletedPackets reader S joined prep banks actual fields guarded sound H decode assigned wire j
    (fun i h v ok => (evidence i h v ok).1.some) (fun i h v ok => (evidence i h v ok).2)

end Diagonal.ChosenReader

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedIssuedExecution.lean
section

/-! # The issued read of one selected signed residue column

The public profile, greedy selector declaration, original report bundles,
actual private guards, and (11.2) tally are fixed on the selected frozen
machine. The remaining inputs describe its reached startup, issued calls
and chronological finishing memories on the chosen live pin. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a rw ec s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (fit : 2*((UniversalMachine.programPrefix (cube.signedSiteProgram e)).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r 64 rw ec (rw+1) ≤ k+1)
local_atom "pins" => (pairedTableParameters (k+1) s+2)*pin
local_atom "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "G₀" => tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "M" => plan.compiled.machine
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) (cube.signedSiteProgram e) fit free pins
local_atom "Y" => chart.gadgets ∘ Sum.inl
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) (cube.signedSiteProgram e) fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix (cube.signedSiteProgram e)).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)


open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch TeamContraction.ProcessorSlots
open TeamContraction.JointHeader DiagonalTallyCellReports CellMacro.Generator VPVNP.BurstRAM VPVNP.VerifierNetwork

local_atom "physical" => cube.signedSiteProgram e
local_atom "Raw" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "tallyDim" => pairedTableParameters (k+1) s+Fintype.card (scalarIDs)
variable (parameters : SignedTaskArena.Parameters) (arenaBase profileBits : ℕ)
    (frame origin : Fin (R+1) → ℕ)
    {σ : Type} [Fintype σ] (input : σ → Bool)
    (initial : ((plan.execute (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) order position σ).choose).eval input = words)
    (widths : ℕ → ℕ) (slots : ∀ i, EnrichedOuter.Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) i ≃ Fin (widths i))
    (fits : broadcastWidth (fan S) widths T ≤ profileBits)
local_atom "gap" => parameters.privateGap
local_atom "geom" => (plan.execute G₀ order position σ).choose
local_atom "profile" => (M).nativeCode leaf geom input initial widths slots fits
local_atom "banks" => canonicalBank (G:=G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "compileDir" => plan.signedCoreDirectory physical fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp
local_atom "B" => fun h : Hist => compileDir h cube α ξ calibrated lit hd number gap
local_atom "networks" => EnrichedTape.network («pins» := pins) physical fit position free count M leaf rfl
local_atom "blockCount" => BorderVNP.Cube.Physical.blocksFor ((R+1)*exterior ξ r (k+1) : ℕ)
  (cube.h*cube.b) ((BorderVNP.Cube.alphabet α (k+1))^(cube.pred+1))
local_atom "receipt" => plan.signedReceivedRows physical fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp
local_atom "rows" => fun (_ : Raw) (h : Hist) (v : ((B) h).Route cube.width) => receipt h cube α ξ calibrated lit hd number
  parameters arenaBase profileBits frame origin (Subtype.val v)
local_atom "teamOf" => fun (h : Hist) (v : ((B) h).Route cube.width) (c : Fin (((B) h).cells)) =>
  ((B) h).owners v.val.1 ((packets h).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.val.1))
local_atom "original" => fun h : Hist => plan.signedCellBundles physical fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number parameters arenaBase profileBits
/-- The report layout at a physically selected collection of received rows. -/
private abbrev receivedLayout {t c : ℕ} {L : Fin t → ReportLayout} (_ : ReceivedRows L c) := L

local_atom "Terms" => plan.selectedSignedTerms cube φ ord chart physical fit W position sites edges ports table words good
  free count hp α ξ calibrated lit hd number gap
local_atom "assigned" => plan.selectedSignedAssigned cube φ ord chart physical fit W position sites edges ports table words good
  free count hp α ξ calibrated lit hd number gap
local_atom "decode" => plan.selectedSignedDecode cube φ ord chart physical fit W position sites edges ports table words good
  seeds free count hp α ξ calibrated lit hd number gap

variable {mult : ℕ} (reader : ChosenReader chart (R+1) r mult rw rw pin)
    (pub : Fin (R+1) → Arg → Word rw) (reg : Fin (R+1) → Bank rw) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (privateSize : TeamScales.width (k+1) (1/2) ≤ burst)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))

/-- Execution of the single installed private-sparse program on a chosen
live reader pin, from its real positive-start and private-call receipts.
All path and tally types are those of the selected numbered expansion. -/
noncomputable def selectedIssuedExecution :=
  letI (i : Raw) (h : Hist) : Fintype (Terms i h) :=
    plan.selectedSignedTermFinite cube φ ord chart physical fit W position sites edges ports table words good
      free count hp α ξ calibrated lit hd number gap i h
  reader.executionOfIssuedCells
    (P := FreeBlock R tiles) («Hist» := Hist) (N := networks)
    (bits := fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d)
    (blocks := fun _ => blockCount) (Term := Terms) (exp := Nat.clog 2 (r*(2*k+1)+1))
    (width := rw) (reserve := profileBits)
    (cap := BorderVNP.Cube.Physical.declarationCap cube.pred (BorderVNP.Cube.alphabet α (k+1)) blockCount cube.b cube.h cube.width)
    (cube.cubeID e) G₁ pub reg args limit burst privateSize
    (B) banks (fun h => ((B) h).owner) original (fun i h v => receivedLayout (rows i h v)) rows teamOf
    (fun _ h v u a => plan.signedReceivedRows_owner physical fit W position code sites edges ports table words good seeds
      free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number parameters arenaBase profileBits
      frame origin v.val u a) (fun h => ((B) h).owner_site)
    (fun h => plan.signedCore_wellFormed physical fit W position code sites edges ports table words good seeds free count
      (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number gap)
    decode assigned (fun _ h v => ((B) h).issuedHeader (dim:=tallyDim) (digits:=rw) (profile h).val v) j

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedIssuedRequest.lean
section

/-! # The type of an issued execution at the selected residue index -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000
variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a rw ec s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (fit : 2*((UniversalMachine.programPrefix (cube.signedSiteProgram e)).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r 64 rw ec (rw+1) ≤ k+1)
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
variable (hp : (fieldSewParams (SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) (cube.signedSiteProgram e) fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix (cube.signedSiteProgram e)).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch TeamContraction.ProcessorSlots
open TeamContraction.JointHeader DiagonalTallyCellReports CellMacro.Generator VPVNP.BurstRAM VPVNP.VerifierNetwork
variable (parameters : SignedTaskArena.Parameters) (arenaBase profileBits : ℕ)
    (frame origin : Fin (R+1) → ℕ)
    {σ : Type} [Fintype σ] (input : σ → Bool)
    (initial : ((plan.execute (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) order position σ).choose).eval input = words)
    (widths : ℕ → ℕ) (slots : ∀ i, EnrichedOuter.Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) i ≃ Fin (widths i))
    (fits : broadcastWidth (fan S) widths T ≤ profileBits)
variable {mult : ℕ} (reader : ChosenReader chart (R+1) r mult rw rw pin)
    (pub : Fin (R+1) → Arg → Word rw) (reg : Fin (R+1) → Bank rw) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (privateSize : TeamScales.width (k+1) (1/2) ≤ burst)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix

include plan cube φ ord chart fit W position sites edges ports table words good seeds free count hp α ξ
  calibrated lit hd number parameters arenaBase profileBits frame origin input initial widths slots fits
  reader pub reg args limit burst privateSize j

local_atom "requestAt" => @selectedIssuedExecution D m _ K F _ _ e S
  R r pin link k d a rw ec s copies T header work plan cube φ ord qchar common chart _ _ fit
  order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated lit hd
  cells number parameters arenaBase profileBits frame origin σ _ input initial widths slots fits mult reader
  pub reg args limit burst privateSize j

/-- The six receipts and boot data left by the issued evaluator at one chosen reader pin. -/
noncomputable def SelectedIssuedRequest : Type _ := type_of% (requestAt)

/-- Apply the original selected execution at this pin using its named type. -/
noncomputable def selectedIssuedRequest :
    @SelectedIssuedRequest D m _ K F _ _ e S R r pin link k d a rw ec s copies T header work plan cube φ ord
      qchar common chart _ _ fit order W position ns ne np sites edges ports table words good seeds free count
      hp α ξ calibrated lit hd cells number parameters arenaBase profileBits frame origin σ _ input initial
      widths slots fits mult reader pub reg args limit burst privateSize j :=
  requestAt

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedPreCallSources.lean
section

/-! # The bare and supported prefix decoder on the selected routed report cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep.SourceReports

open BorderVNP.Cube Physical Physical.NativeAssignments

/-- A shared routed source, its successful endpoint tests, and all the
independently chosen report paths before any team enters its cell bank. -/
abbrev Issued {R : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)} (src : SourceReports ar owners) :=
  src.Proposals

end RoutingISA.Evaluator.SignedPrep.SourceReports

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

/-- The replayed route and the proposed reports in the stable geometric
directory are literally the issued route and per-team private claims of
this original history. Neither the raw pin nor any extra guesses are needed
to renumber the report slots. -/
noncomputable def signedIssuedPrefixCut (i : Fin pins → Bool) (q : Hist) (A : Type)
    (replay : A ≃ (rsrc(q)).Issued) :
    A ≃ Σ v : (core(q)).Route cube.width, proposals i q v := replay

variable {clockWidth headerCap tallyWidth columns : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
    (layout : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0<clockWidth)
    (agreeWidth : ∀ u, (args u).header = layout.header) (base : Fin (R+1) → ℕ)
local_atom "headers" => JointHeader.PositiveFields.width profileBits cube.pred
  (BorderVNP.Cube.alphabet α (k+1)) headerCap (R+1) columns tallyWidth
local_atom "claims" => Fin ((R+1)*columns*tallyWidth) → Bool
local_atom "domains" => PreparedFields (Fin pins → Bool) Hist claims routes proposals

/-- Select the concrete decoded fields from the frozen reader. The bare
certificate is available before any site continuation or joint clock.
The later supported decoder receives exactly that bare wire and RAM tuple. -/
noncomputable def signedBareIssuedPrefixes (hdr : layout.header=headers)
    (room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u))
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (decoder : BootedPinStart.PreparedHistoryDecoder SparseExterior.driver (cube.cubeID e) G₁ pub reg
      readerPin layout hdr enc args fixed hw agreeWidth base room B₀) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    ∀ (routed : ∀ i (q : Hist) (claim : claims),
      (Σ c : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) headerCap,
        ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩) ≃ Σ v : routes q, proposals i q v),
    {path : ((z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) × ((u : Fin (R+1)) →
      (U z u).Prefix (cube.cubeID e))) ≃ domains //
      ∀ (i : Fin pins → Bool) (q : Hist) (v : routes q) (c : claims) (r₀ : proposals i q v),
        let z := path.symm ⟨i,q,v,c,r₀⟩
        let received := (routed i q c).symm ⟨v,r₀⟩
        z.1.val=received.2.1.val ∧ ∀ u, (z.2 u).2.val=(received.2.2 u).val ∧
          List.ofFn (z.2 u).1=List.ofFn (((G₁).jointGuess ib hb sb).symm i u)} := by
  intro U ib hb sb routed
  exact decoder.bare routes proposals routed

/-- Certifying the post-call cells and joint clock now gives the same
selected row directory on the actual positive team bodies. -/
noncomputable def signedSupportedIssuedPrefixes (hdr : layout.header=headers)
    (room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u))
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (decoder : BootedPinStart.PreparedHistoryDecoder SparseExterior.driver (cube.cubeID e) G₁ pub reg
      readerPin layout hdr enc args fixed hw agreeWidth base room B₀) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    let mac := TeamSiteEvents.macros (w := clockWidth) (siteLibrary SparseExterior.driver) (nativeClock (k+1))
    ∀ (limit burst : ℕ) (privateRoom : TeamScales.width (k+1) (1/2) ≤ burst)
      (next : ∀ (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext ∧ PinStart.preCallSupport U (cube.cubeID e) ext})
        (u : Fin (R+1)), let team := B₀ ⟨z.val,z.property.1⟩ u
        PositiveContinuation (cube.cubeID e) SparseExterior.driver (k+1) (pub u) mac team.start.bank team.memory team.pins team.used limit)
      (routed : ∀ i (q : Hist) (claim : claims),
      (Σ c : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) headerCap,
        ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩) ≃ Σ v : routes q, proposals i q v),
    {path : JointBeforeCells (BootedPinStart.supportedTeam (cube.cubeID e) B₀ limit burst privateRoom next) ≃ domains //
      ∀ (i : Fin pins → Bool) (q : Hist) (v : routes q) (c : claims) (r₀ : proposals i q v),
        let z := path.symm ⟨i,q,v,c,r₀⟩
        let received := (routed i q c).symm ⟨v,r₀⟩
        z.1.val=received.2.1.val ∧ ∀ u, (z.2 u).2.val=(received.2.2 u).val ∧
          List.ofFn (z.2 u).1=List.ofFn (((G₁).jointGuess ib hb sb).symm i u)} := by
  intro U ib hb sb mac limit burst privateRoom next routed
  exact decoder.supported limit burst privateRoom next routes proposals routed

local_atom "nativeCap" =>
  declarationCap (arena).n (arena).header.d (arena).header.blocks (arena).b (arena).h (arena).s

local notation3 (prettyPrint := false) "eligible(" q ")" =>
  plan.signedBroadcastAllowed p fit W position code sites edges ports table words good free count hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits

set_option maxHeartbeats 2600000 in
/-- At the selected frozen history the complete physical pin, raw cube and
owned report exteriors give exactly the route and proposals of its actual
signed core directory. The candidate retains its own observed scanner inverse. -/
noncomputable def signedAdmittedRouting
    {room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u)}
    (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      nativeCap (R+1) columns tallyWidth)
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (i : Fin pins → Bool) (q : Hist) (claim : claims) (admitted : plan.AdmitsSignedPackets cube α ξ count calibrated)
    (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    AdmittedPinnedFrames G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
          (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries →
      (∀ c, ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩ → LocalRow.declarationInRange c ∧ (eligible(q)) c) →
      (Σ c : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) nativeCap,
        ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩) ≃ Σ v : routes q, proposals i q v := by
  intro U ib hb sb candidates checked
  have honest := plan.signedBroadcastAllowed_honest p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits admitted
  exact (candidates.preparations G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
    (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries checked honest).trans
    (plan.signedPinnedReportProposals p fit W position code sites edges ports table words good seeds free count pos
      num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin)

/-- At this calibrated history the original decoder is the physical routed preparation
followed by reading the pinned selection and the received reports on all its teams. -/
theorem signedAdmittedRouting_eq_reindexed
    {room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u)}
    (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      nativeCap (R+1) columns tallyWidth)
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (i : Fin pins → Bool) (q : Hist) (claim : claims) (admitted : plan.AdmitsSignedPackets cube α ξ count calibrated)
    (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    ∀ (candidates : AdmittedPinnedFrames G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
          (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries)
      (checked : ∀ c, ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb
        (fun _ _ => rfl) (cube.cubeID e) i ⟨enc q,c,claim⟩ → LocalRow.declarationInRange c ∧ (eligible(q)) c),
      let honest := plan.signedBroadcastAllowed_honest p fit W position code sites edges ports table words good seeds free
        count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits admitted
      plan.signedAdmittedRouting (R:=R) (r:=r) (pins:=pins) (k:=k) (tallyWidth:=tallyWidth) (columns:=columns)
        p fit W position code sites edges ports table words good seeds free count pos num hp cube α ξ calibrated lit hd
        number parameters arenaBase profileBits frame origin pub reg args readerPin layout fixed hw agreeWidth base
        (room:=room) hdr enc B₀ i q claim admitted template entries candidates checked =
      (candidates.preparations G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
        (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries
        checked honest).trans
        (plan.signedPinnedReportProposals p fit W position code sites edges ports table words good seeds free count
          pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin) := by
  intro U ib hb sb candidates checked honest
  dsimp only [signedAdmittedRouting,U,ib,hb,sb,honest]

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSupportedValues.lean
section

/-! # The issued route of the original frozen preparation -/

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
local_atom "domains" => PreparedFields (Fin pins → Bool) Hist claims routes proposals

/-- The selected preparation uses the same equivalence as the physical decoder
on these routed pins and the per-team report cells of the original seed. -/
theorem signedSupportedIssuedPrefixes_val (hdr : layout.header=headers)
    (room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u))
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (decoder : BootedPinStart.PreparedHistoryDecoder SparseExterior.driver (cube.cubeID e) G₁ pub reg
      readerPin layout hdr enc args fixed hw agreeWidth base room B₀) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    let mac := TeamSiteEvents.macros (w := clockWidth) (siteLibrary SparseExterior.driver) (nativeClock (k+1))
    ∀ (limit burst : ℕ) (privateRoom : TeamScales.width (k+1) (1/2) ≤ burst)
      (next : ∀ (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext ∧ PinStart.preCallSupport U (cube.cubeID e) ext})
        (u : Fin (R+1)), let team := B₀ ⟨z.val,z.property.1⟩ u
        PositiveContinuation (cube.cubeID e) SparseExterior.driver (k+1) (pub u) mac team.start.bank team.memory team.pins team.used limit)
      (routed : ∀ i (q : Hist) (claim : claims),
      (Σ c : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) headerCap,
        ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩) ≃ Σ v : routes q, proposals i q v),
    (plan.signedSupportedIssuedPrefixes p fit W position code sites edges ports table words good seeds
      free count pos num hp cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
      pub reg args readerPin layout fixed hw agreeWidth base hdr room enc B₀ decoder limit burst privateRoom next routed).val =
      (decoder.supported limit burst privateRoom next routes proposals routed).val := by
  intro U ib hb sb mac limit burst privateRoom next routed
  rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarRoutedAt.lean
section

/-! # Routing a parsed pre-call on the installed calendar -/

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
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local_atom "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

/-- The surviving-row and comparison inputs of one recovered public declaration.
Their types are taken from the exact selected frame and checker. -/
structure CheckedRouteInputs {A : Type} {P : Prop} {Q : Sort*} (_route : A → P → Q) where
  /-- Frames for every permissible broadcast, before the later cell window. -/
  sites : A
  /-- The public checks on each genuinely returning parsed prefix. -/
  survives : P

/-- The common row tests accept every honestly produced declaration at the
calendar's selected finite-field parameters and routed link width. -/
theorem SignedCalendarAt.frozenRouteAdmission : (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count (bounds₁).1 := by
    have carry {first last : ℕ} (same : first=last)
        (found : ∃ h₀ : (plan₁).SignedLabelRows grid.count first (cube.pred+1) scales.α ξ₁,
          (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count h₀)
        (g : (plan₁).SignedLabelRows grid.count last (cube.pred+1) scales.α ξ₁) :
        (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count g := by
      subst last
      obtain ⟨_,accepted⟩ := found
      exact @accepted
    intro dim pins inner Edge finite G
    exact @carry _ _ grid.link_eq (grid.packets Q (plan₁)) (bounds₁).1 dim pins inner Edge finite G

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
/-- At the calendar's own original table, selected cube and chosen pin, undo
the directed route using its checked physical candidate sites. Its domain is
the original positive exterior at one raw pin, history and subtotal claim. -/
noncomputable def SignedCalendarAt.frozenRoutedAt
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ) :=
  let valid : (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count (bounds₁).1 := by
    intro dim pinCount inner Edge finite G
    exact cal.frozenRouteAdmission grid G
  (plan₁).signedAdmittedRouting (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁) (r:=r₁) (pins:=pins₁)
    (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
    (s:=size₁) (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
    prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 cube scales.α ξ₁ (bounds₁).1 (geo₁).literalSize
    (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁ (fun u => ((selectedSites).publicWords u 0).val)
    (fun _ => origin₁) (selectedSites).publicWords (selectedSites).registers addresses (fullPin h)
    layout₁ hold₁ (grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos) (fun _ => rfl)
    (fun u => ((selectedSites).publicWords u 0).val) (room:=fun u => ((boots₁).1 u).1.physical)
    (cal.frozenLayout_fields chart reader chargeFit).1 (codec(values)) ((boots₁).2.choose (fullPin h)) i hist claim
    valid template entries

/-- The owner scanner installs the selected history's real native demands
and one record for every unordered pair of distinct cube labels. -/
noncomputable def SignedCalendarAt.frozenFrameEntries
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) : ℕ :=
  (plan₁).signedNativeReportEntries (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁) (r:=r₁) (pins:=pins₁)
    (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
    (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
    prog₁ (geo₁).fits position values ((geoSeed).eval x₁) (leaf(values)).property free₁ grid.count
    (bounds₁).2.1 hist scales.α number₁ (selectedTask).p

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarRoutedInputs.lean
section

/-! # The inverse of the actual calendar's admitted candidate routing -/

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
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers

set_option cleanup.letToHave false in
/-- The admitted physical frames and successful public row checks at one issued header. -/
noncomputable def SignedCalendarAt.FrozenRouteChecks
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)

    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool) : Type :=
  CheckedRouteInputs (cal.frozenRoutedAt grid qpos position chart reader chargeFit values h i hist claim
    ((selectedTask).lookupFrame 0) (entries hist))


set_option cleanup.letToHave false in
/-- Undo any candidate at this residue pin with precisely the admitted rows
and range guards furnished by the installed reader. -/
noncomputable def SignedCalendarAt.frozenRoutedInputs
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      CheckedRouteInputs (cal.frozenRoutedAt grid qpos position chart reader chargeFit values h i hist claim
        ((selectedTask).lookupFrame 0) (entries hist)))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool) :=
  cal.frozenRoutedAt grid qpos position chart reader chargeFit values h i hist claim ((selectedTask).lookupFrame 0)
    (entries hist) (valid i hist claim).sites (valid i hist claim).survives

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarIssuedSource.lean
section

/-! # Issued column of the signed calendar

For every residue index the positive team starts at the actual boot of the
installed calendar's original verifier and located gate table. Its guarded
source assignments are the numbered summands of the same frozen seed. -/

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
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
/-- Physical packet addresses of the frozen calendar, including the concrete
geometry stripe and both signed transfer tables. -/
noncomputable def SignedCalendarAt.frozenIssuedAddresses : Fin (R₁+1) → UnitAddresses :=
  reader.deployedReferenceAddresses initial₁ selectedTask directory₁
    (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁

-- The native continuation reuses its supported team and received rows through dependent lets.
set_option cleanup.letToHave false in
/-- The original seed fixes the native report rows, packet terms, true
startup literal, public operands and time bounds at this residue index. -/
noncomputable def SignedCalendarAt.issuedFrozenSource
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :=
  let bounds := cal.frozenSpliceBounds grid
  let leaf := (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values x₁
  @SeedPlan.selectedIssuedRequest D «m» _ F K _ _ paid S
    R₁ r₁ (budget₁+6) ℓ₁ l d₁ extra₁ w₁ ec₁ size₁ copies₁ T₁ header Q
    plan₁ cube φ ord q common chart _ _ (geo₁).fits order₁ W₁ position
    (Fintype.card (((W₁).routedFine position).Site)) (Fintype.card (((W₁).routedFine position).Edge))
    (Fintype.card (Fin r₁ × Fin (publicWidth tape₁))) sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) leaf.property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    bounds.2.1 scales.α ξ₁ bounds.1 (geo₁).literalSize bounds.2.2
    (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) number₁
    (selectedTask).p arenaBase cap₁ (fun u => ((selectedSites).publicWords u 0).val) (fun _ => origin₁)
    Unit _ x₁ rfl widths₁ slots₁ fit₁ (b.physical.multBits (l+1)) reader
    (selectedSites).publicWords (selectedSites).registers
    (cal.frozenIssuedAddresses grid qpos position chart reader chargeFit) (selectedSites).limit.val
    (selectedSites).burst.val le_rfl h

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCheckedRouteReadback.lean
section

/-! # Retaining the returned sites of a selected routing frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

/-- The physical sites witnessing the same checked inputs used by the route
decoder, together with their original reached report states. -/
structure CheckedRouteReadback {A : Type} {P : Prop} {Q : Sort*} (route : A → P → Q)
    (W : A → Sort*) (reached : (a : A) → W a → Prop) where
  /-- The actual frame family and validated public declarations. -/
  inputs : CheckedRouteInputs route
  /-- The concrete publication sites on those exact frames. -/
  sites : W inputs.sites
  /-- The readback property proved for those exact sites. -/
  returned : reached inputs.sites sites

/-- Choose the installed frames and their authentic sites simultaneously. -/
noncomputable def CheckedRouteReadback.ofReturns {A : Type} {P : Prop} {Q : Sort*}
    (route : A → P → Q) {W : A → Sort*} {reached : (a : A) → W a → Prop}
    (frames : ∃ a, ∃ sites : W a, reached a sites) (checks : P) : CheckedRouteReadback route W reached :=
  ⟨⟨frames.choose,checks⟩,frames.choose_spec.choose,frames.choose_spec.choose_spec⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarCheckedOperation.lean
section

/-! # Specializing the frozen calendar on a returned route check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta

/-- Specialize a calendar operation to the measurements in the given physical
route checker. The first tuple passed to `build` holds the operative inputs
through the selected pin. The second holds the source operands from its
`FrozenRouteChecks` result, followed by the checker for every pin, history and
subtotal. All components are taken from this one checked declaration. -/
def withCheckedRouteOperands (checker : Name)
    (build : Array Expr → Array Expr → MetaM Expr) : MetaM Expr := do
  let check ← getConstInfo checker
  forallTelescope check.type fun inputs result => do
    let some route ← whnfUntil result ``FrozenRouteChecks
      | throwError "expected the physical calendar route check"
    let actual := route.getAppArgs
    unless inputs.size ≥ 3 && actual.size ≥ 3 do
      throwError "expected the checked pin, history, and subtotal"
    let operative := inputs.extract 0 (inputs.size - 3)
    let checks := mkAppN (← mkConstWithLevelParams checker) operative
    let calibrated := (actual.extract 0 (actual.size - 3)).push checks
    mkLambdaFVars operative (← build operative calibrated)

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI

end

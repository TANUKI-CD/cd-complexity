-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCalendarStoredOriginalReportFamily
import OAI.Computability.BorderVNP.DiagonalReplayOpeningReadback
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport
import OAI.Computability.BorderVNP.DiagonalExternalFragmentPlacedOrder
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
import OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.CubeScatterReturnedPaddingFamily
import OAI.Computability.BorderVNP.DiagonalSignedEmittedPrivateBudget
import OAI.Computability.BorderVNP.DiagonalSignedIssuedReportBodies
import OAI.Computability.BorderVNP.DiagonalSelectedReachedPacket
import OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport
import OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords
import OAI.Computability.BorderVNP.DiagonalFundedReportWordPlacement
import OAI.Computability.BorderVNP.DiagonalObservedDispatchReportRows
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalCalendarStoredReportPoint.lean
section

/-! # Stored reports at individual original fields and teams

The site type below is the dependent codomain of `StoredReportsAtOriginalInputs`.
A pointwise existence proof supplies one stored family for all later uses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Command Term

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

private def defineStoredOperation (name : Name) (levelParams : List Name)
    (ty body : Expr) (doc : String) : TermElabM Unit := do
  let shared := ShareCommon.shareCommon' #[ty,body]
  addDecl <| .defnDecl {
    name := name
    levelParams := levelParams
    type := shared[0]!
    value := shared[1]!
    hints := .regular 0
    safety := .safe }
  addDocStringCore name doc

run_cmd liftTermElabM do
  let familyName := ``SignedCalendarAt.StoredReportsAtOriginalInputs
  let info ← getConstInfo familyName
  let levels := info.levelParams.map Level.param
  let family := Lean.mkConst familyName levels
  let pointName := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.StoredReportPointOnOriginalInputs
  let familyType ← whnf info.type
  let pointBody ← forallTelescope familyType fun inputs _ => do
    let full := mkAppN family inputs
    forallBoundedTelescope full (some 2) (whnfType := true) fun whereAt result => do
      unless whereAt.size == 2 do throwError "the original stored family must take a field and a team"
      let some _ ← whnfUntil result ``PSigma | throwError "expected the reported source parameters"
      mkLambdaFVars (inputs ++ whereAt) result
  defineStoredOperation pointName info.levelParams (← inferType pointBody) pointBody
    "The stored report and its source parameters at this original calendar field and team."
  let site := Lean.mkConst pointName levels
  let (choiceType,choiceValue) ← forallTelescope familyType fun inputs _ => do
    let full := mkAppN family inputs
    let pointwise ← forallBoundedTelescope full (some 2) fun whereAt _ => do
      let point := mkAppN site (inputs ++ whereAt)
      mkForallFVars whereAt (mkApp (Lean.mkConst ``Nonempty [← getLevel point]) point)
    withLocalDeclD `recorded pointwise fun recorded => do
      let selected ← forallBoundedTelescope full (some 2) fun whereAt _ => do
        let point := mkAppN site (inputs ++ whereAt)
        let observed := mkAppN recorded whereAt
        mkLambdaFVars whereAt (mkAppN (Lean.mkConst ``Classical.choice [← getLevel point]) #[point,observed])
      let params := inputs.push recorded
      return (← mkForallFVars params full, ← mkLambdaFVars params selected)
  defineStoredOperation `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.storedReportsFromOriginalPoints
    info.levelParams choiceType choiceValue
    "Choose one stored report per original field and team from the supplied pointwise existence proof."

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateControlCableCast.lean
section

/-! # The signed control test with the original demand and claim indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube Physical Scatter TeamRows DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase Diagonal.ExternalSew
open BottomReports BundleSort Diagonal.ExternalSew.FieldExport

open MeanChoice LabelIndex RoutingOutputs.NativeDemands LocalRow CubeHeaderInstall
open PackedHistoryCircuit Evaluator.SignedPrep Cube.HostScatter
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    (task : SignedTaskArena.Layout)
    {group : Fin task.cube.header.d → Fin (R+1)}
    {F : TeamRows.Returns (Fin (R+1)) task.cube w}
    {owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) →
      Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable {dim sites ne ports cellBits lenBits geometryBits geoOrigin next gap bankBits broadcast frame X : ℕ}
    {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ne) (he : ne = task.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites ne ports task.cube.cells cellBits lenBits geometryBits σ)
    (x : Fin (R+1) → σ → Bool) (original : Fin D.entries ↪ N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (bounds : D.DestinationBounds) (shape : Fin D.entries → BottomReports.BundleSort.Shape)
    (valid : VPVNP.VerifierNetwork.Frame σ Unit) (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (hd : 0<task.cube.header.d)
local_atom "fieldAt" => fields.castRect rfl he
local_atom "edgeAt" => edgeID.trans (finCongr he).toEmbedding
local_atom "ar" => task.cube
local_atom "decl" => Prod.mk (Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) raw.1))
  (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) => readCode ((ar).header.cap+1) (raw.2 p j))
local_atom "ls" => NativeDemands.rows N cell edgeID portID D original live gap
local_atom "receiver" => NativeDemands.receiver N cell edgeID portID D original live gap bounds
local_atom "widths" => fun i : Fin (ls).length => (ls)[i.val].width
local_atom "labels" => meanPackedLabel N cell receiver widths (List.finRange (ar).cells) (ar).n (ar).header.d hd
local_atom "ord" => NativeDemands.cableOrder N cell edgeID
local_atom "tables" => bases geoOrigin (ar).cables (ar).cells D.entries
local_atom "ctrl" => controlsBase geoOrigin (ar).cables (ar).cells D.entries (D.teams*D.sites)
local_atom "pr" => privateLayout frame geoOrigin (ar).cables (ar).cells D.entries D.description gap
local_atom "banks" => (ar).cellWriter frame ctrl (decl).1
local_atom "headers" => geometryHeaders fieldAt (siteID ∘ original) D.description (bankConfig banks gap valid) shape
local_atom "oldPtrs" => siteID ∘ original
local_atom "livePtrs" => portID ∘ live ∘ finProdFinEquiv.symm

variable {I : Type} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {F₀ : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)} (bf : Fin (R+1) → BroadcastFrame)
    {guess : Fin (R+1) → ℕ → Bool} {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    (site : ∀ u, CandidateSite (X:=X) task.cube D pp lp raw owner
       (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
         (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))) group frame next (pins u) (F₀ u) (bf u) (guess u)
      (H u).pub (H u).macros (reg u) (mem u) host key sizes N cell (NativeDemands.receiver N cell edgeID portID D original live gap bounds)
        (fun i : Fin (NativeDemands.rows N cell edgeID portID D original live gap).length =>
            (NativeDemands.rows N cell edgeID portID D original live gap)[i.val].width))
local notation3 (prettyPrint := false) "W(" u ")" => (site u).receipt.history
local notation3 (prettyPrint := false) "before(" u ")" => (site u).geometry
local notation3 (prettyPrint := false) "mid(" u ")" => (site u).middle
local notation3 (prettyPrint := false) "rawP(" u ")" => Directory.ISA.placement (readings (mid(u))) (pr).raw
local notation3 (prettyPrint := false) "liveP(" u ")" => Directory.ISA.placement (readings (mid(u))) (tables).livePairs
local_atom "reported" => fun j : Fin D.entries => (shape j).header
  ((ar).cellBank+(cell (original j)).val*(ar).cellStride+
    (NativeDemands.destination N cell edgeID portID D original live gap (.inl j)).2)
  (siteBase N cell (cell (original j)) siteID aux ⟨original j,rfl⟩)

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

/-- Run the hardware opener on the allocated cable rectangle. The site, matching
claim, received row widths and packed slot are indexed by the original network's
native demand list. Its geometry frame is transported to the hardware rectangle. -/
theorem SharedWriters.candidate_control_tests_castCables (writer : SharedWriters f g src)
    (q : NativeAssignments.Routed (b:=(ar).b) (s:=(ar).s) owners)
    (symbols : SymbolFrame g (src anchor) (ar).header.blocks (ar).K (ar).h decl group)
    (handoff : OwnedHandoff f g src (ar) decl group template id count F)
    (receipt : ObservedOwned (ar) decl group F owners (f.receivedRows g group) q)
    (common : D.directory pp lp=ls) (shared : ∀ u,src u=readings (W(u)).sharedInput)
    (old : Fin (R+1) → Fin 81 → Word w) (pinned subtotal : ℕ)
    (literal : ∀ u,(site u).old = routingExtension (task.extension pinned (bf u).team subtotal (old u))
      D geoOrigin (ar).cables (ar).cells)
    (address : ∀ u,(site u).control=ctrl) (copyAt : ∀ u,(bf u).dst=broadcast)
    (net : ∀ u, Represents N cell aux siteID edgeAt portID fieldAt (x u)) (codes : ∀ c,((fieldAt).cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (hk : lenBits≤geometryBits) (wordFit : geometryBits≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ j, bits (live j)=D.block)
    (img : ∀ u, Image fieldAt oldPtrs livePtrs (x u) geoOrigin (readings (before(u))))
    (placement : ∀ u,(pr).Image (readings (before(u))) D.entries (readings (mid(u))))
    (privateRoom : ∀ u,(pr).Fits w (readings (before(u))))
    (head : ∀ u, Header frame geoOrigin (ar).cables (ar).cells D.entries (readings (before(u))))
    (nativeW : ∀ u, Nonempty (SlottedWriter (ar) D (rawP(u)) (liveP(u)) (pins u) (H u).pub (mid(u)) next host key sizes))
    (scratch : next+7*D.candidates≤geoOrigin) (originFit : geoOrigin<2^w)
    (teams : D.teams≤2^w) (procs : D.processors≤2^w) (fieldFit : D.fields≤2^w) (lit : D.literal<2^w)
    (cells : (ar).cells≤2^w) (strideFit : (ar).cellStride≤2^w)
    (room : task.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ i : Fin 37,task.controls i.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries
      (readings (before(u))))
    (keysFit : (ar).cells < 2^lenBits) (descFit : D.description < 2^geometryBits)
    (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i,(shape i).copies < 2^geometryBits)
    (strides : ∀ i,bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c,suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ (ar).cellStride)
    (controls : ∀ u (i : Fin 37),readings (before(u)) (ctrl+i.val)=task.controls i.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)),readings (before(u)) (task.p.bundlePayload+j.val)=
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source (ar).cells bankBits headers)).eval (x u) (.inl (j,v))))
    (packing : ∀ v,load (cablePair ord (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (ord).symm) v ≤ (ar).header.blocks*((ar).h*(ar).b)) :
    let prog := fun u : Fin (R+1) => task.openInputs u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) reported
    OpenSuffix.ControlFamily prog F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord labels (ar).header.blocks ((ar).h*(ar).b) packing) q) ∧
    ∀ u,FrozenControlReadback task (prog u) u.val frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
      (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
      (readings (W(u)).dataInput) (readings (F.output u)) := by
  subst ne
  exact writer.candidate_control_tests task N cell aux siteID edgeID portID fields x original live bounds shape valid
    raw hd bf site q symbols handoff receipt common shared old pinned subtotal literal address copyAt net codes
    fieldRoom hk wordFit positive liveWidth img placement privateRoom head nativeW scratch originFit teams procs
    fieldFit lit cells strideFit room payload rank ctrlFit boot keysFit descFit scanFit copies strides capacity
    controls sorted packing

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentChronology.lean
section

/-! # The stable live-delivery subsequence in each final supplied slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory
open scoped Classical

variable {D C m R r w link V g entries desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (pp lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (supplied base : ℕ → ℕ) (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
local_atom "dir" => freeDirectory R r w link V g entries desc

private theorem start_transport {a : FreeBlock R V} {c c' : Fin C} (h : c=c')
    (h₁ : cell (N.attach a) = c) (h₂ : cell (N.attach a) = c') :
    portStart N cell edgeID c a h₁ = portStart N cell edgeID c' a h₂ := by subst c'; rfl

private theorem separate_ports {a b : FreeBlock R V} (hc : cell (N.attach a) = cell (N.attach b))
    (ho : (finProdFinEquiv a).val < (finProdFinEquiv b).val) :
    portStart N cell edgeID _ a rfl+g ≤ portStart N cell edgeID _ b rfl :=
  (start_transport N cell edgeID hc rfl hc ▸ port_before N cell edgeID hc rfl ho)

private theorem tile_ordinal_before {a a' : Fin (R+1)} {i i' : Fin V} (h : a < a' ∨ a = a' ∧ i < i') :
    (finProdFinEquiv (a,i)).val < (finProdFinEquiv (a',i')).val := by
  change i.val+V*a.val < i'.val+V*a'.val
  rcases h with h | ⟨rfl,hi⟩
  · have hb := Nat.mul_le_mul_left V (show a.val+1 ≤ a'.val from h)
    rw [Nat.mul_succ] at hb
    have := i.isLt
    omega
  · exact Nat.add_lt_add_right hi _

include placement privateAfter hg room in
/-- A positive later live candidate in the same cell begins only after
the entire preceding interval, in the physical ordering of the directory. -/
theorem candidate_ordered {i j : Fin (dir).candidates} {x y : Quad}
    (lt : i < j) (hx : live supplied base ((dir).row pp lp i) = some x)
    (hy : live supplied base ((dir).row pp lp j) = some y) (same : x.cell = y.cell) :
    x.start+x.width ≤ y.start := by
  obtain ⟨a,p,f,k,xi,xr⟩ := retained_live_candidate (dir) pp lp supplied base privateAfter i hx
  obtain ⟨a',p',f',k',yi,yr⟩ := retained_live_candidate (dir) pp lp supplied base privateAfter j hy
  rw [xr] at hx
  rw [yr] at hy
  obtain ⟨t,tx,cx,sx,wx,px,cap⟩ := located_live N cell edgeID lp placement hg room supplied base a p f k hx
  obtain ⟨u,ty,cy,sy,_,py,_⟩ := located_live N cell edgeID lp placement hg room supplied base a' p' f' k' hy
  let l := slice (fieldStart r w R link p f) w g k
  let l' := slice (fieldStart r w R link p' f') w g k'
  change t.val = l.1/g at tx
  change u.val = l'.1/g at ty
  change x.start = portStart N cell edgeID _ (a,t) rfl + l.1%g at sx
  change y.start = portStart N cell edgeID _ (a',u) rfl + l'.1%g at sy
  change x.width = l.2 at wx
  change l.1%g+l.2 ≤ g at cap
  have hc : cell (N.attach (a,t)) = cell (N.attach (a',u)) := Fin.ext (cx.symm.trans (same.trans cy))
  have idx := (show (dir).liveIndex a p f k < (dir).liveIndex a' p' f' k' from xi ▸ yi ▸ lt)
  have before := live_slice_order idx px py
  change a < a' ∨ a = a' ∧ l.1+l.2 ≤ l'.1 at before
  rw [sx,wx,sy]
  have apart (h : a < a' ∨ a = a' ∧ t < u) :
      portStart N cell edgeID _ (a,t) rfl+l.1%g+l.2 ≤ portStart N cell edgeID _ (a',u) rfl+l'.1%g := by
    have ord := separate_ports N cell edgeID hc (tile_ordinal_before h)
    omega
  rcases before with h | ⟨rfl,h⟩
  · exact apart (.inl h)
  · have du : t.val ≤ u.val := tx.trans_le ((Nat.div_le_div_right (show l.1 ≤ l'.1 by omega)).trans_eq ty.symm)
    rcases lt_or_eq_of_le du with du | du
    · exact apart (.inr ⟨rfl,du⟩)
    · obtain rfl := Fin.ext du
      have d₁ := Nat.mod_add_div l.1 g
      have d₂ := Nat.mod_add_div l'.1 g
      rw [← tx] at d₁
      rw [← ty] at d₂
      omega

include placement privateAfter hg room in
/-- The actual compact seven-word table retains this order after the private
slots and empty rows have been discarded. -/
theorem livePass_ordered (c : ℕ) : (liveQuads (dir) pp lp supplied base).Pairwise
    (fun x y => x.cell = c → y.cell = c → x.start+x.width ≤ y.start) := by
  unfold liveQuads
  rw [Layout.directory_eq_populated,List.filterMap_map]
  apply List.pairwise_filterMap.mpr
  have increasing : ((dir).populated pp lp).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  apply List.Pairwise.imp_of_mem _ increasing
  intro i j hi hj hlt x hx y hy cx cy
  have bi := List.mem_range.mp (List.mem_filter.mp hi).1
  have bj := List.mem_range.mp (List.mem_filter.mp hj).1
  exact candidate_ordered N cell edgeID pp lp placement supplied base privateAfter hg room
    (i := ⟨i,bi⟩) (j := ⟨j,bj⟩) hlt hx hy (cx.trans cy.symm)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentOrder.lean
section

/-! # The complete physical interval stream in dense cell-argument order

After stable bucketing each selected cell contains exactly the source
crossings, destination crossings, and positive literal or pin pieces of
its own supplied bank, ordered at their genuine dense offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory BorderVNP.Cube RoutingISA.SparseExterior
open scoped Classical

variable {D C m R r w link V g entries desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (pp lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (wires : CableRows N cell edgeID finProdFinEquiv.toEmbedding l mem)
local_atom "dir" => freeDirectory R r w link V g entries desc
local_atom "base" => fun c => mem (l.cells+2*c+1)
local_atom "loads" => Layout.directory (freeDirectory R r w link V g entries desc) pp lp

include placement privateAfter hg room in
private theorem live_placed {q : Quad} (hq : q ∈ liveQuads (dir) pp lp supplied base) :
    ∃ a : FreeBlock R V, let dst := lp (a.1.val*V+a.2.val)
      q.cell = (cell (N.attach a)).val ∧ dst.2 ≤ q.start ∧ q.start+q.width ≤ dst.2+g := by
  obtain ⟨row,hr,hq'⟩ := List.mem_filterMap.mp hq
  obtain ⟨i,hi,hrow,_⟩ := ((dir).mem_directory_iff pp lp row).mp hr
  rw [← hrow] at hq'
  obtain ⟨u,p,f,k,_,rfl'⟩ := retained_live_candidate (dir) pp lp supplied base privateAfter ⟨i,hi⟩ hq'
  rw [rfl'] at hq'
  obtain ⟨site,_,hc,hs,hw,_,hfit⟩ := located_live N cell edgeID lp placement hg room supplied base u p f k hq'
  refine ⟨(u,site),hc,?_,?_⟩
  · rw [placement (u,site),hs]; exact Nat.le_add_right ..
  · rw [placement (u,site),hs,hw]
    change portStart N cell edgeID _ (u,site) rfl+_+_ ≤ portStart N cell edgeID _ (u,site) rfl+g
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hfit _

include placement privateAfter hg room wires in
private theorem end_before_live (side : Bool) {a b : Quad}
    (ha : a ∈ (List.range l.count).filterMap (cable l mem side))
    (hb : b ∈ liveQuads (dir) pp lp supplied base) (same : a.cell=b.cell) : a.start+a.width ≤ b.start := by
  obtain ⟨i,hi,hq⟩ := List.mem_filterMap.mp ha
  obtain ⟨e,_,_,rfl⟩ := (cable_some_iff wires (List.mem_range.mp hi) side a).mp hq
  obtain ⟨p,hc,hs,_⟩ := live_placed N cell edgeID pp lp placement supplied privateAfter hg room hb
  exact (endpoint_before_free N cell edgeID finProdFinEquiv.toEmbedding placement side e p
    (Fin.ext (same.trans hc))).trans hs

include placement privateAfter hg room wires in
/-- The emitted quadruples in a cell's stable bucket are in the native dense
slab order. Every true cable interval ends before any following live data. -/
theorem stream_ordered (c : ℕ) : (stream l mem supplied loads).Pairwise
    (fun a b => a.cell = c → b.cell = c → a.start+a.width ≤ b.start) := by
  unfold stream
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨cablePass_ordered wires false c,cablePass_ordered wires true c,?_⟩,
    livePass_ordered N cell edgeID pp lp placement supplied base privateAfter hg room c,?_⟩
  · exact fun a ha b hb ac bc => source_dest_ordered wires c ha hb ac bc
  · intro a ha b hb ac bc
    rcases List.mem_append.mp ha with ha | ha
    · exact end_before_live N cell edgeID pp lp placement supplied privateAfter hg room wires false ha hb (ac.trans bc.symm)
    · exact end_before_live N cell edgeID pp lp placement supplied privateAfter hg room wires true ha hb (ac.trans bc.symm)

include placement counts privateAfter hg room wires in
/-- The exact argument of the sparse encoder is ordered and lies within its
real cell's supplied width. In particular an empty cell requires no record. -/
theorem physical_spans_ordered (data : ℕ → ℕ → Bool) (c : Fin C) :
    Ordered (suppliedSize N cell c) 0 (spans (stream l mem supplied loads) data c.val) := by
  apply spans_ordered _ (stream_ordered N cell edgeID pp lp placement supplied privateAfter hg room wires c.val)
  intro q hq hcell
  have endpoint (side : Bool) (hq : q ∈ (List.range l.count).filterMap (cable l mem side)) :
      q.start+q.width ≤ suppliedSize N cell c := by
    obtain ⟨i,hi,hr⟩ := List.mem_filterMap.mp hq
    obtain ⟨e,_,_,he⟩ := (cable_some_iff wires (List.mem_range.mp hi) side q).mp hr
    have atCell : endpointCell N cell side e = c := Fin.ext ((congrArg Quad.cell he).symm.trans hcell)
    rw [he,← atCell]
    exact endpointRow_fits N cell edgeID finProdFinEquiv.toEmbedding side e
  rcases List.mem_append.mp hq with ends | datum
  · rcases List.mem_append.mp ends with h | h
    · exact endpoint false h
    · exact endpoint true h
  · obtain ⟨a,hc,_,hs⟩ := live_placed N cell edgeID pp lp placement supplied privateAfter hg room datum
    have cap := live_base_fits N cell edgeID finProdFinEquiv.toEmbedding placement supplied counts a
    have placed := placement a
    have placeCell : (lp (a.1.val*V+a.2.val)).1 = c.val := (congrArg Prod.fst placed).trans (hc.symm.trans hcell)
    dsimp only at cap
    rw [placeCell,counts] at cap
    exact hs.trans cap

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedSparseCell.lean
section

/-! # Source intervals of the sparse call on a published signed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical
open scoped Classical

variable {D R r literalWidth link V g m C entries desc w : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (head base : ℕ) (old returned : Memory w) (actual : Fin C → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (origin stride : ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local_atom "mem" => readings returned
local_atom "f" => FragmentRows.Layout.fromFrame head (readings returned)
local_atom "supplied" => fun c : ℕ => (readings returned) ((f).supplied+c)
local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local_atom "dir" => freeDirectory R r literalWidth link V g entries desc
local_atom "published" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include place in
/-- The actual sparse emitter reads pairwise ordered logical intervals and their
true physical payloads at the selected recipient. The encoded-word bound uses
their actual span count, occupied bit count, and the report's literal tail. -/
theorem published_report_spans (c : Fin C) (tail : List Bool)
    (rows : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin C, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (bases : ∀ v : Fin C, mem ((f).host.cells+2*v.val+1)=origin+v.val*stride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp origin stride input ends
      (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (length : ((dir).directory pp lp).length<2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=published addr) :
    let ss := spans ((f).stream mem) data c.val
    Ordered (supplied c.val) 0 ss ∧ (∀ span ∈ ss, span.Reads (actual c)) ∧
      (encode (supplied c.val) tail 0 ss).length ≤ (2*w+4)*(ss.length+1)+2*(ss.map (fun u => u.bits.length)).sum+
        tail.length := by
  intro ss
  have written := FragmentRows.stream_from_published old head base dir pp lp mem original apart length words ptr num kept
  have order : Ordered (supplied c.val) 0 ss := by
    dsimp only [ss]
    have width : readings returned ((f).supplied+c.val)=suppliedSize N cell c := counts c
    rw [written,width]
    exact physical_spans_ordered (entries:=entries) (desc:=desc) N cell edgeID pp lp place supplied counts
      privateAfter hg room rows data c
  refine ⟨order,?_,encode_length tail ss order (returned ((f).supplied+c.val)).isLt⟩
  exact published_span_reads (entries:=entries) (desc:=desc) N cell edgeID finProdFinEquiv.toEmbedding head base old mem
    actual hg room pp lp origin stride place input ends c rows counts privateAfter bases read original apart length words
    ptr num kept

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedProposedPrivateBudget.lean
section

/-! # Funding the scanner before constructing any sparse argument row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA CompactMachine TeamScales

variable {T C D ns ne np : ℕ} {P J Origin : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table H coeff k B j n r w : ℕ}
    (b : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table H
      (coeff*(logWidth r n+1)^k))
    (paid : SparseExterior.PrivateCallsAt 3076 table (B+10) (j+1) H coeff k n r)
    (u : Fin T) (i : Fin (R.cells u).length)
local_atom "c" => R.order ⟨u,i⟩
local_atom "input" => FinalCell.cellInput N (fun v => (cell v).val) siteID edgeID portID
  owner (fun v => (state v).program) (c).val (layout u).gadgets (layout u).countWidth
local_atom "cursor" => FinalCell.countBase N (fun v => (cell v).val) (fun v => (state v).program)
  (c).val + (layout u).gadgets*(layout u).countWidth

open VPVNP.BurstRAM FragmentRows Diagonal.ExternalSew.Fragments

include b paid in
/-- A proposed report already has a sparse private-call budget on the
unfiltered native fragment stream. In particular its first inequality funds
the initial compact-row constructor before a sparse exterior run exists. -/
theorem ReceivedBounds.scheduled_report_proposal
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (assigned : ReportAssignments (R.cells u)) (f : FragmentRows.Layout) (ram : ℕ → ℕ)
    (data : ℕ → ℕ → Bool) (placed : CellPacket.Placed Origin) (extra : List Record)
    (supplied : ((R.cells u).get i).supplied=suppliedSize N (fun v => (cell v).val) (c).val)
    (scan : ram (f.supplied+(c).val)=((R.cells u).get i).supplied)
    (ordered : SparseExterior.Ordered (ram (f.supplied+(c).val)) 0 (spans (f.stream ram) data (c).val)) :
    let proposal := assigned.val.get (Fin.cast assigned.length.symm i)
    let field : SparseExterior.Field := ⟨proposal.supplied,spans (f.stream ram) data (c).val,proposal.bits⟩
    let logical := SparseExterior.logicalCell placed extra field
    logical=FinalCell.withWiring (input field.values) (supplements cursor ((origins c).map bundle)) →
      (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  intro proposal field logical seen
  have shape := assigned.row_eq i
  have sz := congrArg ReportCell.supplied shape
  have sizeEq : proposal.supplied=((R.cells u).get i).supplied := by
    change (assigned.val[i.val]'(i.isLt.trans_eq assigned.length.symm)).supplied=((R.cells u)[i.val]).supplied
    exact sz
  have tail : proposal.bits.length=((R.cells u).get i).tailWidth := by
    rw [ReportCell.bits_length]
    have old := congrArg ReportCell.tailWidth shape
    change (assigned.val[i.val]'(i.isLt.trans_eq assigned.length.symm)).tailWidth=((R.cells u)[i.val]).tailWidth
    simpa only [ReportCell.withTape_tailWidth] using old
  apply b.scheduledArgument R N cell siteID edgeID portID owner state host bundle origins paid u i hn hr hH hm he hw hwn digits size
    field _ _ (sizeEq.trans supplied) tail placed extra seen
  · change SparseExterior.Ordered proposal.supplied 0 (spans (f.stream ram) data (c).val)
    rwa [sizeEq,←scan]
  · exact fun span member => stream_positive _ _ _ _ _ _ span member

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedReachedBudget.lean
section

/-! # All owned private calls on one selected signed emission -/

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

open Packing.InheritedBank Packing.BottomReports
local_atom "charge" => S.publicProgramFactor^T*mass
local_atom "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)) charge
local_atom "prRows" => 16*(e.count+1)
local_atom "fifth" => TeamScales.width (k+1) (1/5)
local_atom "fourth" => TeamScales.width (k+1) (1/4)

/-- Pay the sparse-launch cutoff at every owned physical ordinal of the
selected witness. The cell identity is obtained from the selected published
packet and the actual binding stream, even on rejected count or use guesses. -/
theorem issuedReachedBudget (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (owners published : Fin (B).siteRows → ℕ)
    (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    (src : ∀ t,ReportAssignments ((received v).cells t))
    {tags hdr depth₀ depth₁ ctl offsets liveBase portCount : ℕ}
    (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ)
    {pub : Arg → Word rw} {mac : TeamOpcode.Macros rw 8} {bank : RoutingISA.Bank rw} {initial : Memory rw}
    {banks : CellBanks.Layout} {cursor : ReportCursor}
    (report : Evaluator.Returns prepareCellReports pub mac bank initial)
    {args : Key → ℕ} (out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (addresses : ∀ j, args (ptr j)=(sourceSlot) j) (alloc : ReportAllocation (task).before (task).after banks (charts u) ((received v).cells u) cursor)
    (fragmentFit : ((FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2))).Fits rw (readings report.val.2.2)) (cc : (readings report.val.2.2) ((readings pub 0)+11)=(task).cube.cells)
    (emission : SparseEmission (task) (FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2)) report.val.2.2 fragmentFit cc.symm)
    (size : (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).before (readings emission.output) (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).cells=(((received v).cells u)).length)
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).before (readings emission.output) (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).cells)) →
      SparseCell (task) (FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2)) report.val.2.2 data i.val)
    (rowOrder : ∀ i, (rows i).number.val=globalCell (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).toLayout (readings emission.output) i.val)
    (issued : ∀ j, (rows j).number=(received v).order ⟨u,Fin.cast size j⟩ ∧
      (rows j).tail=((src u).val.get (Fin.cast (src u).length.symm (Fin.cast size j))).bits)
    (sourceWidth : ∀ i, (readings report.val.2.2) (((FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2))).supplied+(rows i).number.val)=suppliedSize net keyN (rows i).number.val)
    (hm : 0 < m) (hr : 0 < r) (short : seedBlock≤link) (gpos : 0 < parameters.report.gadgets)
    (ids : ∀ z, num (pos z)≤parameters.report.gadgets-1) (occupied : ∀ x, owners ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCallsAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (digits : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (hw : 0<rw) (hW : rw≤k+1)
    (returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc)) :
    ∀ (hf : (cells+1+directory.words.length+(cells+1)≤2^depth₀)) (hs : (cells+1+(Schema.coords (directory.referenceRows ptr).length).length+(cells+1)≤2^depth₁)),
      let places := Terminal.placeAt (signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr) directory ptr base sourceSlot body (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)) (readings emission.output) hf hs)
      let fields := SparseEmission.globalCells (a:=task) (team:=u.val) (frame:=(readings pub 0)) (offsets:=offsets) (ctl:=ctl)
        («live»:=liveBase) (ports:=portCount) emission rows
      ∀ c < (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).cells, (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).owner (readings emission.output) c=(((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).team →
        let logical := SparseExterior.logicalCell (places c) (seedExtras ((received v).cells u) cursor c) (fields c).field
        (CompactFrame.pack rw (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤
          TeamScales.width (k+1) (1/2) ∧ logical.directory.ProfileWidths ∧ SparseExterior.clock rw logical.directory
            logical.privateWires (fields c).field≤(k+1)^25 := by
  intro hf hs places fields
  have bounds := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words good seeds free count pos
    num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos ids v owners occupied scale
  have tails (j : Fin ((((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).before (readings emission.output) (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).cells)) :
      (rows j).tail.length=((((received v).cells u)).get (Fin.cast size j)).tailWidth := by
    rw [(issued j).2,ReportCell.bits_length]
    have shape := congrArg ReportCell.tailWidth ((src u).row_eq (Fin.cast size j))
    change ((src u).val[(Fin.cast size j).val]'((Fin.cast size j).isLt.trans_eq (src u).length.symm)).tailWidth=(((received v).cells u)[(Fin.cast size j).val]).tailWidth
    simpa only [ReportCell.withTape_tailWidth] using shape
  apply bounds.scheduled_emitted_calls (a:=task) (received v) net (B).cell (B).siteID (B).edgeID (B).portID owners (B).programs
    original coreBundle (fun c => Packing.BundleDirectory.sourceRows home c.val) scheduled u emission rows
    (Nat.succ_pos k) hr (by omega) le_rfl le_rfl hw hW digits scale.marked size rowOrder
    (fun j => (issued j).1) sourceWidth tails places (seedExtras ((received v).cells u) cursor)
  intro i c field
  apply plan.signedReport_seen p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin v u i owners alloc (places c.val) field
  exact ((B).nativeCallPlacement directory ptr args base out sourceSlot body
    (fun j => readings emission.output ((((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).banks+2*j.val+1))
    (fun j => (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).scratch+(((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).scratchStride*j.val) (fun j => (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).bursts+(((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).burstStride*j.val)
    (fun j => denseReportBits (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).toLayout (readings emission.output) j.val)
    addresses owners published agree (charts u) returned hf hs c).2

/-- The same selected source certifies the proposed field before the compact
native row constructor. Its first bound pays that constructor on arbitrary
guess and use tapes with the original row's fixed width. -/
theorem issuedProposalBudget (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (owners published : Fin (B).siteRows → ℕ)
    (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    (src : ∀ t,ReportAssignments ((received v).cells t))
    {tags hdr depth₀ depth₁ ctl offsets liveBase portCount : ℕ}
    (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ)
    {pub : Arg → Word rw} {mac : TeamOpcode.Macros rw 8} {bank : RoutingISA.Bank rw} {initial : Memory rw}
    {banks : CellBanks.Layout} {cursor : ReportCursor}
    (report : Evaluator.Returns prepareCellReports pub mac bank initial)
    {args : Key → ℕ} (out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (addresses : ∀ j, args (ptr j)=(sourceSlot) j) (alloc : ReportAllocation (task).before (task).after banks (charts u) ((received v).cells u) cursor)
    (fragmentFit : ((FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2))).Fits rw (readings report.val.2.2)) (cc : (readings report.val.2.2) ((readings pub 0)+11)=(task).cube.cells)
    (emission : SparseEmission (task) (FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2)) report.val.2.2 fragmentFit cc.symm)
    (data : ℕ → ℕ → Bool)
    (sorted : ∀ i : Fin (((received v).cells u)).length, let c := (received v).order ⟨u,i⟩
      SparseExterior.Ordered ((readings report.val.2.2) (((FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2))).supplied+c.val)) 0 (Fragments.spans (((FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2))).stream (readings report.val.2.2)) data c.val))
    (sourceWidth : ∀ i : Fin (((received v).cells u)).length, let c := (received v).order ⟨u,i⟩
      (readings report.val.2.2) (((FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2))).supplied+c.val)=suppliedSize net keyN c.val)
    (hm : 0 < m) (hr : 0 < r) (short : seedBlock≤link) (gpos : 0 < parameters.report.gadgets)
    (ids : ∀ z, num (pos z)≤parameters.report.gadgets-1) (occupied : ∀ x, owners ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCallsAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (digits : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (hw : 0<rw) (hW : rw≤k+1)
    (returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc)) :
    ∀ (hf : (cells+1+directory.words.length+(cells+1)≤2^depth₀)) (hs : (cells+1+(Schema.coords (directory.referenceRows ptr).length).length+(cells+1)≤2^depth₁)) (i : Fin (((received v).cells u)).length),
      let places := Terminal.placeAt (signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr) directory ptr base sourceSlot body (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount))
        (readings emission.output) hf hs)
      let c := (received v).order ⟨u,i⟩
      let proposal := (src u).val.get (Fin.cast (src u).length.symm i)
      let field : SparseExterior.Field := ⟨proposal.supplied,Fragments.spans (((FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2))).stream (readings report.val.2.2)) data c.val,proposal.bits⟩
      let logical := SparseExterior.logicalCell (places c.val) (seedExtras ((received v).cells u) cursor c.val) field
      (CompactFrame.pack rw (Packet.input logical.directory logical.privateWires field.bytes)).length ≤
        TeamScales.width (k+1) (1/2) ∧ logical.directory.ProfileWidths ∧ SparseExterior.clock rw logical.directory
          logical.privateWires field≤(k+1)^25 := by
  intro hf hs i places c proposal field logical
  have bounds := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words good seeds free count pos
    num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos ids v owners occupied scale
  have width := plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free count pos
    num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i
  apply bounds.scheduled_report_proposal (received v) net (B).cell (B).siteID (B).edgeID (B).portID owners (B).programs
    original coreBundle (fun c => Packing.BundleDirectory.sourceRows home c.val) scheduled u i
    (Nat.succ_pos k) hr (by omega) le_rfl le_rfl hw hW digits scale.marked (src u) (FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2)) (readings report.val.2.2)
    data (places c.val) (seedExtras ((received v).cells u) cursor c.val) width.1 ((sourceWidth i).trans width.1.symm) (sorted i)
  apply plan.signedReport_seen p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin v u i owners alloc (places c.val) field
  exact ((B).nativeCallPlacement directory ptr args base out sourceSlot body
    (fun j => readings emission.output ((((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).banks+2*j.val+1))
    (fun j => (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).scratch+(((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).scratchStride*j.val) (fun j => (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).bursts+(((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).burstStride*j.val)
    (fun j => denseReportBits (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).toLayout (readings emission.output) j.val)
    addresses owners published agree (charts u) returned hf hs c).2

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedFundedOwnedPrefix.lean
section

/-! # The selected prefix with earned argument quota and authenticated original descriptions -/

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

open FiniteEvaluator
open Packing.InheritedBank Packing.BottomReports
local_atom "charge" => S.publicProgramFactor^T*mass
local_atom "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)) charge
local_atom "prRows" => 16*(e.count+1)
local_atom "fifth" => TeamScales.width (k+1) (1/5)
local_atom "fourth" => TeamScales.width (k+1) (1/4)


set_option quotPrecheck false

/-- The returned owned report packet and retained placement use the actual
delivered site descriptions and the measured quota for the selected frozen
row/tail. No second patch or schedule image is chosen. -/
noncomputable def fundedOwnedPrefixPacket (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (owners published : Fin (B).siteRows → ℕ)
    (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    (src : ∀ t,ReportAssignments ((received v).cells t))
    {tags hdr depth₀ depth₁ ctl offsets liveBase portCount : ℕ}
    (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ)
    {cursor : ReportCursor}
    (U : Fin (R+1) → PinStart SparseExterior.driver (k+1) rw)
    (active : PinStart.JointPrefix (cube.cubeID e) U) :=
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
  fun {bound : ℕ} (axis : Fin ((task).cube.n+1))
    {args : Key → ℕ} (out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (addresses : ∀ i, args (ptr i)=(sourceSlot) i) (alloc : ReportAllocation (task).before (task).after ((task).cube.cellWriter head ctl axis) rl reports cursor)
    (seed : PreparedReportInput pub initial reports cursor span)
    (fragmentFit : (f).Fits rw mem) (pointer : mem (head+92)=ctl)
    (place : (task).SparsePlacement head ctl) (sparseGeometry : SparseGeometry (task) f offsets ctl)
    (cc : mem (head+11)=(task).cube.cells) {readerIn readerGuess readerGates : ℕ} (limit : (task).endAddress rw readerIn readerGuess readerGates<2^rw)
    (geometry : TaskSourceGeometry (task) head offsets ctl mem (some u.val))
    (fromControls : ∀ z, ctl+37 ≤ z → z<(task).cube.header.header → readings initial z=base z)
    (frameEq : (rl).frame=head)
    (sorted : (scan).sorted=top) (padded : (scan).padded=2^depth₁)
    (stops : (scan).stops=(task).cube.cells+1+(Schema.coords (directory.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^depth₁) ≤ (task).cube.header.header)
    (ranks : ∀ j : Fin (2^depth₁), base (top+(2^depth₁+j.val))<2^depth₁)
    (ordered : DescriptorRanks ((task).cube.cells+1) (scan).stops depth₁ (scan).sorted base)
    {source : ℕ → ℕ} (controls : (scan).Room rw) (image : readings initial=(scan).published source)
    (numeric : ∀ i, (task).cube.cellBank ≤ (sourceSlot) i ∧ (sourceSlot) i+span ≤ (task).cube.stop)
    (boxRoom : ∀ i, hdr+(boxBody (body i)).length ≤ span) (widths : ∀ i, (boxBody (body i)).length<2^hdr)
    (hw : 0<rw) (hW : rw ≤ inputSize)
    (scratch : scratchWindow (inputSize) ≤ (task).p.scratchStride) (burst : burstWindow (inputSize) ≤ (task).p.burstStride)

    (emission : SparseEmission (task) f (report).val.2.2 fragmentFit cc.symm)
    (size : (scan).before (readings emission.output) (scan).cells=(reports).length)
    (ordinal : ∀ j : Fin (reports).length, (reports)[j].number=globalCell (scan).toLayout (readings emission.output) j.val)
    (beforeHeader : head+112 ≤ (task).cube.header.header) (headerWidth : (charts u).fieldWidth=hdr)
    (originals : ∀ c : Fin cells, ∀ j, Sum.inr j∈directory.cellBoxes c.castSucc → home j=c)
    (intervals : SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride)
    (fromHost : ∀ j : Fin (deliveries).entries,
      (∃ c∈(received v).cells u, c.number=(home j).val) →
      (bundle j).delivered (charts u) (deliveries).description (OpenSuffix.hostImage (pub 0).val (readings (visit).owned.val.2.2)) ∧
      (bundle j).SiteRoom (charts u) rw (deliveries).description)
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((scan).before (readings emission.output) (scan).cells)) →
      SparseCell (task) f (report).val.2.2 data i.val)
    (rowOrder : ∀ i, (rows i).number.val=globalCell (scan).toLayout (readings emission.output) i.val)
    (issued : ∀ j, (rows j).number=(received v).order ⟨u,Fin.cast size j⟩ ∧
      (rows j).tail=((src u).val.get (Fin.cast (src u).length.symm (Fin.cast size j))).bits)
    (sourceWidth : ∀ i, (readings (report).val.2.2) (((FragmentRows.Layout.fromFrame (readings pub 0) (readings (report).val.2.2))).supplied+(rows i).number.val)=suppliedSize net keyN (rows i).number.val)
    (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link) (gpos : 0 < parameters.report.gadgets)
    (ids : ∀ z, num (pos z) ≤ parameters.report.gadgets-1) (occupied : ∀ x, owners ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCallsAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (digits : (parameters.report.gadgets-1).size+1 ≤ breadth*(logWidth r (k+1)+1)^steps)
    (atBank : emission.bank=(parts).1.val.2.1) (atMemory : emission.output=(parts).1.val.2.2)
    (outer : (scan).Fields mem) (word : mem (head+30)=rw)
    (callLimit : mem (head+14)=(task).before.limit) (taskAt : mem (head+89)=((task).tasks u.val head offsets ctl).tasks)
    (controlWords : ∀ i : Fin 37, mem (ctl+i.val)=(task).controls i.val)
    (returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc))
    (fieldHeader : Fin (deliveries).entries → Packing.BottomReports.BundleHeader)
    (openRoom : (task).OpenRoom head offsets ctl liveBase portCount (deliveries).entries (2^bound) rw)
    (openPlace : FiniteEvaluator.OpenSuffix.Placement ((task).openInputs u.val head offsets ctl liveBase portCount
      (deliveries).entries bound home fieldHeader) (task).cube (task).before head (readings (visit).owned.val.2.2))
    (openReady : FiniteEvaluator.OpenSuffix.Ready ((task).openInputs u.val head offsets ctl liveBase portCount
      (deliveries).entries bound home fieldHeader) head (readings (visit).owned.val.2.2) rw)
    (ownedWord : ∀ c : Fin cells,readings (visit).owned.val.2.2 ((task).cube.hostDirectory+2*c.val)=(issuingTeam c).val)
    (restored : ∀ i : Fin ((received v).cells u).length, let c := (received v).order ⟨u,i⟩
      ((emission.globalCells (team:=u.val) (frame:=head) (offsets:=offsets) (ctl:=ctl) («live»:=liveBase)
        (ports:=portCount) rows c.val).field).values=List.ofFn
          (pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin v c)++
          ((src u).val.get (Fin.cast (src u).length.symm i)).bits) =>
  let stage := (task).openInputs u.val head offsets ctl liveBase portCount (deliveries).entries bound home fieldHeader
  let storedBodies := plan.issuedReportBodiesAt p fit W position code sites edges ports table words good seeds free count pos num
    hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u (visit) stage openReady openPlace beforeHeader
    headerWidth alloc seed intervals fromHost directory originals emission size ordinal
  let budgets := plan.issuedReachedBudget p fit W position code sites edges ports table words good seeds free count pos num
    hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u owners published agree src
    directory ptr base (report) out addresses alloc fragmentFit cc emission size rows rowOrder issued sourceWidth
    hm hr short gpos ids occupied scale scheduled digits hw hW returned
  let packet := plan.ownedPrefixPacket p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u pin owners published agree src
    directory ptr base U active axis out addresses alloc seed fragmentFit pointer place sparseGeometry cc limit geometry fromControls
    frameEq sorted padded stops tableRoom ranks ordered controls image numeric boxRoom widths hw hW scratch burst emission
    size ordinal storedBodies rows rowOrder budgets atBank atMemory outer word callLimit taskAt controlWords returned
    fieldHeader openRoom openPlace openReady ownedWord restored
  Classical.indefiniteDescription _ packet

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSparseReportLaunch.lean
section

/-! # A returned signed report launches its authentic compact native cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m) (i : Fin cs.length) (c : Fin arena.fragments.cells)
local_atom "mem" => readings run.val.2.2
local_atom "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local_atom "supplied" => fun n : ℕ => mem ((f).supplied+n)
local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local_atom "dir" => freeDirectory R r literalWidth link V g entries desc
local_atom "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local_atom "chosen" => (assignedReportReturnEquiv seed mac s).symm run
local_atom "report" => (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)
local_atom "ss" => spans ((f).stream mem) data c.val
local_atom "field" => (⟨(report).supplied,ss,(report).bits⟩ : SparseExterior.Field)

include place alloc header in
/-- From an arbitrary scanner return, take the global row which its real
header names. The published seven-word directory and scattered native
source words determine its sparse spans. The clocked private packet bound
pays its physical byte window. Its restored value includes every logical
lane of the original end assignment, followed by exactly this report. -/
theorem exists_returned_sparse_cell (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (global : c.val=(report).number) (executing : actual c=run.val.2.2)
    (address : mem ((f).host.cells+2*c.val+1)=(report).external) (sup : supplied c.val=(report).supplied)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (rows : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (num : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n p : ℕ} (packet : CellSparse.Directory) (hn : 1≤n) (hw : 0<w) (hw' : w≤n)
    (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n)
    (paid : (CompactFrame.pack w (Packet.input packet p (field).bytes)).length≤TeamScales.width n (1/2)) :
    ∃ v : FragmentRows.SparseCell arena f run.val.2.2 data i.val, v.number=c ∧ v.tail=(report).bits ∧
      (v.owned (fit:=fits) (cells:=hCells)).field.values=
        List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(report).bits := by
  have stream := published_report_spans (entries:=entries) (desc:=desc) N cell edgeID head base old run.val.2.2
    actual hg room pp lp arena.cube.cellBank arena.cube.cellStride place input ends c (report).bits rows counts
    privateAfter bases read original apart len words ptr num kept
  have order : SparseExterior.Ordered (report).supplied 0 ss := sup ▸ stream.1
  have sources : ∀ span ∈ ss, span.Reads run.val.2.2 := executing ▸ stream.2.1
  have occupied := (SignedTaskArena.windows_of_packet packet field hn hw hw' paid).1
  have extent : (SparseExterior.encode (report).supplied (report).bits 0 ss).length ≤ arena.fragments.stride :=
    occupied.trans_eq window.symm
  let v := sparseCellOfReportReturn arena banks f data alloc seed header run i c global address sup bankStart stride
    order sources extent
  refine ⟨v,rfl,rfl,?_⟩
  let pos : Fin (chosen).val.length := ⟨i.val,i.isLt.trans_eq (chosen).length.symm⟩
  let cursor := ((chosen).val.take i.val).foldl (fun a c => c.after a) q
  have reportRead : (report).BindingReadback cursor mem := returned_report_binding alloc seed run pos
  exact owned_report_values (entries:=entries) (desc:=desc) arena N cell edgeID finProdFinEquiv.toEmbedding head base old run.val.2.2
    fits hCells rows hg room pp lp place counts privateAfter input ends v report cursor reportRead global alloc.widths.symm
    address sup original apart len words ptr num kept

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedSparseFields.lean
section

/-! # Compact signed sparse inputs on every actual returned report row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local_atom "mem" => readings run.val.2.2
local_atom "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local_atom "supplied" => fun n : ℕ => mem ((f).supplied+n)
local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local_atom "dir" => freeDirectory R r literalWidth link V g entries desc
local_atom "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local_atom "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200

include place alloc header in
/-- The choices of honest sparse cells made on the *same* returned report memory
assemble into the actual globally indexed fields of the sparse argument writer.
The incoming rows may use every possible count digit and source-box bit. -/
theorem returned_sparse_fields (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) {team offsets ctl live ports : ℕ}
    (src : ReportAssignments cs) (returned : (assignedReportReturnEquiv seed mac s).symm run=src)
    (host : Fin cs.length → Fin arena.fragments.cells)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (wiring : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (total : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n : ℕ} (packet : Fin cs.length → CellSparse.Directory) (pw : Fin cs.length → ℕ)
    (hn : 1≤n) (hw : 0<w) (hw' : w≤n) (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n) :
    let R := arena.controlRows team head offsets ctl live ports
    let count := R.toLayout.before (readings e.output) arena.cube.cells
    let proposed := fun i : Fin cs.length => src.val.get (Fin.cast src.length.symm i)
    ∀ (roster : count=cs.length),
    (∀ i : Fin count, (host (Fin.cast roster i)).val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) i.val) →
    (∀ i, let c := host i; let r := proposed i
      c.val=r.number ∧ actual c=run.val.2.2 ∧ mem ((f).host.cells+2*c.val+1)=r.external ∧ supplied c.val=r.supplied) →
    (∀ i, let c := host i; let rr := proposed i
      let field : SparseExterior.Field := ⟨rr.supplied,spans ((f).stream mem) data c.val,rr.bits⟩
      (CompactFrame.pack w (Packet.input (packet i) (pw i) field.bytes)).length≤TeamScales.width n (1/2)) →
    ∃ rows : (j : Fin count) → SparseCell arena f run.val.2.2 data j.val,
      (∀ j,(rows j).number=host (Fin.cast roster j) ∧ (rows j).tail=(proposed (Fin.cast roster j)).bits) ∧
      ∀ i : Fin cs.length, let c := host i
        ((e.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
          rows c.val).field).values=
            List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
  intro R count proposed roster ownerOrder owned paid
  have all (i : Fin cs.length) :
      ∃ v : SparseCell arena f run.val.2.2 data i.val,
        v.number=host i ∧ v.tail=(proposed i).bits ∧
        (v.owned (fit:=fits) (cells:=hCells)).field.values=
          List.ofFn (Placement.endSupply N cell (host i) edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
    obtain ⟨key,executing,addr,supply⟩ := owned i
    have same : (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)=proposed i := by cases returned; rfl
    exact same ▸ exists_returned_sparse_cell arena N cell edgeID head base old actual hg room pp lp place input ends banks
      alloc seed header run i (host i) fits hCells (same.symm ▸ key) executing (same.symm ▸ addr) (same.symm ▸ supply)
      bankStart stride wiring counts privateAfter bases read original apart len words ptr total kept (packet i) hn hw hw'
      window (same.symm ▸ paid i)
  let rows (j : Fin count) := (all (Fin.cast roster j)).choose
  refine ⟨rows,fun j => ⟨(all _).choose_spec.1,(all _).choose_spec.2.1⟩,?_⟩
  intro i c
  let j := Fin.cast roster.symm i
  have eq : Fin.cast roster j=i := Fin.ext rfl
  have here : c.val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) j.val :=
    (congrArg (fun t => (host t).val) eq.symm).trans (ownerOrder j)
  rw [here,e.globalCells_at (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j]
  exact (all i).choose_spec.2.2

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceReportSparseLaunch.lean
section

/-! # Compact sparse cells launched from the actual selected report inverse -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- The actual report return, decoded in the received source's row order. -/
theorem ReportArgumentCut.assignment {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {mem : Memory w}
    {s : Bank w} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {ret : Returns prepareCellReports pub mac s mem} {rows : ReportAssignments cs}
    (cut : ReportArgumentCut ret rows q n) :
    (assignedReportReturnEquiv cut.seed mac s).symm ret=rows := by
  change reportAssignmentEquiv cs ((reportReturnEquiv cut.seed mac s).symm ret)=rows
  rw [←cut.chosen,Equiv.apply_symm_apply]

end RoutingISA.Evaluator.SignedPrep

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local_atom "mem" => readings run.val.2.2
local_atom "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local_atom "supplied" => fun n : ℕ => mem ((f).supplied+n)
local_atom "bank" => fillFree hg room input (fun _ => false)
local_atom "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local_atom "dir" => freeDirectory R r literalWidth link V g entries desc
local_atom "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local_atom "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200


open RoutingISA.Evaluator.SignedPrep

/-- At the original control return, the source-ordered report cut supplies
both the physical inputs and the proposal equality of the sparse launcher. -/
noncomputable abbrev returnedSparseFieldsOnCut
    (src : ReportAssignments cs) (cut : ReportArgumentCut run src q description)
    (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) (team offsets ctl live ports : ℕ) :=
  returned_sparse_fields (entries:=entries) (desc:=desc) arena N cell edgeID head base old actual hg room pp lp place input ends banks alloc cut.seed header run
    fits hCells e (team:=team) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) src cut.assignment

end Diagonal.ExternalSew.Fragments

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 170000
set_option maxRecDepth 6500


/-- On every jointly supported candidate, use the actual chronological control
and report return to provide an original source-ordered launcher cut; every
digit used by the subsequent compact field is this proposal's digit. -/
theorem PreparationFrame.sourceEquiv_sparse_proposal (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let data := (B raw).localRows checked u
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ∃ cut : ReportArgumentCut v.reports (reports u) data.cursor data.description,
      (assignedReportReturnEquiv cut.seed (mac full.1 u) v.controls.val.2.1).symm v.reports=reports u := by
  intro full raw a checked data v
  obtain ⟨cut⟩ := F.sourceEquiv_report_cut fixed S B agree q reports u
  exact ⟨cut,cut.assignment⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

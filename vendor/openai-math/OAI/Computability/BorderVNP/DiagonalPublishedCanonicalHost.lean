-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.CubeScatterReturnedPadding
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalBootedProfilePublication.lean
section

/-! # Signed placement and directory outputs of a particular booted physical pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local_atom "B" => a.operands u slot packet
local_atom "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local_atom "controlBase" => controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
local_atom "sc" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local_atom "sw" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local_atom "si" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)

set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

/-- A returned placement followed by the directory writer, at the same pin
and geometry memory. The receipts carry the real routing and label tables. -/
def PublishedPin : Prop :=
    ∃ (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (mid lastMem : Memory w),
      let pp := Directory.ISA.placement (readings mid) (loc).raw
      let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
      let rows := dir.directory pp lp
      let lab := LabelIndex.layout a.frame (readings lastMem)
      epoch.val.2.2=mid ∧ published.val.2.2=lastMem ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ published.val.1.flatMap TeamRAM.Event.choices=[] ∧
      usedPin+traceCost epoch.val.1+traceCost published.val.1 ≤
        profCost+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      lastMem=Directory.ISA.publish mid a.frame a.next rows ∧ (loc).Fits w (readings prePlace) ∧
      (loc).Image (readings prePlace) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem ∧
      fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (task.cube.table a.frame count) (readings lastMem)) ∧
      (∃ writer : SlottedWriter task.cube dir pp lp (B).layout pub mid a.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      (∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab (readings lastMem))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin task.cube.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings lastMem) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding)) ∧
      ∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs prePlace,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites

section Physical

variable {R r t link inner n : ℕ} {Edge : Type} {gen : Fragment CellMacro.Generator.IO}
    {G : Wiring R r t d link inner n Edge} {pubs : Fin (R+1) → Arg → Word w}
    {registers : Fin (R+1) → RoutingISA.Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {wire : Exterior R r link → Bool} {teamID : Fin (R+1)}
    (run : BootedPinStart gen G pubs registers args pin wire teamID)
local_atom "mac₀" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local_atom "lib" => install gen n mac₀
local_atom "L₀" => G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase
local_atom "f₀" => G.transferFrame teamID (args teamID).header (args teamID).dst
local_atom "F₀" => G.processorFields teamID pin wire (args teamID).ibase (args teamID).hbase (args teamID).starbase
local_atom "initial" => processorMemory F₀ w
local_atom "pubs₀" => pubs teamID
local_atom "bank₀" => registers teamID
variable {s k b depth : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (extent raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    (A : AdviceLayout) (guess : Fin (G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase).guessWidth → Bool)
include net ids wireFit liveWidth in
/-- The concrete boot dictionary authenticates the pin of the geometry
run. All 28 emitted signed controls are available on that same memory. -/
theorem booted_profile_publication {o time : ℕ} {words : Fin o → ℕ}
    (paths : ProfilePaths (withStartup pinGeometry) (L₀).guessWidth pubs₀ lib bank₀ initial True time origin words
      (BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀))
    (images : ∀ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings ret.val.2.2) ∧
        ∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val)
    (pubEq : pubs₀=(B).bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells))
    (installed : packet.extension=signedProfileExtension task old dir origin task.cube.cables task.cube.cells
      raw team subtotalWidth fresh reserve gates outputs width off ell)
    (fits : (B).Fits w) (room : task.cube.stop<2^w) (widthOne : 1<2^w) (hk : k≤b) (hw : b≤w)
    (cells : 0<task.cube.cells) (cellsFit : task.cube.cells≤2^w)
    (span : a.next+7*dir.candidates≤origin) (rawRoom : a.next+7*dir.candidates≤task.cube.header.header)
    (dt : dir.teams=a.teams) (dp : dir.processors=a.processors) (dl : dir.literal=a.literal) (ll : dir.link=a.link)
    (fieldsPos : 0<dir.fields) (two : dir.fields≤2) (teamsPos : 0<dir.teams)
    (procs : dir.processors≤dir.sites) (entries : dir.entries≤dir.teams*dir.sites)
    (payload : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (bounded : dir.DestinationBounds)
    (localRoom : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (globalRoom : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description≤extent)
    (ctrl : controlBase+8<2^w) (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir (loc).raw (tabs).livePairs extent)<2^w)
    (dst : (f₀).dst=a.broadcastBase) (length : hdr.length=a.header) (gap₀ : task.controls 8=gap) :
    ∃ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess ∧ traceCost ret.val.1≤time ∧
      BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀ guess ret.val.2.2 ∧
      (∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val) ∧
      PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f₀ hdr fields pubs₀ lib
        guess (run.pins guess).val.2.1 (run.pins guess).val.2.2 ret.val.2.1 ret.val.2.2
        (run.used+traceCost (run.pins guess).val.1) (traceCost ret.val.1) := by
  obtain ⟨profile,eff⟩ := paths.outputs trivial
  let ret := profile guess
  have read := paths.memory ret guess (eff guess).1
  obtain ⟨img,controls⟩ := images ret
  have gapRead := (controls ⟨8,by decide⟩).trans gap₀
  have boot := run.boot
  rw [siteLibrary_installed gen n] at boot
  refine ⟨ret,(eff guess).1,(eff guess).2.1,read,controls,?_⟩
  exact signed_profile_publication task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
    a u slot packet other old origin gap extent raw team subtotalWidth fresh reserve gates outputs width off ell
    boot run.stable run.positive run.pins (fun v => (run.outputs v).1) profile (fun v => (eff v).1) guess
    pubEq installed fits room widthOne hk hw cells cellsFit span rawRoom dt dp dl ll fieldsPos two teamsPos procs
    entries payload bounded localRoom globalRoom ctrl wordRoom dst length fields read img gapRead

end Physical
end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedControlReadback.lean
section

/-! # Reading the actual independently selected epoch and public writer memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local_atom "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

/-- An original preparation may enumerate its epoch and directory independently
from the physical publication certificate. Their actual memories still carry
the same private placement, complete run's pin inputs and 81 signed fields. -/
theorem PublishedPin.actual_readback
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) :
    let mid := epoch.val.2.2
    let lastMem := published.val.2.2
    let pp := Directory.ISA.placement (readings mid) (loc).raw
    let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
    lastMem=Directory.ISA.publish mid a.frame a.next (dir.directory pp lp) ∧
      (loc).Image (readings prePlace) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem := by
  obtain ⟨e,p,mid,lastMem,placed,atPub,firstEmpty,secondEmpty,_,written,_,image,routed,booted,_⟩ := sources
  have first := SignedPrep.return_eq_of_empty pub mac (show epochPlacement.nativeOnly=true by decide) e epoch firstEmpty
  subst epoch
  have second := SignedPrep.return_eq_of_empty pub mac (show Directory.ISA.program.nativeOnly=true by decide) p published secondEmpty
  subst published
  subst mid
  subst lastMem
  exact ⟨written,image,routed,booted⟩

/-- The separately selected site's real middle RAM carries the frozen private
placement, and its actual pre-placement geometry fits the word. -/
theorem PublishedPin.private_geometry
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (mid : Memory w) (actual : epoch.val.2.2=mid) :
    (loc).Fits w (readings prePlace) ∧ (loc).Image (readings prePlace) dir.entries (readings mid) := by
  have readback := PublishedPin.actual_readback task dir N cell edgeID portID original live a u slot packet origin
    gap f hdr fields pub mac v postPin pinMem preRegs prePlace usedPin profCost sources epoch published
  obtain ⟨_,_,_,_,_,_,_,_,_,_,fitted,_⟩ := sources
  exact ⟨fitted,actual ▸ readback.2.1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenPublicationTransport.lean
section

/-! # Reusing one returned packet at the deployed operand addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots Packing
open Crossing RoutingOutputs CellAddressCircuit CellAddressPhysical

/-- Reindex the actual scan and the emitted routing image along the allocator's
address and clock identities. The witness is the same full profile return. -/
theorem published_pin_at_operands {w d p dim k o : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ]
    {bits : Port → ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network dim Port bits)
    (tile : N.Site → Fin task.cube.cells) (edge : N.Edge ↪ Fin task.cube.cables) (port : Port ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : Fin dir.teams × Fin dir.sites ↪ Port)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (pk : ReferencePacket w d)
    (dataGap : ℕ) (f : BroadcastFrame) (header : List Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (initial : Memory w) (bank : Bank w) (sub : Fin k → Bool) (pinBank : Bank w) (pinRAM : Memory w) (used : ℕ)
    {fs pf : Pins.ProcessorFields (a.operands u slot pk).layout} (physical : HEq pf fs)
    {dest target time charge : ℕ} (atTarget : dest=target) (atCharge : time=charge)
    {ad installed : AdviceLayout} (advice : ad=installed) (values : Fin o → ℕ)
    (paths : ProfilePaths (withStartup pinGeometry) k pub mac bank initial True time dest values
      (BootResidence (F:=pf) a u slot pk f ad pub mac header initial bank))
    (ret : Returns (withStartup pinGeometry) pub mac bank initial)
    (spelling : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (published : PublishedPin task dir N tile edge port original live a u slot pk dest dataGap f header pf pub mac sub
      pinBank pinRAM ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    {n depth nSites w0 : ℕ} (site : N.Site ↪ Fin nSites)
    (F : Fields nSites task.cube.cables p task.cube.cells depth n w0 σ) (z : σ → Bool)
    (image : Image F (site ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) z dest (readings ret.val.2.2))
    (controls : ∀ j : Fin 37, readings ret.val.2.2
      (controlsBase dest task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)+j.val)=task.controls j.val) :
    ∃ r : Returns (withStartup pinGeometry) pub mac bank initial,
      ProfilePaths (withStartup pinGeometry) k pub mac bank initial True charge target values
        (BootResidence (F:=fs) a u slot pk f installed pub mac header initial bank) ∧
      r.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub ∧
      PublishedPin task dir N tile edge port original live a u slot pk target dataGap f header fs pub mac sub
        pinBank pinRAM r.val.2.1 r.val.2.2 used (traceCost r.val.1) ∧
      Image F (site ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) z target (readings r.val.2.2) ∧
      ∀ j : Fin 37, readings r.val.2.2
        (controlsBase target task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)+j.val)=task.controls j.val := by
  cases eq_of_heq physical
  subst target charge installed
  exact ⟨ret,paths,spelling,published,image,controls⟩

/-- Reindex the emitted packet on its equal physical machine inputs. The chosen return
retains its event trace, final registers, memory, complete image and all controls. -/
theorem published_pin_at_native_inputs {w d p dim k o : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ]
    {bits : Port → ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network dim Port bits)
    (tile : N.Site → Fin task.cube.cells) (edge : N.Edge ↪ Fin task.cube.cables) (port : Port ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : Fin dir.teams × Fin dir.sites ↪ Port)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (pk : ReferencePacket w d)
    (dataGap : ℕ) (f : BroadcastFrame) (header : List Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (initial : Memory w) (bank : Bank w) (sub : Fin k → Bool) (pinBank : Bank w) (pinRAM : Memory w) (used : ℕ)
    {fs pf : Pins.ProcessorFields (a.operands u slot pk).layout} (physical : HEq pf fs)
    {dest target time charge : ℕ} (atTarget : dest=target) (atCharge : time=charge)
    {ad installed : AdviceLayout} (advice : ad=installed) (values : Fin o → ℕ)
    {rawPub : Arg → Word w} {rawMac : TeamOpcode.Macros w 8} {rawBank : Bank w} {rawInitial : Memory w}
    (atPub : rawPub=pub) (atMac : rawMac=mac) (atRegs : rawBank=bank) (atMem : rawInitial=initial)
    (paths : ProfilePaths (withStartup pinGeometry) k rawPub rawMac rawBank rawInitial True time dest values
      (BootResidence (F:=pf) a u slot pk f ad rawPub rawMac header rawInitial rawBank))
    (ret : Returns (withStartup pinGeometry) rawPub rawMac rawBank rawInitial)
    (spelling : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (published : PublishedPin task dir N tile edge port original live a u slot pk dest dataGap f header pf rawPub rawMac sub
      pinBank pinRAM ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    {n depth nSites w0 : ℕ} (site : N.Site ↪ Fin nSites)
    (F : Fields nSites task.cube.cables p task.cube.cells depth n w0 σ) (z : σ → Bool)
    (image : Image F (site ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) z dest (readings ret.val.2.2))
    (controls : ∀ j : Fin 37, readings ret.val.2.2
      (controlsBase dest task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)+j.val)=task.controls j.val) :
    ∃ r : Returns (withStartup pinGeometry) pub mac bank initial,
      ProfilePaths (withStartup pinGeometry) k pub mac bank initial True charge target values
        (BootResidence (F:=fs) a u slot pk f installed pub mac header initial bank) ∧
      r.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub ∧
      PublishedPin task dir N tile edge port original live a u slot pk target dataGap f header fs pub mac sub
        pinBank pinRAM r.val.2.1 r.val.2.2 used (traceCost r.val.1) ∧
      Image F (site ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) z target (readings r.val.2.2) ∧
      ∀ j : Fin 37, readings r.val.2.2
        (controlsBase target task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)+j.val)=task.controls j.val := by
  subst rawPub rawMac rawBank rawInitial
  exact published_pin_at_operands task dir N tile edge port original live a u slot pk dataGap f header pub mac
    initial bank sub pinBank pinRAM used physical atTarget atCharge advice values paths ret spelling published site F z image controls

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenHeaderTransport.lean
section

/-! # Transporting a published profile to its emitted header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots GeometryAdvice
open Packing RoutingOutputs Crossing CellMacro.Generator RoutingISA.CompactMachine

/-- The profile paths and their pin publication survive the identification of the parsed
header with its emitted spelling, on the same hardware, memories and clocks. -/
theorem published_return_at_header {D p w d g o : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edgeID : N.Edge ↪ Fin task.cube.cables} {portID : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {adv : AdviceLayout} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {bank postPin preRegs : Bank w} {initial pinMem prePlace : Memory w} {time dest usedPin profCost : ℕ}
    {words : Fin o → ℕ} {old new : List Bool} (same : old = new)
    (paths : ProfilePaths (withStartup pinGeometry) g pub mac bank initial True time dest words
      (BootResidence (F := fields) a u slot packet f adv pub mac old initial bank))
    (published : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f old fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost) :
    ProfilePaths (withStartup pinGeometry) g pub mac bank initial True time dest words
      (BootResidence (F := fields) a u slot packet f adv pub mac new initial bank) ∧
    PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f new fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost := by
  cases same
  exact ⟨paths, published⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedSlottedReadback.lean
section

/-! # Recovering the native slotted writer on the returned directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local_atom "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

/-- Recover the actual placement, room, and native slotted writer from a
profile's physical publication, even when the candidate stores the common
mathematical placement for its later scheduler. -/
theorem PublishedPin.actual_slotted
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) :
    let mid := epoch.val.2.2
    let pp := Directory.ISA.placement (readings mid) (loc).raw
    let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
    published.val.2.2=Directory.ISA.publish mid a.frame a.next (dir.directory pp lp) ∧
    (loc).Fits w (readings prePlace) ∧ (loc).Image (readings prePlace) dir.entries (readings mid) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub mid a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  obtain ⟨e,p,mid,last,placed,atPub,empty,empty₂,_,written,fit,image,_,_,_,_,⟨writer,_⟩,_⟩ := sources
  have first := SignedPrep.return_eq_of_empty pub mac (show epochPlacement.nativeOnly=true by decide) e epoch empty
  subst epoch
  have second := SignedPrep.return_eq_of_empty pub mac (show Directory.ISA.program.nativeOnly=true by decide) p published empty₂
  subst published
  subst mid
  subst last
  exact ⟨written,fit,image,⟨writer⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedHostCoordinates.lean
section

/-! # Identifying the registered pin state across equal native layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Packing PackedHistoryCircuit TeamContraction JointHeader ProcessorSlots
open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamSite
open CellMacro.Generator

/-- Transfer the original geometry header to the same physical memory in an equal layout. -/
theorem headerAtRegisteredMemory {w frame origin entries : ℕ} {ar br : SignedTaskArena.Layout}
    {mem seen : Memory w}
    (header : RoutingOutputs.Header frame origin ar.cube.cables ar.cube.cells entries (readings mem))
    (same : ar=br) (memory : seen=mem) :
    RoutingOutputs.Header frame origin br.cube.cables br.cube.cells entries (readings seen) := by
  cases same
  exact memory ▸ header

/-- The pin publication belongs to the same returned registers, memory and charged profile. -/
theorem pinAtRegisteredState {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edge : N.Edge ↪ Fin task.cube.cables} {port : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {hdr : List Bool} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {postPin regs rr : Bank w} {pinMem mem seen : Memory w} {used cost consumed charged : ℕ} {br : SignedTaskArena.Layout}
    (pin : PublishedPin task dir N cell edge port original live a u slot packet origin gap f hdr fields pub mac v
      postPin pinMem regs mem used cost)
    (same : task=br) (hr : rr=regs) (hm : seen=mem) (hp : consumed=used) (hc : charged=cost) :
    PublishedPin br dir N
      (cast (congrArg (fun ar : CubeArena.Layout => N.Site → Fin ar.cells) (congrArg SignedTaskArena.Layout.cube same)) cell)
      (cast (congrArg (fun ar : CubeArena.Layout => N.Edge ↪ Fin ar.cables) (congrArg SignedTaskArena.Layout.cube same)) edge)
      port original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem rr seen consumed charged := by
  cases same
  exact hr ▸ hm ▸ hp ▸ hc ▸ pin

open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork

/-- The original placement passes certify both capacity and the actual memory at its return. -/
theorem publishedHostPlacement {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edge : N.Edge ↪ Fin task.cube.cables} {port : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {hdr : List Bool} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {postPin regs : Bank w} {pinMem mem seen middle : Memory w} {used cost : ℕ} {br : SignedTaskArena.Layout}
    (pin : PublishedPin task dir N cell edge port original live a u slot packet origin gap f hdr fields pub mac v
      postPin pinMem regs mem used cost)
    (layout : task=br) (epoch : Returns epochPlacement pub mac postPin pinMem)
    (publication : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (geometry : seen=mem) (middleEq : epoch.val.2.2=middle) :
    (privateLayout a.frame origin br.cube.cables br.cube.cells dir.entries dir.description gap).Fits w (readings seen) ∧
    (privateLayout a.frame origin br.cube.cables br.cube.cells dir.entries dir.description gap).Image
      (readings seen) dir.entries (readings middle) := by
  cases layout
  rw [geometry,←middleEq]
  have run := PublishedPin.actual_slotted task dir N cell edge port original live a u slot packet origin gap f hdr
    fields pub mac v postPin pinMem regs mem used cost pin epoch publication
  exact ⟨run.2.1,run.2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedCanonicalHost.lean
section

/-! # The occupied placement keys and canonical writer on a returned calendar pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open Packing.RoutingOutputs.NativeDemands
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local_atom "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

local_atom "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local_atom "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- The actual pin geometry and the chosen epoch/directory returns give the
semantic placement keys, the native writer using those keys, and the precise
published memory. Only occupied keys are compared. -/
theorem PublishedPin.canonicalSlottedReturn
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac
      v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings prePlace))
    (bounds : dir.DestinationBounds) :
    let mid := epoch.val.2.2
    let old := Directory.ISA.placement (readings mid) (loc).raw
    let resident := Directory.ISA.placement (readings mid) (tabs).livePairs
    (∀ j,dir.keyPlacement old resident j=dir.keyPlacement canonP canonL j) ∧
      published.val.2.2=Directory.ISA.publish mid a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub mid a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original))
        (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  intro mid old resident
  obtain ⟨actual,fit,placed,⟨writer⟩⟩ := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot
    packet origin gap f hdr fields pub mac v postPin pinMem preRegs prePlace usedPin profCost pin epoch published
  have keys := NativeDemands.returned_key_placements N cell edgeID portID dir original live gap width aux ids geom x
    rep cells small a.frame origin (readings prePlace) (readings mid) image placed fit
  have same (j : dir.DestinationKey) : dir.keyPlacement old resident j=dir.keyPlacement canonP canonL j := (keys j).symm
  exact ⟨same,actual.trans (congrArg (Directory.ISA.publish mid a.frame a.next)
    (dir.directory_congr_keys old resident canonP canonL bounds same)),⟨writer.withKeyPlacements same⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

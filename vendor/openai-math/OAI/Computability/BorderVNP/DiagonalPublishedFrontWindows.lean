-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.CubeScatterTransmissionInventory
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/PackedNativeDemandPlacement.lean
section

/-! # Reference bank of a sewn history's delivered words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (width : ∀ j, bits (live j) = dir.block)

local_atom "pp" => privatePair N cell edges ports dir old live gap
local_atom "lp" => livePair N cell edges ports dir old live gap
local_atom "owner" => Sum.elim
  (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin C → Fin C)) (cell ∘ old)
local_atom "index" => numbered (reserveID (C:=C) (suppliedID N cell edges ports))
local_atom "size" => Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap))
  (fun _ : Fin dir.entries => dir.description)

/-- Place the original description and live inputs of the fixed network in
their typed native slots before any profile or writer execution. -/
noncomputable def referenceBank : Directory.BankPlacement dir pp lp _ owner index size where
  key := { toFun := Sum.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))
           inj' := by
             rintro (a|j) (b|k) h
             · exact congrArg Sum.inl (Sum.inr.inj h)
             · cases h
             · cases h
             · exact congrArg Sum.inr (live.injective ((suppliedPort N cell).injective (Sum.inl.inj (Sum.inl.inj h)))) }
  width_eq := by rintro (j|j); exacts [rfl,width j]
  entry := keyPair N cell edges ports dir old live gap

/-- The reference-bank keys are exactly the original metadata ordinal and
the actual supplied-port ordinal used by the native writer. -/
theorem referenceBank_key (j : dir.DestinationKey) :
    (referenceBank N cell edges ports dir old live gap width).key j =
      j.elim Sum.inr (fun z => Sum.inl (Sum.inl (suppliedPort N cell (live z)))) := rfl

/-- Every returned native private placement on this history has the same
physical word key as the reference bank, including at every live input. -/
theorem networkPlacement_key_reference {s d k b w : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ)
    (ids : N.Site ↪ Fin s) (F : Fields s ne np C d k b σ) (x : σ → Bool)
    (net : Represents N cell aux ids edges ports F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (head origin : ℕ) (before after : ℕ → ℕ)
    (pub : Image F (ids ∘ old) (ports ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits w before) (j : dir.DestinationKey) :
    (pub.networkPlacement N cell aux ids edges ports F net code fit dir old live width head origin gap
      before after run room).key j = (referenceBank N cell edges ports dir old live gap width).key j := by
  cases j <;> rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedPlacementKeys.lean
section

/-! # Moving the canonical signed setup to the same physical placement RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing RoutingISA Directory CellAddresses CellAddressCircuit CellAddressPhysical

variable {D C ne np ns d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (width : ∀ j,bits (live j)=dir.block) (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (F : Fields ns ne np C d k b σ) (x : σ → Bool)
    (net : Represents N cell aux ids edges ports F x) (code : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (head origin : ℕ) (before after : ℕ → ℕ)

local_atom "originals" => privatePair N cell edges ports dir old live gap
local_atom "residents" => livePair N cell edges ports dir old live gap
local_atom "tabs" => bases origin ne C dir.entries
local_atom "pr" => privateLayout head origin ne C dir.entries dir.description gap
local_atom "pp" => ISA.placement after (tabs).privatePairs
local_atom "lp" => ISA.placement after (tabs).livePairs

include width net code wireFit in
/-- Every in-range private and live table entry has the same cell and displacement
on the physical placement return as on the canonical network representation. -/
theorem returned_key_placements (img : Image F (ids ∘ old) (ports ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (pr).Image before dir.entries after) (room : (pr).Fits w before) :
    ∀ j,dir.keyPlacement originals residents j=dir.keyPlacement pp lp j := by
  let actual := img.networkPlacement N cell aux ids edges ports F net code wireFit dir old live width
    head origin gap before after run room
  let reference := referenceBank N cell edges ports dir old live gap width
  intro j
  have eqn : actual.key j=reference.key j :=
    networkPlacement_key_reference N cell edges ports dir old live gap width aux ids F x net code wireFit
      head origin before after img run room j
  have value := actual.entry j
  rw [eqn] at value
  exact (reference.entry j).trans value.symm

end Packing.RoutingOutputs.NativeDemands

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Packing Packing.Directory TeamContraction

/-- Reinterpret the emitted writer at another table with the same values at all
real destination keys, retaining its own embedding of supplied words. -/
noncomputable def SlottedWriter.withKeyPlacements {w base : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout}
    {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout} {pub : Arg → Word w} {mem : Memory w}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar D pp lp pins pub mem base cell id width)
    (keys : ∀ k,D.keyPlacement pp lp k=D.keyPlacement pp' lp' k) :
    SlottedWriter ar D pp' lp' pins pub mem base cell id width :=
  writer.commonPlacement ⟨writer.placement.key,writer.placement.width_eq,fun k => (keys k).symm.trans (writer.placement.entry k)⟩
    (fun _ => rfl)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOpeningNativePlacement.lean
section

/-! # Native table addresses for the writer entering the report opener -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Packing RoutingOutputs NativeDemands Crossing CellAddresses CellAddressCircuit

variable {D s p d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {ar : CubeArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (edges : N.Edge ↪ Fin ar.cables) (ports : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (aux : N.Site → ℕ) (ids : N.Site ↪ Fin s) (F : Fields s ar.cables p ar.cells d k b σ)
    (x : σ → Bool) {pins : Pins.Layout} {pub : Arg → Word w} {after : Memory w}
    {base : ℕ} {I : Type*} [Fintype I] {resides : I → Fin ar.cells} {key : I ↪ ℕ} {size : I → ℕ}

local_atom "canonicalPrivate" => privatePair N cell edges ports dir original live gap
local_atom "canonicalLive" => livePair N cell edges ports dir original live gap

/-- The retained writer on the middle memory can use the private and live
placement arrays actually read from that memory. Each address comparison is
restricted to an original entry or a live team/site key. -/
noncomputable def SlottedWriter.onNativePlacement
    (writer : SlottedWriter ar dir canonicalPrivate canonicalLive pins pub after base resides key size)
    (head origin : ℕ) (before : Memory w)
    (net : CellAddressPhysical.Represents N cell aux ids edges ports F x) (codes : ∀ c, (F.cells c).val=c.val)
    (extent : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (liveWidth : ∀ p, bits (live p)=dir.block)
    (image : Image F (ids ∘ original) (ports ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (privateLayout head origin ar.cables ar.cells dir.entries dir.description gap).Image
      (readings before) dir.entries (readings after))
    (fit : (privateLayout head origin ar.cables ar.cells dir.entries dir.description gap).Fits w (readings before)) :
    let raw := (privateLayout head origin ar.cables ar.cells dir.entries dir.description gap).raw
    let table := bases origin ar.cables ar.cells dir.entries
    SlottedWriter ar dir (Directory.ISA.placement (readings after) raw)
      (Directory.ISA.placement (readings after) table.livePairs) pins pub after base resides key size :=
  writer.withKeyPlacements (returned_key_placements N cell edges ports dir original live gap
    liveWidth aux ids F x net codes extent head origin (readings before) (readings after) image placed fit)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteChosenPins.lean
section

/-! # The chosen signed profile supplies the cube boot pins

The real profile path retains its own pin-prepared startup region. Its copied
header, all 81 literal extension words and ordinary packet frame thereby
supply the cube boot on the same returned memory and demand publication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing LocalRow

variable {w d k : ℕ} (start : StartupArena) (u : Fin start.teams) (slot : ℕ) (packet : ReferencePacket w d)
variable {F : Pins.ProcessorFields (start.operands u slot packet).layout} {f : BroadcastFrame} {A : AdviceLayout}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w}
variable {initial profile : Memory w} {g : Fin k → Bool}

/-- The same returning path carries all physical startup operands through its
own signed substitutions and guarded geometry evaluation. -/
theorem BootResidence.profileOperands
    (path : BootResidence (F := F) start u slot packet f A pub mac bits initial bank g profile)
    (base : (pub 0).val = start.frame) (dst : f.dst = start.broadcastBase) (length : bits.length = start.header) :
    ProfileOperands F f A packet pub bits profile := by
  obtain ⟨_,_,saved,_,boot,resident⟩ := path
  obtain ⟨input,fr,_,_⟩ := routeInput_room start u slot packet F
  obtain ⟨inputClear,frameClear,copyClear⟩ := arena_pin_clear start u slot packet
  have prep := (ProfileOperands.from_boot boot).prepared (Pins.extendGuess g)
    (F.header_length ▸ inputClear) (base ▸ frameClear) (dst ▸ length ▸ copyClear)
  have copyRoom : f.dst+bits.length ≤ start.next := by
    rw [dst,length]
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  refine ⟨fun j hj => (resident j (by omega)).trans (prep.input j hj),prep.frame.congr ?_,?_,?_⟩
  · intro i hi
    exact congrArg Fin.val (resident ((pub 0).val+i) (by omega))
  · intro i
    exact (resident _ (by have := i.isLt; omega)).trans (prep.extension i)
  · intro i
    exact (resident _ (by have := i.isLt; omega)).trans (prep.header i)

/-- The true reference packet reaches the subsequent public cube scheduler with
its extension intact and with the copied declaration still at its original
broadcast address. The compact rows use the native private and live placements. -/
theorem BootResidence.publishedPins {origin edges cells gap : ℕ} {placed : Memory w}
    (path : BootResidence (F := F) start u slot packet f A pub mac bits initial bank g profile)
    (base : (pub 0).val = start.frame) (dst : f.dst = start.broadcastBase) (length : bits.length = start.header)
    (D : Directory.Layout) (place : (RoutingOutputs.privateLayout start.frame origin edges cells
      D.entries D.description gap).Image (readings profile) D.entries (readings placed)) (room : start.next ≤ origin) :
    let tables := RoutingOutputs.bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) tables.privatePairs)
      (Directory.ISA.placement (readings placed) tables.livePairs)
    BootPins pub f packet.extension bits (Directory.ISA.publish placed start.frame start.next rows) := by
  intro tables rows
  have pins := BootPins.ofProfile (path.profileOperands start u slot packet base dst length) rfl
  have frame := (routeInput_room start u slot packet F).2.1
  have copied : f.dst+bits.length ≤ start.next := by
    rw [dst,length]
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  have apart : (pub 0).val+9 < f.dst := by
    rw [base,dst]
    unfold StartupArena.broadcastBase StartupArena.dense
    omega
  rw [← base] at place ⊢
  exact pins.placedDirectory origin edges cells D.entries D.description gap start.next rows place
    (by omega) (copied.trans room) (base ▸ frame) copied (Or.inl apart)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublishedInputs.lean
section

/-! # All scheduler input banks on a physically published signed profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs LocalRow

variable {w d : ℕ} (task : SignedTaskArena.Layout) (a : StartupArena) (u : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d)

/-- Updating ordinary operand nine to the seven-word demand stream commutes
with installing the cube's allocator controls. -/
theorem withDemandBase_routeBank (other : Arg → Word w) (next : ℕ) :
    withDemandBase (task.routeBank a.frame other) next = task.routeBank a.frame (withDemandBase other next) := by
  funext j
  by_cases h : j=9
  · subst j
    simp [withDemandBase,SignedTaskArena.Layout.routeBank,SignedTaskArena.Layout.bootOperand,CubeArena.Layout.bootOperand]
  · simp only [withDemandBase,Function.update_of_ne h,SignedTaskArena.Layout.routeBank]

variable {k : ℕ} {f : BroadcastFrame} {advice : AdviceLayout} {mac : TeamOpcode.Macros w 8}
    {bits : List Bool} {bank : Bank w} {initial prof placed : Memory w} {g : Fin k → Bool}

set_option maxHeartbeats 1200000 in
/-- The actual writer's demand-base update and directory publication preserve
the copied pin source, reference packet, raw header and all five table pointers.
The pointer count can be chosen later from the real published descriptors. -/
theorem BootResidence.signedPublishedInputs (other : Arg → Word w) (origin edges cells gap : ℕ)
    (dir : Directory.Layout) (dst : f.dst=a.broadcastBase) (len : bits.length=a.header)
    (room : task.cube.stop<2^w) (reserve : a.next+7*dir.candidates≤origin) :
    let B := a.operands u slot p
    let pub := B.bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin edges cells)
    let pl := privateLayout a.frame origin edges cells dir.entries dir.description gap
    let tabs := bases origin edges cells dir.entries
    let rows := dir.directory (Directory.ISA.placement (readings placed) tabs.privatePairs)
      (Directory.ISA.placement (readings placed) tabs.livePairs)
    let out := Directory.ISA.publish placed a.frame a.next rows
    B.Fits w → ∀ (F : Pins.ProcessorFields B.layout),
    BootResidence (F:=F) a u slot p f advice pub mac bits initial bank g prof →
    pl.Image (readings prof) dir.entries (readings placed) →
    ProfileRouteInputs F f pub (Pins.extendGuess g) out ∧ BootPins pub f p.extension bits out ∧
      F.header.length=(pub 0).val ∧ ∀ count, TablePointers (task.cube.table a.frame count) (readings out) := by
  intro B pub pl tabs rows out fits F path img
  have base : (pub 0).val=a.frame := B.frameBase_word _ fits
  refine ⟨path.demandInputs a u slot p base dir img reserve,
    path.publishedPins a u slot p base dst len dir img ((Nat.le_add_right ..).trans reserve),
    (routeInput_room a u slot p F).1.trans base.symm,?_⟩
  have same : pub = B.bank (core (task.routeBank a.frame (withDemandBase other a.next)) origin edges cells) :=
    congrArg (fun reg => B.bank (core reg origin edges cells)) (withDemandBase_routeBank task a other a.next)
  rw [same] at path
  intro count
  exact path.demandPointers task a u slot p count (withDemandBase other a.next) origin edges cells room fits img
    ((Nat.le_add_right ..).trans reserve) rows

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockFiniteIncidence.lean
section

/-! # Endpoint widths in the finite field processor's actual routing scan

The native scan consumes even a co-located row. A data row can be charged to
its sender's literal allocation or its receiving group. Each shared row can be
charged to the owning group of an incident symbol.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.RouteRecords Transmission TeamContraction Finset Packing.Directory
open private atOrdinal from OAI.Computability.BorderVNP.CubeScatterTransmissionInventory

/-- Number of data or shared bits processed by a team in one scheduled row. -/
def endpointWidth (r : TableRow) (team : ℕ) := if r.first=team ∨ r.second=team then r.width else 0

set_option maxHeartbeats 900000 in
theorem endpointWidths_le {n q R : ℕ} (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration n q) (group : Fin q → Fin (R+1)) (recv : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell=group (recv i)) (u : Fin (R+1)) :
    (∑ i ∈ range (data.length+q.choose 2), endpointWidth (combinedRow data owner blocks K h D group i) u.val) ≤
      (data.map (fun r => if r.team=u.val then r.width else 0)).sum +
      ∑ x : Fin q, if group x=u then SharedRows.incident blocks K h D x+
        (∑ j : Fin data.length, if recv j=x then data[j.val].width else 0) else 0 := by
  let sent (j : Fin data.length) := if data[j.val].team=u.val then data[j.val].width else 0
  let received (j : Fin data.length) (x : Fin q) := if group x=u ∧ recv j=x then data[j.val].width else 0
  let shared (p : Symbols q) (x : Fin q) := if group x=u ∧ (x=p.val.1 ∨ x=p.val.2) then SharedRows.reserved blocks K h D p else 0
  have d (j : Fin data.length) : endpointWidth (dataRow owner data[j.val]) u.val ≤ sent j + ∑ x, received j x := by
    by_cases outgoing : data[j.val].team=u.val
    · simp [endpointWidth,dataRow,sent,outgoing]
    · by_cases incoming : group (recv j)=u
      · have here := single_le_sum (f:=received j) (fun _ _ => Nat.zero_le _) (mem_univ (recv j))
        simpa only [endpointWidth,dataRow,matchOwner,incoming,or_true,ite_true,sent,ite_eq_right outgoing,
          Nat.zero_add,received,true_and] using here
      · simp [endpointWidth,dataRow,matchOwner,Fin.val_inj,outgoing,incoming]
  have sh (p : Symbols q) : endpointWidth (sharedRow blocks K h D group p) u.val ≤ ∑ x, shared p x := by
    by_cases first : group p.val.1=u
    · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.1)
      simpa [endpointWidth,sharedRow,first,shared] using here
    · by_cases second : group p.val.2=u
      · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.2)
        simpa [endpointWidth,sharedRow,second,shared] using here
      · simp [endpointWidth,sharedRow,Fin.val_inj,first,second]
  let f (e : Fin data.length ⊕ Symbols q) := endpointWidth (e.elim (fun j => dataRow owner data[j.val]) (sharedRow blocks K h D group)) u.val
  have sends : (∑ j, sent j)=(data.map (fun r => if r.team=u.val then r.width else 0)).sum := by
    conv_rhs => rw [←List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans (sum_congr rfl (fun e _ =>
      congrArg (fun r => endpointWidth r u.val) (atOrdinal ..)))
    _ = _ := Fintype.sum_sum_type f
    _ ≤ (∑ j, (sent j+∑ x, received j x))+(∑ p, ∑ x, shared p x) :=
      Nat.add_le_add (sum_le_sum (fun j _ => d j)) (sum_le_sum (fun p _ => sh p))
    _ = _ := by
      rw [sum_add_distrib,sends,sum_comm (f:=received),sum_comm (f:=shared),Nat.add_assoc,←sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases own : group x=u <;> simp [shared,received,own,SharedRows.incident,Nat.add_comm]

/-- The genuine public routing table fits this team's outgoing literal quota
plus the shared and incoming volume allowed by the physical group budget. -/
theorem scheduled_endpointWidths {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
    (schedule : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width=width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell=group (label (recv (order j)) D.1))
    (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val)=(group x).val)
    (procs : 0<dir.processors) (fields : 0<dir.fields) (block : 0<dir.block) (X : ℕ) (u : Fin (teams.r+1))
    (cap : TeamNative.unscale (assigned (teams.totals+u.val)) ≤ (X:ℚ)/256) :
    let data := dir.directory pp lp
    (∑ i ∈ range (data.length+l.groups.choose 2), endpointWidth (combinedRow data owner blocks K h D group i) u.val) ≤
      (dir.fields+1)*(dir.processors*dir.literal)+X/256 := by
  intro data
  apply (endpointWidths_le data owner blocks K h D group (fun j => label (recv (order j)) D.1) cells u).trans
  apply Nat.add_le_add (dir.populated_outgoing pp lp u.val procs fields block)
  simp_rw [incoming_compact data order label recv width sizes D.1]
  exact charge_le_teamLimit schedule image group owners u X cap

/-- Read back both endpoint numbers and the width of each row from the
concrete scheduler postimage passed to the finite transmission loop. -/
theorem returned_endpointWidths {R r lit k link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r lit k link inner n Edge} {pin : Fin k → Bool} {ext : Exterior R r link → Bool}
    {L : Routing.WireLayout (R+1) r link} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {origin stride : ℕ} {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins) (u : Fin (R+1)) :
    (∑ i ∈ range f.table.count, ((H u).rows i).incident (H u).team)=
      ∑ i ∈ range f.table.count, endpointWidth (f.row i) u.val := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨_,ha,hb,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) (mem_range.mp hi)
  rw [←f.ranges u] at ha hb width
  simp only [Range.incident,endpointWidth,←Fin.val_inj,(f.bank u).team,ha,hb,width,eq_comm]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockFinitePrefix.lean
section

/-! # The finite field processor's physical clock before the private suffix

The eleven group-schedule fragments use the frame left by the delivery
publication. The subsequent transmission loop charges each incident row,
including local ones, and the two-hop validators use the rounded link capacity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical LocalRow Transmission TeamScales Filter Finset
open private groups_deterministic from OAI.Computability.BorderVNP.FragmentDirectoryInputArena

/-- The precise clock returned by the real pinned schedule on a candidate declaration. -/
def rawScheduleTicks (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ) :=
  ((labelPrefixCost frame before+publicBootCost a saved)+(minimumCost a.n+
    (GroupWeights.ticks (weightLayout a frame index)+TeamNative.assignmentTicks (teamLayout a R)+
      (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame+writerTicks dataCount a.header.d

/-- The actual decoded cell count, number of product labels, populated demands,
and header coordinate count identify each native loop with its calibrated charge. -/
theorem rawScheduleTicks_eq (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ)
    (cells : before (frame+11)=a.cells) (labels : before (frame+56)=a.alphabet) (rows : before (frame+9)=dataCount)
    (axes : a.header.a=a.n+1) :
    let l := LabelIndex.layout frame before
    rawScheduleTicks a frame saved index R dataCount before =
      descriptorTicks l before (l.labels-1) (a.n+1) (weightLayout a frame index) (teamLayout a R)+
      declarationTicks (a.header.decoder saved) a.n (Tally.selectorWidth a.n a.K a.h) := by
  intro l
  have c : l.cells=a.cells := cells
  have z : l.labels=a.alphabet := labels
  have d : l.deliveryCount=dataCount := rows
  change l.labels=a.header.d^(a.n+1) at z
  simp only [rawScheduleTicks,labelPrefixCost,publicBootCost,minimumCost,directoryTicks,writerTicks,
    descriptorTicks,declarationTicks,GroupWeights.checkedTicks,teamLayout,CubeHeaderInstall.Inputs.cost,
    CubeHeaderInstall.Inputs.decoder,CubeArena.Layout.pairWriter,PairDirectory.Layout.count,PairDirectory.Layout.Z]
  change _=LabelIndex.directoryTicks l (l.labels-1) before+_+_+_+_+(CellBanks.setup.slots+l.cells*15+1)+
    (30+(l.labels*l.labels)*(24+27*(a.n+1)))+(DataWriter.setup.slots+l.deliveryCount*(DataWriter.step.slots+1)+5)+
    SharedRows.budget a.header.d+_
  rw [c,d,z,axes]
  simp only [l,HeaderDecode.cost]
  ring

/-- The schedule run used in the finite return fiber is charged by the same
physical allowance on every returning path from these published words. -/
theorem rawSchedule_return {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration a.n a.header.d} {group : Fin a.header.d → Fin (R+1)} {pins : Pins.Layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} {pass : Prop} (saved index : ℕ)
    (clocked : PublicSchedule a D pp lp owner decl group pins pub mac s m
      (rawScheduleTicks a (pub 0).val saved index R (D.directory pp lp).length (readings m)) pass)
    (cells : readings m ((pub 0).val+11)=a.cells) (labels : readings m ((pub 0).val+56)=a.alphabet)
    (rows : readings m ((pub 0).val+9)=(D.directory pp lp).length) (axes : a.header.a=a.n+1)
    (z : Returns (scheduleGroups a.n (Tally.selectorWidth a.n a.K a.h)) pub mac s m) :
    let l := LabelIndex.layout (pub 0).val (readings m)
    traceCost z.val.1 ≤ descriptorTicks l (readings m) (l.labels-1) (a.n+1) (weightLayout a (pub 0).val index) (teamLayout a R)+
      declarationTicks (a.header.decoder saved) a.n (Tally.selectorWidth a.n a.K a.h) := by
  obtain ⟨_,_,_,history,_,charge⟩ := clocked.1 (clocked.2 z.property).1
  rw [(z.property.unique_of_deterministic (groups_deterministic ..) history.runs).1]
  exact charge.trans_eq (rawScheduleTicks_eq a _ _ _ _ _ _ cells labels rows axes)

/-- Bound the actual route setup and full endpoint transmission allowance.
Nonlocal traffic is bounded by the same scheduled source table used for
the real local and remote transmission bits. -/
theorem finiteRouteTicks_le {w base n : ℕ} {ξ : ℝ} (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    (actual : ℕ → Range w) (self : Word w) (u : Fin l.teams) (fit : f.Fits w base) (same : f.teams=l.teams)
    (link : f.link=TeamScales.link ξ f.teams n) (labels : ∀ i<l.count, (row i).first<l.teams ∧ (row i).second<l.teams)
    (sent : ℕ) (outgoing : 256*sent ≤ exterior ξ f.processors n)
    (endpoints : ∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤ sent+exterior ξ f.processors n/256)
    (readback : (∑ i ∈ range l.count, (actual i).incident self) = ∑ i ∈ range l.count, endpointWidth (row i) u.val) :
    routeSetupBudget l row f+256*(1+l.count+∑ i ∈ range l.count, (actual i).incident self) ≤
      2048*(exterior ξ f.processors n+(l.teams+1)^3+l.count+1) := by
  let X := exterior ξ f.processors n
  have demand (v : Fin l.teams) : ∑ j, Routing.demand (l.widthMatrix row) v j ≤ X/64 := by
    rw [l.demand_sum_eq row labels]
    have le : (∑ i ∈ range l.count, (row i).exteriorWidth v.val) ≤ ∑ i ∈ range l.count, endpointWidth (row i) v.val := by
      apply sum_le_sum
      intro i _
      unfold TableRow.exteriorWidth endpointWidth
      split_ifs <;> omega
    have cap := le.trans (endpoints v)
    dsimp only [X]
    omega
  have checked := routingCheckTicks_le f l row fit same ξ n link demand
  have setup : routeSetupBudget l row f ≤ routingCheckTicks f l row := by unfold routeSetupBudget routingCheckTicks; omega
  have real := endpoints u
  rw [readback]
  omega

/-- Measured startup, geometry, publication and the native schedule/route leave
at least half the original integer clock for the private field computation. -/
theorem finitePrefix_remaining {front publication schedule route ticks : ℕ}
    (startup : 4*front ≤ ticks) (published : 8*publication ≤ ticks) (routed : 8*(schedule+route) ≤ ticks) :
    schedule+route ≤ ticks-(front+publication) ∧
      ticks/2 ≤ (ticks-(front+publication))-(schedule+route) := by omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointRouteCore.lean
section

/-! # Actual core charge from the endpoint counts of the physically written route table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset
open scoped BigOperators

/-- On a real native scheduler image, charge the actual active role (including a
co-located row) using the two physical endpoints read at that row. The source bound
uses the sent original bits and the per-team receiving and shared reservation. -/
theorem eventually_core_of_scheduled_endpoints {α ξ : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in atTop, ∀ {w : ℕ} (base count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
      (orig : ℕ → ℕ) (m : Memory w) (self : Word w) (u : Fin l.teams),
      l.Image row orig (readings m) → l.Allocated w → l.recordsMatch row orig →
      (∀ i < l.count, (row i).first<l.teams ∧ (row i).second<l.teams) →
      self.val=u.val → f.Fits w base → f.teams=l.teams → f.link=TeamScales.link ξ f.teams n →
      f.literal ≤ literal α n → w≤count → count≤f.processors →
      (∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤
        3*f.processors*literal α n+exterior ξ f.processors n/256) →
      coreTicks count f l row (tableRange l m) self ≤ 2048*(exterior ξ f.processors n+(l.teams+1)^3+l.count+f.processors+1) := by
  filter_upwards [TeamScales.eventually_literals_le gap 768] with n small
  intro w base count f l row orig m self u image al initial labels same fit teams link lit wc cr ends
  let X := exterior ξ f.processors n
  let actual := tableRange l m
  have send : 768*f.processors*literal α n ≤ X := by simpa only [Nat.mul_assoc] using small f.processors
  have traffic (v : Fin l.teams) : ∑ j, Routing.demand (l.widthMatrix row) v j ≤ X/64 := by
    rw [l.demand_sum_eq row labels]
    have cut : (∑ i ∈ range l.count, (row i).exteriorWidth v.val) ≤ ∑ i ∈ range l.count, endpointWidth (row i) v.val := by
      apply sum_le_sum
      intro i _
      unfold TableRow.exteriorWidth endpointWidth
      split_ifs <;> omega
    have cap := ends v
    change _ ≤ 3*f.processors*literal α n+X/256 at cap
    rw [show 768*f.processors*literal α n = 256*(3*f.processors*literal α n) by ring] at send
    omega
  have cost : (∑ i ∈ range l.count, (actual i).teamCost self) ≤ 107*∑ i ∈ range l.count, endpointWidth (row i) u.val := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨_,first,second,wd,_⟩ := tableRange_fields image al initial (mem_range.mp hi)
    have charge := (actual i).teamCost_le_roleBits self
    simpa only [actual,←Fin.val_inj,same,first,second,wd,endpointWidth,eq_comm] using charge
  have router := routingCheckTicks_le f l row fit teams ξ n link traffic
  have recv := ends u
  change _ ≤ 3*f.processors*literal α n+X/256 at recv
  have initialWork : 17*(f.processors*f.literal) ≤ 17*(f.processors*literal α n) :=
    Nat.mul_le_mul_left 17 (Nat.mul_le_mul_left _ lit)
  have sumCap : 256*(3*f.processors*literal α n) ≤ X := by
    rw [←show 768*f.processors*literal α n = 256*(3*f.processors*literal α n) by ring]
    exact send
  rw [Nat.mul_assoc] at send sumCap recv
  change routingCheckTicks f l row ≤ 768*(X+(l.teams+1)^3+l.count+1) at router
  unfold coreTicks jointBudget
  change 126+(41+count*10+1)+(19+8*81*(w+1)+8)+2+(44+17*(f.processors*f.literal)+1)+
    routingCheckTicks f l row+(19+24*l.count+(∑ i ∈ range l.count, (actual i).teamCost self)+1) ≤
      2048*(X+(l.teams+1)^3+l.count+f.processors+1)
  omega

end RoutingISA.Evaluator.ScheduleClock

namespace Cube.RouteRecords

open VPVNP.BurstRAM Physical RoutingISA RoutingISA.Evaluator.ScheduleClock TeamScales Finset

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig : ℕ → ℕ}
    {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- A true returning team-budget guard bounds the data and shared work of the native
route on every participating team, including rows whose endpoints coincide. -/
theorem clock_endpoints_of_budget {n w : ℕ} {α ξ : ℝ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (sched : GroupWeights.ScheduleResult l teams orig (readings m))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width=width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell=group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, readings m (teams.owners+x.val)=(group x).val)
    (procs : 0<dir.processors) (fields : 0<dir.fields) (two : dir.fields≤2) (block : 0<dir.block)
    (lit : dir.literal ≤ literal α n) :
    let X := exterior ξ dir.processors n
    let budget : TeamBudget.Layout := ⟨teams.r+1,X,teams.totals⟩
    budget.Fields (readings pub 0) (readings m) → budget.Fits (readings pub 0) w →
    ∀ {es z mt}, Runs pub mac TeamBudget.check bank m es z mt →
    ∀ u : Fin (teams.r+1),
      (∑ i ∈ range ((dir.directory pp lp).length+l.groups.choose 2),
        endpointWidth (combinedRow (dir.directory pp lp) owner blocks K h decl group i) u.val) ≤
        3*dir.processors*literal α n+X/256 := by
  intro X budget loaded fit es z mt run u
  have cap := HostScatter.teamCap_of_budget_run pub mac budget bank m loaded fit run u
  have bounds := scheduled_endpointWidths sched image dir pp lp order sizes owner group cells owners procs fields block X u cap
  have out : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*dir.processors*literal α n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ lit)
  exact bounds.trans (Nat.add_le_add_right out _)

end Cube.RouteRecords

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Filter Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

/-- On the actual jointly prepared exterior, the scheduler's returned RAM has the
literal team at frame zero. This supplies the time bound on the same image used to
realize the native routing trace. -/
theorem SharedRoutePrepared.eventually_core {α ξ : ℝ} (gap : ξ < α/3) :
    ∀ᶠ length : ℕ in atTop, ∀ (_ready : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before
      dst ib hb sb guess) (u : Fin (R+1)) (count : ℕ) (mt : Memory w),
      tab.Image row (readings (before u)) (readings mt) → link=TeamScales.link ξ (R+1) length →
      G.program.length+t ≤ literal α length → w≤count → count≤r →
      (∀ v : Fin (R+1), (∑ i ∈ range tab.count, endpointWidth (row i) v.val) ≤
        3*r*literal α length+exterior ξ r length/256) →
      coreTicks count (G.transferFrame u L.header (dst u)) tab row (tableRange tab mt) (directoryFrame (pub u) mt 0) ≤
        2048*(exterior ξ r length+(R+1+1)^3+tab.count+r+1) := by
  filter_upwards [eventually_core_of_scheduled_endpoints gap] with length fit
  intro ready u count mt image linkEq lit wc cr load
  let frame := G.transferFrame u L.header (dst u)
  let team : Fin tab.teams := Fin.cast ready.teams u
  have state := image.broadcast_of_ordered ready.ordered (ready.base u) (ready.frame u)
  have teamNum : (directoryFrame (pub u) mt 0).val=team.val := by
    simpa [directoryFrame,frameField,team,readings,Wiring.transferFrame] using state.1
  have bounds := fit (pub u 0).val count frame tab row (readings (before u)) mt (directoryFrame (pub u) mt 0) team
    image ready.allocated (ready.records u) (fun i hi => (ready.rowFit.labels i hi).2) teamNum
    (ready.fit u) ready.teams linkEq lit wc cr (fun v => load (Fin.cast ready.teams.symm v))
  simpa only [frame,Wiring.transferFrame,←ready.teams] using bounds

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedJointClock.lean
section

/-! # Measuring the profile and route of one actual supported signed prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset

/-- The route estimate at one length, uniform over all choices of the actual
row range, width, packet, mutable memory and team at that length. -/
def CoreAt (α ξ : ℝ) (n : ℕ) : Prop :=
  ∀ {w : ℕ} (base count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
      (orig : ℕ → ℕ) (m : Memory w) (self : Word w) (u : Fin l.teams),
      l.Image row orig (readings m) → l.Allocated w → l.recordsMatch row orig →
      (∀ i < l.count, (row i).first<l.teams ∧ (row i).second<l.teams) →
      self.val=u.val → f.Fits w base → (f).teams=l.teams → f.link=TeamScales.link ξ (f).teams n →
      (f).literal ≤ literal α n → w≤count → count≤(f).processors →
      (∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤
        3*(f).processors*literal α n+exterior ξ (f).processors n/256) →
      coreTicks count f l row (tableRange l m) self ≤ 2048*(exterior ξ (f).processors n+(l.teams+1)^3+l.count+(f).processors+1)

/-- The cutoff for the route estimate is chosen before all physical inputs. -/
theorem eventually_core_at {α ξ : ℝ} (gap : ξ < α/3) : ∀ᶠ n in atTop, CoreAt α ξ n :=
  eventually_core_of_scheduled_endpoints gap

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical
open private groups_deterministic from OAI.Computability.BorderVNP.FragmentDirectoryInputArena

/-- The actual eleven-stage writer and its measured charge pay for every group
schedule from these same published words. -/
theorem ReturnedWriters.publicSchedule {n R w : ℕ} {ar : CubeArena.Layout} {dir : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {pins : Pins.Layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    {es : List (TeamRAM.Event w)}
    {W : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac s m es t mt}
    (returned : ReturnedWriters ar dir pp lp owner decl group pins W) (cost : traceCost es≤n) :
    PublicSchedule ar dir pp lp owner decl group pins pub mac s m n True := by
  refine ⟨fun _ => ⟨es,t,mt,W,returned,cost⟩,?_⟩
  intro tr z memory run
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (groups_deterministic ..) W.runs
  exact ⟨True.intro,W,returned⟩

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

/-- Apply the uniform length estimate to the very team, row memory and physical
wire layout that actually returned on this instance. -/
theorem SharedRoutePrepared.core_at {α ξ : ℝ} {length : ℕ} (bound : CoreAt α ξ length)
    (ready : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (u : Fin (R+1)) (count : ℕ) (mt : Memory w) (image : tab.Image row (readings (before u)) (readings mt))
    (linkEq : link=TeamScales.link ξ (R+1) length) (lit : G.program.length+t ≤ literal α length)
    (wc : w≤count) (cr : count≤r) (load : ∀ v : Fin (R+1), (∑ i ∈ range tab.count, endpointWidth (row i) v.val) ≤
      3*r*literal α length+exterior ξ r length/256) :
    coreTicks count (G.transferFrame u L.header (dst u)) tab row (tableRange tab mt) (directoryFrame (pub u) mt 0) ≤
      2048*(exterior ξ r length+(R+1+1)^3+tab.count+r+1) := by
  let frame := G.transferFrame u L.header (dst u)
  let team : Fin tab.teams := Fin.cast ready.teams u
  have state := image.broadcast_of_ordered ready.ordered (ready.base u) (ready.frame u)
  have teamNum : (directoryFrame (pub u) mt 0).val=team.val := by
    simpa [directoryFrame,frameField,team,readings,Wiring.transferFrame] using state.1
  have bounds := bound (pub u 0).val count frame tab row (readings (before u)) mt (directoryFrame (pub u) mt 0) team
    image ready.allocated (ready.records u) (fun i hi => (ready.rowFit.labels i hi).2) teamNum
    (ready.fit u) ready.teams linkEq lit wc cr (fun v => load (Fin.cast ready.teams.symm v))
  simpa only [frame,Wiring.transferFrame,←ready.teams] using bounds


end TeamContraction

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing PackedHistoryCircuit TeamScales Packing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Finset
open RoutingISA.CompactMachine CellMacro.Generator
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {args : Fin (R+1) → UnitAddresses} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {ar : CubeArena.Layout} (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))
    (u : Fin (R+1))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
local_atom "pins" => (B u).pins
local_atom "mac" => install SparseExterior.driver n (B u).start.routines
local_atom "f" => G.transferFrame u (args u).header (args u).dst
local_atom "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase

/-- Charge the actual chosen prefix, including its original pin substitution,
published demand array and group schedule, and the working route table produced
on this very exterior. Every private report later rejected by a tally check is
still covered by the same two length-only windows. -/
theorem early_on_joint_prefix {α ξ : ℝ} (bound : CoreAt α ξ n)
    {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {guess : Fin (R+1) → ℕ → Bool}
    (ready : SharedRoutePrepared G pin ext wire dir pp lp owner origin stride tab row pub
      (fun v => (vst(v)).profile.val.2.2) (fun v => (args v).dst) (fun v => (args v).ibase)
      (fun v => (args v).hbase) (fun v => (args v).starbase) guess)
    (profile : (Fin (B u).start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry)
      (pub u) mac (reg u) (processorMemory F w))
    (spelling : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices=List.ofFn b)
    (geometry count sites : ℕ)
    (paid : traceCost (profile (a u).1).val.1 ≤ jointBudget count w+(f).readTicks+2+
      (pinSetup.slots+17*((f).processors*(f).literal)+1)+geometry)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) mac
      (profile (a u).1).val.2.1 (profile (a u).1).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks dir.entries (R+1) sites)
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {pass : Prop}
    (scheduled : ℕ) (layout : Pins.Layout)
    (clocked : PublicSchedule ar dir pp lp owner decl group layout (pub u) mac directory.val.2.1 directory.val.2.2
      scheduled pass)
    (header : (args u).header=wire.header) (teamNum : (f).teams=tab.teams)
    (linkEq : link=TeamScales.link ξ (R+1) n) (lit : G.program.length+t ≤ literal α n)
    (wc : w≤count) (countFit : count≤r)
    (load : ∀ v : Fin (R+1), (∑ i ∈ range tab.count, endpointWidth (row i) v.val) ≤
      3*r*literal α n+exterior ξ r n/256)
    (budget : PhaseCharges)
    (coreRoom : 2048*(exterior ξ r n+(R+1+1)^3+tab.count+r+1) ≤ budget.core)
    (beforeRoom : geometry+beforeDirectory (R+1) sites dir.entries+
      scheduled ≤ budget.before) :
    (B u).used+traceCost (pins (a u).1).val.1+traceCost (vst(u)).profile.val.1+traceCost (vst(u)).routing.val.1 ≤
      budget.core+budget.before := by
  have boot := (B u).boot
  rw [siteLibrary_installed SparseExterior.driver n] at boot
  have front := profile_route_visit_charge f boot (B u).stable (B u).positive pins (fun b => ((B u).outputs b).1)
    profile spelling (a u).1 geometry count (R+1) sites ar dir layout _ paid directory scan clocked
    (vst(u)).profile (vst(u)).routing tab row ready.allocated ready.ordered ready.rowFit (ready.base u) (ready.fields u)
    (ready.records u) (header ▸ ready.frame u) (header ▸ ready.fit u) teamNum
    (fun i j => header ▸ ready.capacity u i j) (ready.written u).route
  obtain ⟨mt,image,time⟩ := front
  have core := ready.core_at bound u count mt image linkEq lit wc countFit load
  rw [header] at time
  exact time.trans (Nat.add_le_add (core.trans coreRoom) beforeRoom)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedPrefixEarly.lean
section

/-! # The measured early clock on the inverse of an issued joint prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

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

local_atom "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local_atom "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local_atom "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local_atom "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

local notation3 (prettyPrint := false) "frontCost(" x "," a "," u ")" =>
  let team := B x
  let v := PinStart.visits id (fun i => (team i).start) (a u)
  (team u).used+traceCost ((team u).pins (a u).1).val.1+
    traceCost v.profile.val.1+traceCost v.routing.val.1

/-- Restoring an issued prefix gives its own decoded history and header. Transport a
measured front bound onto that tuple before any later private postcondition. -/
theorem routedBareTuple.prefixEarly {cost : PhaseCharges}
    (measured : ∀ (h : Hist) (p : Fields) (x : {e // PositiveExterior G args pin w e}),
      (∀ c, JointHeader.observed L x.val c=p.bits) → code h=p.profile →
      ∀ (a : PinStart.JointPrefix id (fun i => (B x i).start)) (u : Fin (R+1)), frontCost(x,a,u)≤cost.core+cost.before) :
    ∀ f : Issued, let z := routedBareTuple routed f
      ∀ u : Fin (R+1), frontCost(z.1,z.2,u)≤cost.core+cost.before := by
  intro f z u
  exact measured f.2.1 (issuedHeader routed f) z.1 (routedBareTuple.observed routed f) rfl z.2 u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedEndpointWidths.lean
section

/-! # Actual source and receiver incidence of the admitted signed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open RoutingISA RoutingISA.Evaluator.ScheduleClock RouteRecords TeamScales Finset
open private loads_owned from OAI.Computability.BorderVNP.CubeScatterPaddingLayout

/-- The shared and received portions of every symbol fit the true native
load of its first-minimum team on any admitted declaration. -/
theorem declarationCapacity.incident_cap {n d R X blocks b K h : ℕ} {A Cell : Type*} [Fintype A]
    {decl : LengthDeclaration n d} {label : Cell → Label (n+1) d} {recv : A → Cell} {size : A → ℕ}
    (admitted : declarationCapacity R X blocks b K h decl label recv size) (u : Fin (R+1)) :
    let weight := declarationWeight blocks b K h decl label recv size
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    (∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤ X/256 := by
  intro weight group
  have loaded := admitted.1 u
  change TeamNative.loads R weight d u ≤ 1000000*X/256 at loaded
  rw [loads_owned,←Fin.sum_univ_eq_sum_range] at loaded
  have share : 1000000*(∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤
      (∑ x : Fin d, if group x=u then weight x.val else 0) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hit : group x=u
    · simp only [hit,ite_true,weight,declarationWeight,dite_eq_left x.isLt,GroupWeights.incidentWidth_eq_strict,
        TeamNative.scaledWeight]
      exact Nat.le_add_right _ _
    · simp [hit]
  have bound := share.trans loaded
  omega

/-- The published seven-word directory supplies the actual width and host of
each receiver. Its data and shared rows obey the incidence bound on every team,
including when both endpoints of a row are local. -/
theorem declarationCapacity.row_endpoints {n d R X blocks b K h cells : ℕ} {decl : LengthDeclaration n d}
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (label : Fin cells → Label (n+1) d)
    (recv : Fin (dir.directory pp lp).length → Fin cells)
    (hosts : ∀ i, (recv i).val=(dir.directory pp lp)[i.val].cell)
    (admitted : declarationCapacity R X blocks b K h decl label recv (fun i => (dir.directory pp lp)[i.val].width))
    (processors : 0<dir.processors) (fields : 0<dir.fields) (two : dir.fields≤2) (block : 0<dir.block)
    (u : Fin (R+1)) :
    let data := dir.directory pp lp
    let weight := declarationWeight blocks b K h decl label recv (fun i => data[i.val].width)
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    let owner := fun c : ℕ => if e : c<cells then group (label ⟨c,e⟩ decl.1) else 0
    let row := combinedRow data owner blocks K h decl group
    (∑ i ∈ range (data.length+d.choose 2), endpointWidth (row i) u.val) ≤
      3*dir.processors*dir.literal+X/256 := by
  intro data weight group owner row
  have same (i : Fin data.length) : owner data[i.val].cell=group (label (recv i) decl.1) := by
    rw [←hosts i]
    exact dite_eq_left (recv i).isLt
  have full := endpointWidths_le data owner blocks K h decl group (fun i => label (recv i) decl.1) same u
  have sent := dir.populated_outgoing pp lp u.val processors fields block
  have factor : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*dir.processors*dir.literal := by
    rw [Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by omega)
  exact full.trans (Nat.add_le_add (sent.trans factor) (admitted.incident_cap u))

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedWriterReceipt.lean
section

/-! # The physical return attached to a chosen signed header and pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow
open private loads_congr from OAI.Computability.BorderVNP.CubeScatterPaddingLayout
open scoped Classical

/-- One actual signed-prefix execution, including the measured label pass inside the schedule and the
complete writer at this team's own memory. The owners used by its directory are common on live cells. -/
structure HeaderWriterReceipt (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    {R w : ℕ} (representative : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (pins : Pins.Layout) (f : BroadcastFrame)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (mem : Memory w) where
  /-- The actual label-index and interval pass before the group scheduler. -/
  labeling : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem
  labelCost : traceCost labeling.val.1 ≤ labelPrefixCost (pub 0).val (readings mem)
  kept : ∀ j < ar.publicBase,readings labeling.val.2.2 j=readings mem j
  groups : ∀ j : Fin ar.header.d,TeamNative.owner R
    ((weightLayout ar (pub 0).val decl.1.val).weight (powerHeaderImage ar f.dst (readings labeling.val.2.2))) j.val=group j
  owners : ∀ c : Fin ar.cells,ar.receivingOwner (pub 0).val decl.1 R
    (powerHeaderImage ar f.dst (readings labeling.val.2.2)) c.val=representative c.val
  /-- The events of the entire native eleven-stage writer. -/
  events : List (TeamRAM.Event w)
  /-- Registers after the last shared-row writer. -/
  endReg : Bank w
  /-- The physical output RAM at that return. -/
  out : Memory w
  /-- The ordered decomposition of these events into the actual writer stages. -/
  history : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg mem events endReg out
  done : ReturnedWriters ar D pp lp representative decl group pins history
  cost : traceCost events ≤ ScheduleClock.rawScheduleTicks ar (pub 0).val f.dst decl.1.val R (D.directory pp lp).length
    (readings mem)

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local_atom "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local_atom "dir" => LabelIndex.layout (pub 0).val (readings ram)
local_atom "ix" => readCode (ar.n+1) word.1
local_atom "axis" => Fin.ofNat (ar.n+1) ix
local_atom "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local_atom "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd
local_atom "wl" => weightLayout ar (pub 0).val ix
local_atom "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)
local_atom "labelTicks" => labelPrefixCost (pub 0).val (readings ram)
local_atom "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local_atom "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local_atom "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local_atom "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 1500000 in
/-- Execute the common broadcast on the true directory-published memory and retain the returned writer. -/
noncomputable def geometricHeaderReceipt {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k)
    (published : Memory w) (after : published=ram) :
    HeaderWriterReceipt ar D pp' lp' owner decl group pins f pub mac reg published := Classical.choice <| by
  subst published
  obtain ⟨ev,lb,selected,run,cost,kept,groups,owners,log,r,mt,W,done,paid⟩ :=
    geometric_header_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room
      N cell recv size placed valid allowed ref same
  have ixEq : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  exact ⟨{ labeling := ⟨(ev,lb,selected),run⟩
           labelCost := cost
           kept := kept
           groups := by simpa only [ixEq] using groups
           owners := owners
           events := log
           endReg := r
           out := mt
           history := W
           done := done
           cost := by simpa only [ScheduleClock.rawScheduleTicks,ixEq] using paid }⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalWriterProfileClock.lean
section

/-! # The two front windows of a team's paid writer on its calibrated route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical TeamContraction ScheduleClock

/-- Use the paid writer at the paired placement/directory scan's own
registers and RAM, including the four native words in its clock. -/
theorem HeaderWriterReceipt.scheduleAt
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {R w : ℕ}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {pins : Pins.Layout} {f : BroadcastFrame} {pub : Arg → Word w} {mac lib : TeamOpcode.Macros w 8}
    {s s' : Bank w} {m m' : Memory w} {frame : ℕ}
    (receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m)
    (installed : mac=lib) (returned : (s,m)=(s',m')) (base : (pub 0).val=frame) :
    PublicSchedule ar D pp lp owner decl group pins pub lib s' m'
      (rawScheduleTicks ar frame f.dst decl.1.val R (D.directory pp lp).length (readings m')) True := by
  cases installed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj returned
  subst frame
  exact receipt.done.publicSchedule receipt.cost

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally PackedHistoryCircuit LocalRow
open Cube.MeanChoice Cube.LabelIndex Crossing RoutingISA.Evaluator.ScheduleClock TeamScales Finset

/-- The two front windows after calibrating the header, route rows and writer
on a joint prefix. The remaining measurements are the startup geometry and its
own directory scan; their output state fixes the subsequent group schedule. -/
def ProcessorSlots.BootedPinStart.ProfileClock {R r t d link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun k => (B k).start)) (u : Fin (R+1))
    (header count geometry scanTicks : ℕ) (published : Bank w × Memory w) (budget : PhaseCharges) : Prop :=
  let mac := install SparseExterior.driver n (B u).start.routines
  let f := G.transferFrame u (args u).header (args u).dst
  let fields := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let v := PinStart.visits id (fun k => (B k).start) (a u)
  ∀ (runs : (Fin (B u).start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry) (pub u) mac (reg u)
      (processorMemory fields w))
    (scan : Returns (.seq PrivatePlacement.program Packing.Directory.ISA.program) (pub u) mac
      (runs (a u).1).val.2.1 (runs (a u).1).val.2.2),
    (args u).header=header → w≤count → count≤r →
    (∀ g,(runs g).val.1.flatMap TeamRAM.Event.choices=List.ofFn g) →
    traceCost (runs (a u).1).val.1≤jointBudget count w+f.readTicks+2+
      (pinSetup.slots+17*(f.processors*f.literal)+1)+geometry →
    scan.val.2=published → traceCost scan.val.1 ≤ scanTicks →
    (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
      budget.core+budget.before


section Returned

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun i => (B i).start)) (u : Fin (R+1))
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ} {wire : WireLayout (R+1) r link}
    {header : ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {recv : Fin (D.directory pp lp).length → Fin ar.cells}
    {decl : LengthDeclaration ar.n ar.header.d} {α ξ : ℝ}
local_atom "entries" => D.directory pp lp
local_atom "amount" => fun i : Fin (entries).length => (entries)[i.val].width
local_atom "group" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv amount) j.val
local_atom "owner" => fun c : ℕ => if h:c<ar.cells then (group) (label ⟨c,h⟩ decl.1) else 0
local_atom "row" => RouteRecords.combinedRow entries owner ar.header.blocks ar.K ar.h decl group
local_atom "table" => ar.table frame ((entries).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "visit(" i ")" => PinStart.visits id (fun j => (B j).start) (a i)

/-- The admitted load and a real local writer pay the two initial phases on
any calibrated layout for the physical memory of the entire tuple. -/
theorem ProcessorSlots.BootedPinStart.profileClock_of_writer
    {guess : Fin (R+1) → ℕ → Bool}
    (ready : SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride table row pub
      (fun i => (visit(i)).profile.val.2.2) (fun i => (args i).dst) (fun i => (args i).ibase)
      (fun i => (args i).hbase) (fun i => (args i).starbase) guess)
    (same : wire.header=header) (linkFit : link=TeamScales.link ξ (R+1) n)
    (admitted : declarationCapacity R (exterior ξ r n) ar.header.blocks ar.b ar.K ar.h decl label recv amount)
    (hosts : ∀ i,(recv i).val=(entries)[i.val].cell) (pr : D.processors=r) (lit : D.literal=G.program.length+t)
    (literalRoom : D.literal≤TeamScales.literal α n)
    (pos : 0<D.processors) (fieldsPos : 0<D.fields) (two : D.fields≤2) (block : 0<D.block)
    {pins : Pins.Layout} {lib : TeamOpcode.Macros w 8} {published : Bank w × Memory w}
    (W : SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group pins (G.transferFrame u header (args u).dst)
      (pub u) lib published.1 published.2)
    (installed : lib=install SparseExterior.driver n (B u).start.routines)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(exterior ξ r n+(R+1+1)^3+(table).count+r+1)≤budget.core)
    (beforeRoom : geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst decl.1.val R (entries).length (readings published.2)≤budget.before) :
    BootedPinStart.ProfileClock (ar:=ar) id B a u header count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      published budget := by
  dsimp only [BootedPinStart.ProfileClock]
  intro runs scan hdr wc cr words runCost scanState scanCost
  have load (v : Fin (R+1)) :
      (∑ i ∈ range (table).count, endpointWidth ((row) i) v.val) ≤
        3*r*(TeamScales.literal α n)+exterior ξ r n/256 := by
    calc
      _ ≤ 3*D.processors*D.literal+exterior ξ r n/256 := admitted.row_endpoints D pp lp label recv hosts pos fieldsPos two block v
      _ ≤ 3*D.processors*(TeamScales.literal α n)+exterior ξ r n/256 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ literalRoom) _
      _ = _ := by rw [pr]
  have paid := W.scheduleAt installed scanState.symm (show (pub u 0).val=frame from ready.base u)
  exact BootedPinStart.early_on_joint_prefix id B a u bound ready runs words geometry count D.sites runCost
    scan scanCost _ _ paid (hdr.trans same.symm) ready.teams linkFit (lit.symm.trans_le literalRoom)
    wc cr load budget coreRoom (by rw [congrArg Prod.snd scanState]; exact beforeRoom)

end Returned

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSharedCubeReadback.lean
section

/-! # The signed finite-field operands at the selected header writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission

variable {w R X : ℕ} (task : SignedTaskArena.Layout)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w}
    {D : Packing.Directory.Layout} {pp lp refP refL : ℕ → ℕ × ℕ} {pins : Pins.Layout}
    {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin task.cube.cells}
    {id : I ↪ ℕ} {width : I → ℕ}
    (P : SlottedWriter task.cube D pp lp pins pub slotted base host id width)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (origin edges cells raw subtotal fresh gates outputs bits off ell controls : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local_atom "prev" =>
  routingExtension (task.extension raw f.team subtotal old) D origin edges cells
local_atom "idx" => readCode (task.cube.n+1) word.1
local_atom "axis" => Fin.ofNat (task.cube.n+1) idx
local_atom "decl" => Prod.mk axis
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) =>
    readCode (task.cube.header.cap+1) (word.2 p j))
local_atom "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)

include P in
set_option maxHeartbeats 1200000 in
/-- The directory cells and interval scanner at the input of the data writer
are from the very label pass recorded on this exterior. -/
theorem HeaderWriterReceipt.native_entry
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    (H : HeaderWriterReceipt task.cube D refP refL owner decl group pins f pub mac reg m)
    (published : m=ram)
    (room : PinnedRawInput (ar := task.cube) (D := D) (pp := pp) (lp := lp) (pub := pub)
      (slotted := slotted) (base := base) f prev fresh gates outputs bits off ell controls profile claims pad word R X) :
    NativeEntry task.cube (pub 0).val controls axis R (powerHeaderImage task.cube f.dst (readings H.labeling.val.2.2))
      (readings m) (readings H.history.dataInput) := by
  subst m
  obtain ⟨es,z,m₀,run,_,_,cert,_⟩ :=
    P.raw_schedule f prev fresh gates outputs bits off ell controls mac reg profile claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  obtain ⟨_,_,same⟩ := run.unique_of_deterministic (by decide) H.labeling.property
  rw [←same]
  exact ((cert.sound H.history.prefixRun).2).1

include P in
set_option maxHeartbeats 1800000 in
/-- For the writer that actually ran at this header, recover the symbols,
scanner words, lookup pointers, and field constants on its own shared-input
RAM. Its common record length includes all the reference directory's slots. -/
theorem HeaderWriterReceipt.shared_cube_words
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    (H : HeaderWriterReceipt task.cube D refP refL owner decl group pins f pub mac reg m)
    (published : m=ram)
    (room : PinnedRawInput (ar := task.cube) (D := D) (pp := pp) (lp := lp) (pub := pub)
      (slotted := slotted) (base := base) f prev fresh gates outputs bits off ell controls profile claims pad word R X)
    (range : declarationInRange word) (axes : task.cube.header.a=task.cube.n+1)
    (space : task.after.packed ≤ 2^w) {src : ℕ → ℕ} (selected : src=readings H.history.sharedInput) :
    SharedCubeWords task decl group f.team (readings pub) src (D.directory refP refL).length := by
  subst m
  rw [selected]
  obtain ⟨es,z,m₀,run,_,_,cert,_⟩ :=
    P.raw_schedule f prev fresh gates outputs bits off ell controls mac reg profile claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  obtain ⟨_,_,same⟩ := run.unique_of_deterministic (by decide) H.labeling.property
  have coordinate : (axis).val=idx := Nat.mod_eq_of_lt range.1
  have ownerMap :
      (fun j : Fin task.cube.header.d => TeamNative.owner R
        ((weightLayout task.cube (pub 0).val idx).weight (powerHeaderImage task.cube f.dst (readings m₀))) j.val)=group := by
    funext j
    rw [same]
    simpa only [coordinate] using H.groups j
  rw [ownerMap] at cert
  exact H.history.shared_cube_words task old D origin edges cells raw f.team subtotal fresh profile.length gates outputs
    bits off ell decl group H.done room.boot space room.frameSpace axes controls f.team _ cert

/-- The three scalar operands used by the private report setup are read from
the signed hardware packet by this same returned directory. -/
theorem HeaderWriterReceipt.report_input_words
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    (H : HeaderWriterReceipt task.cube D refP refL owner decl group pins f pub mac reg m)
    (published : m=ram)
    (room : PinnedRawInput (ar := task.cube) (D := D) (pp := pp) (lp := lp) (pub := pub)
      (slotted := slotted) (base := base) f prev fresh gates outputs bits off ell controls profile claims pad word R X)
    (descriptors : task.after.descriptors<2^w) (parameters : task.p.parameters<2^w) :
    readings H.history.dataInput ((pub 0).val+44)=task.after.descriptors ∧
      readings H.history.dataInput ((pub 0).val+81)=task.cube.stop ∧
      readings H.history.dataInput ((pub 0).val+95)=task.p.parameters := by
  subst m
  have scalar (i : Fin 81) := congrArg Fin.val
    ((H.done.low ((pub 0).val+31+i.val) (by have := room.frameSpace; omega)).trans (room.boot.extension i))
  have d := scalar 13
  have z := scalar 50
  have p := scalar 64
  change _ = task.after.descriptors % 2^w at d
  change _ = task.cube.stop % 2^w at z
  change _ = task.p.parameters % 2^w at p
  refine ⟨d.trans (Nat.mod_eq_of_lt descriptors),?_,p.trans (Nat.mod_eq_of_lt parameters)⟩
  exact z.trans (Nat.mod_eq_of_lt room.arena)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedFrontWindows.lean
section

/-! # The actual publication and route charges before the signed private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxRecDepth 5000 in
/-- Reading the four actual published header words calibrates the entire native
schedule. Both windows are chosen before all pins, placements, routes and teams
at this length. They can be charged before any private call is made. -/
theorem JointSchedule.eventually_published_front_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n
      let R := teams+1
      let w := b.physical.word n
      let X := exterior ((s.τ:ℝ)/5) r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ (desc base reserve k outputs field : ℕ),
        let dir := ExternalSew.freeDirectory teams r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ pp lp, ∀ (frame saved axis : ℕ) (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let tab := ar.table frame (rows.length+ar.header.d.choose 2)
          let l := LabelIndex.layout frame after
          let geo := GeometryAdviceRate.ticks k reserve outputs field w
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          outputs≤⌈P⌉₊ → (geo:ℝ)≤P → cells≤outputs → J≤outputs →
          2048*(X+(R+1)^3+tab.count+r+1)≤windows.core ∧
            geo+beforeDirectory R V dir.entries+rawScheduleTicks ar frame saved axis teams rows.length after≤windows.before := by
  filter_upwards [b.eventually_published_source_windows cube degree fixed emitted H exponent] with n paid
  intro r teams R w X a bitWidth start V T cells cables J P windows desc base reserve k outputs field dir sizes ar
    pp lp frame saved axis after rows tab l geo room nativeCells nativeCables nativeDeliveries nativeLabels out geometry
    capCells capJ
  let core := 2048*(X+(R+1)^3+tab.count+r+1)
  obtain ⟨coreBound,beforeBound,_⟩ := paid desc base reserve k outputs field pp lp frame saved axis 0 core 0 0 0 after
    room nativeCells nativeCables nativeDeliveries nativeLabels (by simp) out geometry capCells capJ
    (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
  have scheduled := rawScheduleTicks_eq ar frame saved axis teams rows.length after nativeCells nativeLabels nativeDeliveries rfl
  rw [scheduled]
  refine ⟨coreBound,?_⟩
  change geo+beforeDirectory R V dir.entries+
    (descriptorTicks l after (l.labels-1) a (weightLayout ar frame axis) (teamLayout ar teams)+
      declarationTicks (ar.header.decoder saved) cube.pred bitWidth)≤windows.before
  rw [nativeLabels,←Nat.add_assoc]
  exact beforeBound

end Diagonal

end BorderVNP
end Computability
end OAI

end

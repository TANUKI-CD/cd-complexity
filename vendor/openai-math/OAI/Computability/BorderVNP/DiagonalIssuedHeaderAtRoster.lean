-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalCompletedReader
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalPositiveOwnedReportSource.lean
section

/-! # The sparse typed source of a received original bank and its actual report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.SparseExterior DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local_atom "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local_atom "supply" => pathSupply N cell edgeID portID owners slot ports q
local_atom "reportAt" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
variable {Orig : Fin T → Type} (placed : ∀ u, ℕ → CellPacket.Placed (Orig u))
    (extra : Fin T → ℕ → List CellSparse.Record) (field : Fin T → ℕ → SparseExterior.Field)
    (cursor : ∀ u, Fin (R.cells u).length → ReportCursor)
local_atom "binding" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  bindingRows (reportAt u i).bundles ((reportAt u i).localStart (cursor u i)))

/-- Construct the row image from the global sparse typed arguments of the
actual positive preparations. The terminal geometry proof reads the sorted
private packet. The sparse restoration reads its routed supply and its own
guessed tail. The physical supplement writer is evaluated here on every
arbitrary report using the original sites in their delivered order. -/
noncomputable def NativeCallInputs.ofOwnedTerminal
    (published : ∀ u (i : Fin (R.cells u).length), let c := (num u i).val
      ((S u).generated (p u)).cell c = logicalCell (placed u c) (extra u c) (field u c))
    (spliced : ∀ u i, extra u (num u i).val=binding u i)
    (decoded : ∀ u i, (field u (num u i).val).values=List.ofFn (supply (num u i))++(reportAt u i).bits)
    (terminal : ∀ u i, let c := num u i
      (field u c.val).values=List.ofFn (supply c)++(reportAt u i).bits →
        logicalCell (placed u c.val) (binding u i) (field u c.val)=
          FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
            (layout u).countWidth (List.ofFn (supply c)++(reportAt u i).bits)) (binding u i))
    {Source : Type*} (origins : Fin C → List Source) (bundle : Source → Bundle)
    (body : Source → List CellSparse.Factor) (bank : Source → ℕ → Bool)
    (inventory : ∀ c, bottom c=(origins c).map bundle)
    (stored : ∀ u (i : Fin (R.cells u).length), ((R.cells u).get i).bundles =
      (origins (num u i)).map (fun j => physicalBundle (bundle j).header (body j) (bundle j).factors (bank j)))
    (stride : ∀ c j, j∈origins c → (bundle j).header.stride=bottomStride (bundle j).header.orig (bundle j).header.cap)
    (sizes : ∀ u (i : Fin (R.cells u).length), ((R.cells u).get i).privateWires+((R.cells u).get i).supplied =
      FinalCell.countBase N key progs (num u i).val) :
    NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p := by
  refine ⟨fun u => ((S u).generated (p u)).cell,fun _ => rfl,?_⟩
  intro u i
  rw [published u i]
  let c := num u i
  let s := atRow u i
  have original := R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q raw u
  let r : ReportAssignments (R.cells u) := ⟨(reports u).val, by
    rw [← original]
    exact (reports u).property⟩
  have binding_eq := assigned_physical_supplements r i (cursor u i) (origins c) bundle body bank (stored u i) (stride c)
  change binding u i = supplements (((R.cells u).get i).privateWires+((R.cells u).get i).supplied+
    (layout u).gadgets*(layout u).countWidth) ((origins c).map bundle) at binding_eq
  rw [sizes u i,← inventory] at binding_eq
  have external := R.assignedAt_boundary N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  have init : s.initial=(FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
      (layout u).countWidth (List.ofFn (supply c)++(reportAt u i).bits)).directory := by
    rw [R.assignedAt_directory]
    simp only [ReceivedRows.countReports,c,Equiv.symm_apply_apply,FinalCell.cellInput]
  have start : s.privateWires+s.boundary.length=FinalCell.countBase N key progs c.val := by
    change FinalCell.privateBits N key progs c.val+(List.ofFn _).length=_
    rw [List.length_ofFn]
    rfl
  have bundles : s.bundles=bottom c := rfl
  have finish := terminal u i (decoded u i)
  rw [spliced u i,finish]
  change CellInput.mk (appendRows _ (binding u i)) _ (List.ofFn (supply c)++(reportAt u i).bits) =
    CellInput.mk (appendRows s.initial (supplements (s.privateWires+s.boundary.length+
      (layout u).gadgets*(layout u).countWidth) s.bundles)) _ (s.boundary++(reportAt u i).bits)
  rw [init,start,binding_eq,bundles,external]
  rfl

/-- Specialize the occupied-row constructor when the serializer presents the
whole array of original argument functions. -/
noncomputable abbrev NativeCallInputs.ofTerminal
    (published : ∀ u, ((S u).generated (p u)).cell =
      fun c => logicalCell (placed u c) (extra u c) (field u c)) :=
  NativeCallInputs.ofOwnedTerminal R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
    S p placed extra field cursor (fun u i => congrFun (published u) (num u i).val)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedSourceCall.lean
section

/-! # Issue the actual sparse dispatch from its returned logical inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.SparseExterior DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local_atom "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local_atom "supply" => pathSupply N cell edgeID portID owners slot ports q
local_atom "reportAt" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)

/-- Package the complete native input before the core is guessed. The private
sidecar directory is the one emitted from the retained originals. -/
noncomputable def sourceCall (u : Fin T) (i : Fin (R.cells u).length) : CellInput :=
  let c := num u i
  let start := FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth
  FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
    (layout u).countWidth (List.ofFn (supply c)++(reportAt u i).bits)) (supplements start (bottom c))

/-- A genuine sparse publication with the physical field restored and the actual
selected immutable bindings produces the exact logical cell of this report. -/
theorem sourceCall_of_seen {Origin : Type} (u : Fin T) (i : Fin (R.cells u).length) (placed : CellPacket.Placed Origin)
    (extra : List CellSparse.Record) (field : SparseExterior.Field)
    (restored : field.values=List.ofFn (supply (num u i))++(reportAt u i).bits) :
    let c := num u i
    SparseExterior.logicalCell placed extra field=
      FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
        (layout u).countWidth field.values) (supplements
          (FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth) (bottom c)) →
    SparseExterior.logicalCell placed extra field=
      sourceCall R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports u i := by
  intro c actual
  rw [restored] at actual
  exact actual

/-- The native schedule has issued every field on the returned report. The
single supported prefix and its observed dispatcher are used before any
successful bank or selected report is assumed. -/
noncomputable def NativeCallInputs.ofSourceCall
    (published : ∀ u (i : Fin (R.cells u).length), ((S u).generated (p u)).cell (num u i).val=
      sourceCall R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports u i) :
    NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p := by
  refine ⟨fun u => ((S u).generated (p u)).cell,fun _ => rfl,?_⟩
  intro u i
  rw [published u i]
  let c := num u i
  let a := atRow u i
  let ext := List.ofFn (supply c)++(reportAt u i).bits
  have initial : a.initial=(FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
      (layout u).countWidth ext).directory := by
    rw [R.assignedAt_directory]
    simp only [ReceivedRows.countReports,c,Equiv.symm_apply_apply,FinalCell.cellInput]
  have cursor : a.privateWires+a.boundary.length=FinalCell.countBase N key progs c.val := by
    change FinalCell.privateBits N key progs c.val+(List.ofFn _).length=_
    rw [List.length_ofFn]
    rfl
  have extEq := R.assignedAt_boundary N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  change CellInput.mk (appendRows _ (supplements _ (bottom c))) _ ext=
    CellInput.mk (appendRows a.initial (supplements (a.privateWires+a.boundary.length+
      (layout u).gadgets*(layout u).countWidth) a.bundles)) _ (a.boundary++(reportAt u i).bits)
  rw [initial,cursor,extEq]
  rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedDispatch.lean
section

/-! # Native issuance through the positive scheduler's actual dispatch table -/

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

local_atom "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)


open RoutingISA.CompactMachine VPVNP.BurstRAM
variable (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received))
local_atom "access" => prep.symm f
local_atom "net" => N f.2.1
local_atom "core" => B f.2.1
local_atom "rr" => received f.1 f.2.1 f.2.2.1
local_atom "native" => order(f.1,f.2.1,f.2.2.1,(fun _ _ => false)) f.2.2.2.2
local_atom "actualCall" =>
  (rr).sourceCall net (core).cell (core).siteID (core).edgeID (core).portID (core).programs (core).owners (core).slot
    (pin f.1) (reported f.2.1) (bundles f.2.1) f.2.2.1.val (fun _ _ => false) native
/-- The real sparse cell read on the chosen issuing team identifies the native
zero-bank call at its compact ordinal. The dispatcher checks the reached owner
before consulting the source's logical field. -/
noncomputable def issuedFromDispatch
    (who : Fin (core).cells → Fin (R+1))
    (owned : ∀ u (i : Fin ((rr).cells u).length), who ((rr).order ⟨u,i⟩)=u)
    (published : Fin (R+1) → ℕ → CellInput) (base : Fin (R+1) → ℕ)
    (table : ∀ u,OwnerTable (S (access).1 u).pub ((S (access).1 u).postMemory ((access).2 u))
      ⟨u.val,base u,(core).cells⟩ (PositiveTeam.ownerWord who))
    (read : ∀ u, let p := (access).2 u
      let T := S (access).1 u
      let row := Frame.ofMemory T.pub (T.postMemory p)
      ∀ c<row.count,readings (T.postMemory p) (row.address c)=row.team → (T.generated p).cell c=published u c)
    (seen : ∀ u (i : Fin ((rr).cells u).length), published u ((rr).order ⟨u,i⟩).val=actualCall u i) :
    Issued B pin reported bundles shape received S prep f := by
  apply ReceivedRows.NativeCallInputs.ofSourceCall
  intro u i
  let c := (rr).order ⟨u,i⟩
  let row := Frame.ofMemory (S (access).1 u).pub ((S (access).1 u).postMemory ((access).2 u))
  have frame : row=⟨u.val,base u,(core).cells⟩ := (table u).frame
  have size : c.val<row.count := by rw [frame]; exact c.isLt
  have tag := (table u).atRow c.val c.isLt
  have whoAt : who c=u := owned u i
  rw [PositiveTeam.ownerWord,dite_eq_left c.isLt,whoAt] at tag
  have owner : readings ((S (access).1 u).postMemory ((access).2 u)) (row.address c.val)=row.team := by
    rw [frame]
    exact tag
  exact (read u c.val size owner).trans (seen u i)

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedIssuedSource.lean
section

/-! # Issued all-zero private banks on the supported native continuations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 2600000

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
local_atom "X" => {ext // PositiveExterior G args pin w ext ∧
  preCallSupport (fun x u => (B x u).start) id ext}
local notation3 (prettyPrint := false) "bt(" x ", " u ")" => B ⟨Subtype.val x,(Subtype.property x).1⟩ u
local notation3 (prettyPrint := false) "U(" x ")" => fun u => BootedPinStart.start (bt(x,u))
local notation3 (prettyPrint := false) "used(" x ")" => fun u => BootedPinStart.used (bt(x,u))
local notation3 (prettyPrint := false) "logical(" src ")" => fun i => SparseExterior.logicalCell
  ((SparseSource.arguments src).placed i) ((SparseSource.arguments src).extra i) ((SparseSource.arguments src).field i)

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2)≤burst)
    (source : NativeSources id B)


open Crossing Packing.Inherited Packing.BottomReports Packing.CellAddresses
open Cube.Physical Cube.Physical.NativeAssignments DiagonalTallyCellReports

variable (selected : NativeCalls id B limit burst cap source)
    {D axisCount : ℕ} {P Hist Raw : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) dim axisCount (blocks h) box lanes selectors R)
    (portSource : Raw → Ports bits) (siteOwner : ∀ h,Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : Raw → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (received : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
local_atom "teams" => supportedTeam id B limit burst cap selected.next
local_atom "choices" => CoreDirectory.Proposals core charts received
variable {axes digits : ℕ}
    (prepare : JointBeforeCells (supportedTeam id B limit burst cap selected.next) ≃ PreparedFields Raw Hist (Fin ((R+1)*axes*digits) → Bool)
      (fun h => (core h).Route symbols) (CoreDirectory.Proposals core charts received))
    (out : PreparedFields Raw Hist (Fin ((R+1)*axes*digits) → Bool)
      (fun h => (core h).Route symbols) (CoreDirectory.Proposals core charts received))
local_atom "start" => prepare.symm out
local_atom "i₀" => out.1
local_atom "h₀" => out.2.1
local_atom "route₀" => out.2.2.1
local_atom "path" => out.2.2.1.val
local_atom "rr" => received i₀ h₀ route₀
local_atom "execCore" => core h₀
local_atom "reports" =>
  (rr).physicalReportEquiv (N h₀) (execCore).cell (execCore).siteID (execCore).edgeID (execCore).portID
    (execCore).programs (execCore).owners (execCore).slot (portSource i₀) (siteOwner h₀) (bottom h₀) path
    (fun _ _ => false) (rr).cells (fun _ => rfl) out.2.2.2.2
local_atom "actualCall" =>
  (rr).sourceCall (N h₀) (execCore).cell (execCore).siteID (execCore).edgeID (execCore).portID
    (execCore).programs (execCore).owners (execCore).slot (portSource i₀) (siteOwner h₀) (bottom h₀) path
    (fun _ _ => false) reports

/-- On the supported continuation chosen for each boot, read the true three-word
owner table, the published sparse source and its preserved per-cell input before
guessing any private wire. This assembles the native all-false issuer required
by the core decoder on the inverse of the same prepared source tuple. -/
noncomputable def NativeCalls.issuedOnPrefix
    (who : Fin (execCore).cells → Fin (R+1)) (base : Fin (R+1) → ℕ)
    (owner : ∀ u (i : Fin ((rr).cells u).length), who ((rr).order ⟨u,i⟩)=u)
    (table : ∀ u, OwnerTable ((teams (start).1 u).pub) ((teams (start).1 u).postMemory ((start).2 u))
      ⟨u.val,base u,(execCore).cells⟩ (PositiveTeam.ownerWord who))
    (readback : ∀ u (i : Fin ((rr).cells u).length),
      (source (start).1 (start).2 u).logicalAt ((rr).order ⟨u,i⟩).val=actualCall u i) :
    CoreDirectory.Issued core portSource siteOwner bottom charts received teams prepare out := by
  exact CoreDirectory.issuedFromDispatch core portSource siteOwner bottom charts received teams prepare out who owner
    (fun u => (source (start).1 (start).2 u).logicalAt) base table (selected.reads (start).1 (start).2) readback

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBeforeIssuedCalls.lean
section

/-! # The physical owner and cell facts kept with a pre-continuation sparse source -/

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

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)


open RoutingISA.CompactMachine VPVNP.BurstRAM
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
variable {dims digits : ℕ}
    (preparation : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
local_atom "input" => preparation.1
local_atom "h₀" => preparation.2.1
local_atom "v₀" => preparation.2.2.1
local_atom "rc" => received input h₀ v₀
local_atom "K₀" => B h₀
local_atom "physical" => order(input,h₀,v₀,(fun _ _ => false)) preparation.2.2.2.2

/-- Local observations before selecting the private continuation. Both the owner
column and the logical cell refer to the same original routed RAM and report. -/
structure IssuedReceipt (u : Fin (R+1)) {w : ℕ} (pub : Arg → Word w) (mem : Memory w)
    (address : ℕ) (who : Fin (K₀).cells → Fin (R+1)) (logical : ℕ → CellInput) where
  ownerTable : OwnerTable pub mem ⟨u.val,address,(K₀).cells⟩ (PositiveTeam.ownerWord who)
  source : ∀ i : Fin ((rc).cells u).length, logical ((rc).order ⟨u,i⟩).val =
    (rc).sourceCall (N h₀) (K₀).cell (K₀).siteID (K₀).edgeID (K₀).portID (K₀).programs (K₀).owners (K₀).slot
      (pin input) (reported h₀) (bundles h₀) (v₀).val (fun _ _ => false) physical u i

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAcquiredIssuedCalls.lean
section

/-! # All source-indexed receipts issue the supported positive private calls -/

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

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)

local_atom "Router" => (fun h : Hist => (core h).Route symbols)
local_atom "Report" => CoreDirectory.Proposals core charts rc
local_atom "Bare" => ((x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id))
local_atom "Parsed" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  Router Report
local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)
local notation3 (prettyPrint := false) "Has(" f "," z "," ns ")" =>
  PLift (∀ u : Fin (R+1), CoreDirectory.IssuedReceipt core portSource ownedSite bottom charts rc f u (pub u)
    ((Sigma.snd z u).2.val.2.2) taskBase (who (Sigma.fst (Sigma.snd f)) (Sigma.fst (Sigma.snd (Sigma.snd f))))
      ((ns u).logicalAt))

set_option maxHeartbeats 850000 in
/-- Read the original supported tuple once, before choosing a continuation.
Its retained owner words and source cells issue the true all-zero private bank
on every inverse prepared candidate. Both arrays are carried by the same
original sparse source for each native processor. -/
noncomputable def PreparedHistoryDecoder.acquiredIssued
    (saved : Parsed → (z : Bare) → Inputs(z) → Type*)
    (acquire : ∀ f : Parsed, Σ native : Inputs(front(f)), Has(f,front(f),native) × saved f (front(f)) native)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst) :
    let record := fun (g : Parsed) (z : Bare) (ss : Inputs(z)) => Has(g,z,ss) × saved g z ss
    let deployed := decoder.issuedNativeFamily routed record acquire
    ∀ (calls : NativeCalls id B limit burst privateSize deployed) (f : Parsed),
      let prep := (decoder.supported limit burst privateSize calls.next Router Report routed).val
      let actual := prep.symm f
      let z : Bare := ⟨⟨actual.1.val,actual.1.property.1⟩,actual.2⟩
      CoreDirectory.Issued core portSource ownedSite bottom charts rc (supportedTeam id B limit burst privateSize calls.next)
        prep f × Has(f,z,(deployed actual.1 actual.2)) × saved f z (deployed actual.1 actual.2) := by
  intro record deployed calls f prep actual z
  have facts := decoder.issuedFamilyFacts routed limit burst privateSize calls.next record acquire f
  refine ⟨?_,facts⟩
  exact NativeCalls.issuedOnPrefix id B limit burst privateSize deployed calls core portSource ownedSite bottom charts rc prep f
    (who f.2.1 f.2.2.1) (fun _ => taskBase) (owner f.1 f.2.1 f.2.2.1)
    (fun u => (facts.1.down u).ownerTable) (fun u => (facts.1.down u).source)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedOnDecoder.lean
section

/-! # Apply the issued-source theorem on the decoder's own startup -/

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

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

/-- On the physical decoder the input layout, initial registers, word fit and
boot provenance are determined by that decoder. Only the selected core and
frozen source family remain to be provided at deployment. -/
noncomputable abbrev PreparedHistoryDecoder.issuedAtCore :=
  PreparedHistoryDecoder.acquiredIssued id G pub reg pin L headerWidth code args fixed hw size base fit B
    core portSource ownedSite bottom charts rc who owner taskBase routed decoder

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSizedIssuedDecoder.lean
section

/-! # Fix the reader and private clock before instantiating its source charts -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

local_atom "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

/-- Keep the physical reader and its measured continuation fixed while the
attained routing and original sparse source are supplied. -/
noncomputable def PreparedHistoryDecoder.issuerAtSize :=
  fun saved acquire =>
    PreparedHistoryDecoder.issuedAtCore core portSource ownedSite bottom charts rc who owner taskBase routed decoder
      saved acquire limit burst privateSize

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceRosterIssuer.lean
section

/-! # The original report roster for an issued decoder -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

/-- The original core, its free-input chart and the immutable cell and owner
assignment used by every continuation of this reader. -/
structure SourceRoster (d symbols : ℕ) where
  /-- The free-port values decoded from the original reader pins. -/
  ports : (Fin d → Bool) → Ports bits
  /-- The published owner number of each source site row. -/
  site : ∀ h, Fin (core h).siteRows → ℕ
  /-- The ordered original bottom bundles at each global core cell. -/
  bundles : ∀ h, Fin (core h).cells → List Bundle
  /-- The report layout for each team on the attained route. -/
  charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout
  /-- The ordered reported cells and their original global ordinal map. -/
  rows : ∀ i h v, ReceivedRows (charts i h v) (core h).cells
  /-- The team assigned to each global cell by the attained routing declaration. -/
  team : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1)
  /-- A received ordinal is assigned to the team whose list contains it. -/
  order : ∀ i h v u j, team h v ((rows i h v).order ⟨u,j⟩)=u

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

/-- Apply a measured native decoder to a single coherent source roster. -/
noncomputable def PreparedHistoryDecoder.issuerFromRoster :=
  PreparedHistoryDecoder.issuerAtSize decoder limit burst privateSize core roster.ports roster.site roster.bundles
    roster.charts roster.rows roster.team roster.order taskBase

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuerRouteDomain.lean
section

/-! # The routed input of the decoder with its original roster -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

private abbrev firstDomain {X : Sort*} {Y : X → Sort*} (_ : (x : X) → Y x) := X

/-- The preparation equivalences consumed by this particular native issuer.
Its input and output fibres are determined by the decoder and its acquired rows. -/
noncomputable def PreparedHistoryDecoder.RosterRoutes : Type _ :=
  firstDomain (PreparedHistoryDecoder.issuerFromRoster.{0} decoder limit burst privateSize core roster taskBase)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTypedRosterIssuance.lean
section

/-! # Types for the native issued evidence at a fixed original roster -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool),
    (Σ p : Physical.Broadcast axes groups cap, ParsedPreCall G args pin L fixed hw size base fit headerWidth
      (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
      Σ v : (core h).Route symbols, CoreDirectory.Proposals core roster.charts roster.rows i h v)

local_atom "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local_atom "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local_atom "issue" =>
  decoder.issuerFromRoster limit burst privateSize core roster taskBase routed

/-- The full native issuing operation on one accepted routing decoder. -/
noncomputable def PreparedHistoryDecoder.CandidateIssuance : Type _ :=
  type_of% issue

/-- Name the actual operation without expanding its dependent call arguments. -/
noncomputable def PreparedHistoryDecoder.candidateIssuance :
    decoder.CandidateIssuance limit burst privateSize core roster taskBase routed :=
  issue

/-- The call operation on the particular retained packet evidence of this reader. -/
noncomputable def PreparedHistoryDecoder.HeldIssuance (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) : Type _ :=
  type_of% (issue kept)

/-- Expose the retained packet operation at its named dependent type. -/
noncomputable def PreparedHistoryDecoder.heldIssuance (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) :
    decoder.HeldIssuance limit burst privateSize core roster taskBase routed kept :=
  issue kept

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOwnerTablesOnNativeCalls.lean
section

/-! # The returned owner tables on a measured native call -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool),
    (Σ p : Physical.Broadcast axes groups cap, ParsedPreCall G args pin L fixed hw size base fit headerWidth
      (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
      Σ v : (core h).Route symbols, CoreDirectory.Proposals core roster.charts roster.rows i h v)

local_atom "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local_atom "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local_atom "routeAt" => (fun h : Hist => (core h).Route symbols)
local_atom "reportAt" => CoreDirectory.Proposals core roster.charts roster.rows
local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "has(" f "," z "," inputs ")" =>
  PLift (∀ u : Fin (R+1), CoreDirectory.IssuedReceipt core roster.ports roster.site roster.bundles roster.charts roster.rows
    f u (pub u) (((Sigma.snd z) u).2.val.2.2) taskBase
    (roster.team (Sigma.fst (Sigma.snd f)) (Sigma.fst (Sigma.snd (Sigma.snd f)))) ((inputs u).logicalAt))

local notation3 (prettyPrint := false) "record(" saved ")" => (fun (g : parsedFields) (z : barePrefix) (ss : nativeAt(z)) =>
  has(g,z,ss) × saved g z ss)
local notation3 (prettyPrint := false) "native(" saved "," acquire ")" => decoder.issuedNativeFamily routed (record(saved)) acquire
local notation3 (prettyPrint := false) "next(" calls ")" => (fun z u => @SelectedCalls.next _ _ _ calls z u)
local notation3 (prettyPrint := false) "team(" calls ")" => supportedTeam id B limit burst privateSize (next(calls))
local notation3 (prettyPrint := false) "prep(" calls ")" =>
  (decoder.supported limit burst privateSize (next(calls)) routeAt reportAt routed).val

/-- Read the owner column from the original issued receipt on the very source
and continuation selected by these measured native calls. -/
theorem PreparedHistoryDecoder.ownerTablesOnCalls
    (saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*)
    (acquire : ∀ f : parsedFields, Σ source : nativeAt(front(f)), has(f,front(f),source) × saved f (front(f)) source)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :
    PreparedOwned.OwnerTablesAt (team(calls)) (prep(calls)) (fun h => (core h).cells) roster.team (fun _ _ => taskBase) := by
  intro f u
  have facts := decoder.issuedFamilyFacts routed limit burst privateSize (next(calls)) (record(saved)) acquire f
  exact (facts.1.down u).ownerTable

/-- The selected public base and all its returned owner rows for the same
actual native call, with its input acquisition retained in the call's type. -/
noncomputable def PreparedHistoryDecoder.ownerBaseOnCalls
    (saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*)
    (acquire : ∀ f : parsedFields, Σ source : nativeAt(front(f)), has(f,front(f),source) × saved f (front(f)) source)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :
    {a : parsedFields → Fin (R+1) → ℕ //
      PreparedOwned.OwnerTablesAt (team(calls)) (prep(calls)) (fun h => (core h).cells) roster.team a} :=
  PreparedOwned.certifiedTableBase (team(calls)) (prep(calls)) (fun h => (core h).cells) roster.team taskBase
    (decoder.ownerTablesOnCalls limit burst privateSize core roster taskBase routed saved acquire calls)

local_atom "baseOperation" => decoder.ownerBaseOnCalls limit burst privateSize core roster taskBase routed

/-- The operation on this particular reader and route; keeping its dependent call
arguments under this type lets the calendar specialize it before supplying the cells. -/
noncomputable def PreparedHistoryDecoder.OwnerBaseOperation : Type _ := type_of% baseOperation

/-- The complete base and owner certificate on the given source roster. -/
noncomputable def PreparedHistoryDecoder.ownerBaseOperation :
    decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed := baseOperation

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOwnerBaseAtRoutes.lean
section

/-! # The owner tables on the issuer's exact route type -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

/-- The owner-table operation with the preparation input expressed at the actual
receiver's named roster-route type. This is the same operation on the same routed
inverse, with its input type fixed before the calendar supplies the data. -/
noncomputable def PreparedHistoryDecoder.ownerBaseAtRoutes :
    decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed :=
  decoder.ownerBaseOperation limit burst privateSize core roster taskBase routed

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAcquiredRosterIssuance.lean
section

/-! # Issued calls of the selected native source acquisition -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool),
    (Σ p : Physical.Broadcast axes groups cap, ParsedPreCall G args pin L fixed hw size base fit headerWidth
      (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
      Σ v : (core h).Route symbols, CoreDirectory.Proposals core roster.charts roster.rows i h v)

local_atom "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local_atom "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local_atom "issue" =>
  decoder.issuerFromRoster limit burst privateSize core roster taskBase routed

local notation3 (prettyPrint := false) "original(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "receipts(" f "," z "," ns ")" => PLift (∀ u : Fin (R+1),
  CoreDirectory.IssuedReceipt core roster.ports roster.site roster.bundles roster.charts roster.rows f u (pub u)
    ((Sigma.snd z u).2.val.2.2) taskBase (roster.team (Sigma.fst (Sigma.snd f))
      (Sigma.fst (Sigma.snd (Sigma.snd f)))) ((ns u).logicalAt))
local notation3 (prettyPrint := false) "acquisition(" k ")" =>
  (f : parsedFields) → (ns : nativeAt(original(f))) × (receipts(f,original(f),ns) × k f (original(f)) ns)

local notation3 (prettyPrint := false) "deployed(" k "," inputs ")" =>
  decoder.issuedNativeFamily routed (fun (f : parsedFields) (z : barePrefix) (ns : nativeAt(z)) =>
    receipts(f,z,ns) × k f z ns) inputs

/-- The call evidence of this fixed acquisition on each physical field. -/
noncomputable def PreparedHistoryDecoder.AcquiredIssuance
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) (source : acquisition(kept)) : Type _ :=
  type_of% (issue kept source)

/-- The original typed private calls in the measured returned team. -/
noncomputable def PreparedHistoryDecoder.IssuedTable
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) (source : acquisition(kept)) : Type _ :=
  type_of% (fun calls f => ((issue kept source) calls f).1)

/-- The complete array of original issued cells at a fixed measured native call. -/
noncomputable def PreparedHistoryDecoder.IssuedOnCalls
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) (source : acquisition(kept))
    (calls : NativeCalls id B limit burst privateSize (deployed(kept,source))) : Type _ :=
  type_of% (fun f => ((issue kept source) calls f).1)

variable {decoder limit burst privateSize core roster taskBase routed}

/-- Install one actual native acquisition in the retained source operation. -/
noncomputable def PreparedHistoryDecoder.HeldIssuance.acquire
    {kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*}
    (held : decoder.HeldIssuance limit burst privateSize core roster taskBase routed kept)
    (source : acquisition(kept)) :
    decoder.AcquiredIssuance limit burst privateSize core roster taskBase routed kept source :=
  held source

/-- Read the issued table on the same retained acquisition and continuation. -/
noncomputable def PreparedHistoryDecoder.AcquiredIssuance.issuedTable
    {kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*} {source : acquisition(kept)}
    (result : decoder.AcquiredIssuance limit burst privateSize core roster taskBase routed kept source) :
    decoder.IssuedTable limit burst privateSize core roster taskBase routed kept source :=
  fun calls f => (result calls f).1

/-- Specialize an issued table at the true continuation using the same sparse acquisition. -/
noncomputable def PreparedHistoryDecoder.IssuedTable.onCalls
    {kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*} {source : acquisition(kept)}
    (table : decoder.IssuedTable limit burst privateSize core roster taskBase routed kept source)
    (calls : NativeCalls id B limit burst privateSize (deployed(kept,source))) :
    decoder.IssuedOnCalls limit burst privateSize core roster taskBase routed kept source calls :=
  table calls

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAcquiredNativeSelection.lean
section

/-! # Original tables and issued cells on a measured native call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

universe u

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool),
    (Σ p : Physical.Broadcast axes groups cap, ParsedPreCall G args pin L fixed hw size base fit headerWidth
      (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
      Σ v : (core h).Route symbols, CoreDirectory.Proposals core roster.charts roster.rows i h v)

local_atom "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local_atom "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local_atom "routeAt" => (fun h : Hist => (core h).Route symbols)
local_atom "reportAt" => CoreDirectory.Proposals core roster.charts roster.rows
local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "has(" f "," z "," inputs ")" =>
  PLift (∀ u : Fin (R+1), CoreDirectory.IssuedReceipt core roster.ports roster.site roster.bundles roster.charts roster.rows
    f u (pub u) (((Sigma.snd z) u).2.val.2.2) taskBase
    (roster.team (Sigma.fst (Sigma.snd f)) (Sigma.fst (Sigma.snd (Sigma.snd f)))) ((inputs u).logicalAt))

local notation3 (prettyPrint := false) "record(" saved ")" => (fun (g : parsedFields) (z : barePrefix) (ss : nativeAt(z)) =>
  has(g,z,ss) × saved g z ss)
local notation3 (prettyPrint := false) "native(" saved "," acquire ")" => decoder.issuedNativeFamily routed (record(saved)) acquire
local notation3 (prettyPrint := false) "next(" calls ")" => (fun z u => @SelectedCalls.next _ _ _ calls z u)
local notation3 (prettyPrint := false) "team(" calls ")" => supportedTeam id B limit burst privateSize (next(calls))
local notation3 (prettyPrint := false) "prep(" calls ")" =>
  (decoder.supported limit burst privateSize (next(calls)) routeAt reportAt routed).val

variable {decoder limit burst privateSize core roster taskBase routed}

/-- A single retained acquisition supplies the owner table and the genuine
issued cell records on exactly the decoder's measured continuation. -/
noncomputable def PreparedHistoryDecoder.partsOfOwnerAndHeld
    {saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*}
    (owner : decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed)
    (held : decoder.HeldIssuance limit burst privateSize core roster taskBase routed saved)
    (acquire : ∀ f : parsedFields, Σ ss : nativeAt(front(f)), has(f,front(f),ss) × saved f (front(f)) ss)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :
    let nsel := nativeNext id B limit burst privateSize (native(saved,acquire)) calls
    let actualTeam := supportedTeam id B limit burst privateSize nsel
    let actualPrep := (decoder.supported limit burst privateSize nsel routeAt reportAt routed).val
    (a : parsedFields → Fin (R+1) → ℕ) ×
      PLift (PreparedOwned.OwnerTablesAt actualTeam actualPrep (fun h => (core h).cells) roster.team a) ×
        ((f : parsedFields) → CoreDirectory.Issued core roster.ports roster.site roster.bundles roster.charts roster.rows
          actualTeam actualPrep f) := by
  let ownership := owner saved acquire calls
  exact ⟨ownership.val, ⟨ownership.property⟩, (held.acquire acquire).issuedTable.onCalls calls⟩

local notation3 (prettyPrint := false) "atTeam(" nsel ")" => supportedTeam id B limit burst privateSize nsel
local notation3 (prettyPrint := false) "atPrep(" nsel ")" =>
  (decoder.supported limit burst privateSize nsel routeAt reportAt routed).val

/-- Run the requested operation on one fixed, measured input, with every
owner row and every original issued cell drawn from that same input. -/
noncomputable def PreparedHistoryDecoder.applyNativeSelection
    {saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*}
    (owner : decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed)
    (held : decoder.HeldIssuance limit burst privateSize core roster taskBase routed saved)
    (family : (nsel : NativeNext id B limit) → (a : parsedFields → Fin (R+1) → ℕ) →
      PreparedOwned.OwnerTablesAt (atTeam(nsel)) (atPrep(nsel)) (fun h => (core h).cells) roster.team a →
      ((f : parsedFields) → CoreDirectory.Issued core roster.ports roster.site roster.bundles roster.charts
        roster.rows (atTeam(nsel)) (atPrep(nsel)) f) → Sort u)
    (handler : ∀ nsel a owners issued, family nsel a owners issued)
    (acquire : ∀ f : parsedFields, Σ ss : nativeAt(front(f)), has(f,front(f),ss) × saved f (front(f)) ss)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :=
  let parts := PreparedHistoryDecoder.partsOfOwnerAndHeld owner held acquire calls
  handler (nativeNext id B limit burst privateSize (native(saved,acquire)) calls)
    parts.1 parts.2.1.down parts.2.2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedDataAtRoster.lean
section

/-! # Native requests on the original issued fields -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

variable (data : (x : {ext // PositiveExterior G args pin w ext}) →
    PinStart.JointPrefix id (fun i => (B x i).start) → Fin (R+1) → Type)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- A data family carried by the actual exterior and full preparation at each
original issued field, including any field whose private continuation vanishes. -/
noncomputable def PreparedHistoryDecoder.OriginalRouteData : Type :=
  let bare := routedBareTuple routed
  (f : _) → (u : Fin (R+1)) → data (bare f).1 (bare f).2 u

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Supply the exact physical header of each prepared native tuple to a family
of computations that uses the actual bits observed on its support. -/
noncomputable def PreparedHistoryDecoder.collectOnRoutes
    (source : ∀ x active u (fields : PositiveFields reserve axes groups cap (R+1) dim tally),
      fields.bits=observed L x.val fixed → data x active u) :
    decoder.OriginalRouteData limit burst privateSize core roster taskBase routed data :=
  fun f u =>
    let z := routedBareTuple routed f
    source z.1 z.2 u (issuedHeader routed f) (routedBareTuple.observed routed f fixed).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedHeaderAssertions.lean
section

/-! # Consequences of assertions on the actual issued headers -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

variable (P T : (x : {ext // PositiveExterior G args pin w ext}) →
    PinStart.JointPrefix id (fun i => (B x i).start) → Fin (R+1) →
    (fields : PositiveFields reserve axes groups cap (R+1) dim tally) →
    fields.bits = observed L x.val fixed → Prop)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- A test evaluated on the exact exterior, joint prefix and observed header of every
team at every issued roster field. -/
def PreparedHistoryDecoder.HeaderAssertions : Prop :=
  ∀ (f : _) (u : Fin (R+1)),
    let z := routedBareTuple routed f
    P z.1 z.2 u (issuedHeader routed f) (routedBareTuple.observed routed f fixed).symm

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Apply an implication at the same recovered header and native preparation on which
its premise was established. -/
theorem PreparedHistoryDecoder.headerAssertionsMap
    (each : ∀ x active u fields seen, P x active u fields seen → T x active u fields seen) :
    decoder.HeaderAssertions limit burst privateSize core roster taskBase routed P →
      decoder.HeaderAssertions limit burst privateSize core roster taskBase routed T := by
  intro actual f u
  let z := routedBareTuple routed f
  exact each z.1 z.2 u (issuedHeader routed f) (routedBareTuple.observed routed f fixed).symm (actual f u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedHeaderAtRoster.lean
section

/-! # Dependent native data on the original issued header -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

variable (data : (x : {ext // PositiveExterior G args pin w ext}) →
    PinStart.JointPrefix id (fun i => (B x i).start) → Fin (R+1) →
    (fields : PositiveFields reserve axes groups cap (R+1) dim tally) →
    fields.bits = observed L x.val fixed → Type)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Each issued team carries native data indexed by its recovered header and
the observation of those bits on the original positive exterior. -/
noncomputable def PreparedHistoryDecoder.OriginalRouteHeaderData : Type :=
  (f : _) → (u : Fin (R+1)) →
    let z := routedBareTuple routed f
    let fields := issuedHeader routed f
    data z.1 z.2 u fields (routedBareTuple.observed routed f fixed).symm

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Apply the physical source to the actual header and observation supplied
by this roster's inverse, before any report or subtotal is tested. -/
noncomputable def PreparedHistoryDecoder.collectOnRouteHeaders
    (source : ∀ x active u (fields : PositiveFields reserve axes groups cap (R+1) dim tally)
      (seen : fields.bits = observed L x.val fixed), data x active u fields seen) :
    decoder.OriginalRouteHeaderData limit burst privateSize core roster taskBase routed data :=
  fun f u =>
    let z := routedBareTuple routed f
    source z.1 z.2 u (issuedHeader routed f) (routedBareTuple.observed routed f fixed).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

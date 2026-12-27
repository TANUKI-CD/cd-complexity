-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.CellCQFListMapCost
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.CellSparseExteriorUnique
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket

-- OAI/Computability/BorderVNP/DiagonalNativeTypedContinuation.lean
section

/-! # Actual task inputs at the final instruction of a signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

variable {dim box lanes selectors symbols w : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}

/-- Final public report return, immediately before writing the typed task directory. -/
abbrev reportReturn (v : Visits id pub mac s m) := v.reports

/-- The true task producers and final seven-word serializer on the saved report state. -/
abbrev TypedParts (v : Visits id pub mac s m) :=
  Σ a : Returns beforeTyped pub mac (reportReturn id pub mac v).val.2.1 (reportReturn id pub mac v).val.2.2,
    Returns TypedBatch.entry pub mac a.val.2.1 a.val.2.2

private noncomputable def argumentEquiv (v : Visits id pub mac s m) :
    TypedParts id pub mac v ≃ Returns arguments pub mac (reportReturn id pub mac v).val.2.1 (reportReturn id pub mac v).val.2.2 :=
  (seqReturnEquiv beforeTyped TypedBatch.entry pub mac (reportReturn id pub mac v).val.2.1
    (reportReturn id pub mac v).val.2.2).trans (Equiv.subtypeEquivRight fun _ => (arguments_split pub mac).symm)

/-- The true boundaries of one signed preparation's typed task and input construction. -/
noncomputable def typedParts (v : Visits id pub mac s m) : TypedParts id pub mac v :=
  (argumentEquiv id pub mac v).symm v.arguments

/-- Final typed publication and the original complete native preparation have exactly
the same outgoing register bank and memory. -/
theorem typedParts_state (v : Visits id pub mac s m) :
    (typedParts id pub mac v).2.val.2 = (visitsEquiv id pub mac s m v).val.2 :=
  (congrArg (fun z => z.val.2) ((argumentEquiv id pub mac v).apply_symm_apply v.arguments)).trans
    (visitsEquiv_outState id pub mac v).symm

end RoutingISA.Evaluator.SignedPrep

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube
open TeamContraction.ProcessorSlots
variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)
local notation "mac" => install gen n routines

/-- The actual typed source data before the last native writer determine the local
cell and payload function and certify the final dispatch directory for each true prefix. -/
theorem signedPrep_generated (b : Fin k → Bool) (p : SignedPreps id pub routines gen n s m pins b) :
    let v := (SignedPrep.visitsEquiv id pub mac (pins b).val.2.1 (pins b).val.2.2).symm p
    let cut := SignedPrep.typedParts id pub mac v
    ∀ rows : TypedRowsAt gen n pub cut.1.val.2.2,
      ∃ C : GeneratedCells gen n pub p.val.2.2, C.cell = rows.cells ∧ C.payload = rows.payload ∧
        let f := Frame.ofMemory pub p.val.2.2
        f.base+3*f.count ≤ 2^w := by
  intro v cut rows
  have final := SignedPrep.typedParts_state id pub mac v
  rw [show SignedPrep.visitsEquiv id pub mac (pins b).val.2.1 (pins b).val.2.2 v=p from Equiv.apply_symm_apply _ _] at final
  change cut.2.val.2 = p.val.2 at final
  rw [← final]
  exact rows.returned cut.2

/-- A window together with the real typed sources produces the positive team's entire
local continuation. Each prefix retains the exact logical input and physical payload
functions of the row model selected for that prefix. -/
theorem exists_positive_continuation {used limit : ℕ}
    (window : SignedStageWindow id pub routines gen n s m pins used limit)
    (rows : ∀ b (p : SignedPreps id pub routines gen n s m pins b),
      let v := (SignedPrep.visitsEquiv id pub mac (pins b).val.2.1 (pins b).val.2.2).symm p
      TypedRowsAt gen n pub (SignedPrep.typedParts id pub mac v).1.val.2.2) :
    ∃ C : PositiveContinuation id gen n pub routines s m pins used limit, ∀ b p,
      (C.cells b p).cell = (rows b p).cells ∧ (C.cells b p).payload = (rows b p).payload := by
  classical
  have existsRows b p := signedPrep_generated id pub routines gen n s m pins b p (rows b p)
  let C : PositiveContinuation id gen n pub routines s m pins used limit :=
    ⟨fun b p => (existsRows b p).choose,fun b p => (existsRows b p).choose_spec.2.2,window⟩
  exact ⟨C,fun b p => ⟨(existsRows b p).choose_spec.1,(existsRows b p).choose_spec.2.1⟩⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeJoinedRows.lean
section

/-! # Joining the real owned call rows of every completed positive team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {dim box lanes selectors symbols w n teams C : ℕ}
    {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (S : Fin teams → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix)

/-- The row owners in global cell order, extended beyond the occupied rows for
the natural-number-indexed native memory. -/
def ownerWord (owner : Fin C → Fin teams) (i : ℕ) :=
  if h : i < C then (owner ⟨i,h⟩).val else 0

/-- The real dispatched cell at its owning team's prefix. In particular, different
teams' bottom report choices are never identified by this construction. -/
noncomputable abbrev cellOfOwner (owner : Fin C → Fin teams) (c : Fin C) :=
  ((S (owner c)).generated (p (owner c))).cell c.val

/-- Recover the true post-serialization roster from the native typed entry that
ends this positive team's actual preparation. -/
theorem ownerTable_at_prefix (u : Fin teams) (f : Frame) (owner : ℕ → ℕ) :
    let T := S u
    let a := p u
    let mac := install gen n T.routines
    let v := (SignedPrep.visitsEquiv id T.pub mac (T.pins a.1).val.2.1 (T.pins a.1).val.2.2).symm a.2
    let cut := SignedPrep.typedParts id T.pub mac v
    ∀ _ : TypedRowsAt gen n T.pub cut.1.val.2.2,
      OwnerTable T.pub cut.1.val.2.2 f owner → OwnerTable T.pub (T.postMemory a) f owner := by
  intro T a mac v cut rows table
  have kept := table.typed rows cut.2
  have state := SignedPrep.typedParts_state id T.pub mac v
  rw [show SignedPrep.visitsEquiv id T.pub mac (T.pins a.1).val.2.1 (T.pins a.1).val.2.2 v = a.2 from
    Equiv.apply_symm_apply _ _] at state
  change OwnerTable T.pub a.2.val.2.2 f owner
  rw [← congrArg Prod.snd state]
  exact kept

/-- A tuple of actual positive preparations enumerates the same finite cells by
physical ordinal. Each cell's logical input is read on its sole owning team.
This applies to every report assignment before the private calls or tally checks. -/
noncomputable def joinOwnedRows (owner : Fin C → Fin teams) (base : Fin teams → ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (ownerWord owner)) :
    JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) p where
  Cell := Fin C
  order u := finCongr (congrArg Frame.count (table u).frame)
  owner := owner
  cells := cellOfOwner S p owner
  teamAt u := congrArg Frame.team (table u).frame
  ownerAt u i := by
    have bound : i.val < C := i.isLt.trans_eq (congrArg Frame.count (table u).frame)
    have word := (table u).atRow i.val bound
    rw [ownerWord,dite_eq_left bound] at word
    change readings _ ((Frame.ofMemory _ _).address i.val) = _
    rw [congrArg (fun f : Frame => f.address i.val) (table u).frame]
    exact word
  cellAt u i own := by
    change ((S u).generated (p u)).cell i.val =
      ((S (owner ((finCongr (congrArg Frame.count (table u).frame)) i))).generated
        (p (owner ((finCongr (congrArg Frame.count (table u).frame)) i)))).cell i.val
    rw [own]

/-- The directory and private/end/report bits on the joined cell are precisely
those of its owning team's native generated row at the original ordinal. -/
theorem joined_owned_input (owner : Fin C → Fin teams) (base : Fin teams → ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (ownerWord owner))
    (c : Fin C) : (joinOwnedRows S p owner base table).cells c = ((S (owner c)).generated (p (owner c))).cell c.val :=
  rfl

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSelectorRoster.lean
section

/-! # The selector-dependent physical owner of each joined signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM BorderVNP.Cube Physical Evaluator.PositiveTeam

variable {dim blocks b h K s w : ℕ} {A : Type*} [Fintype A]
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {banks : CellBanks.Layout}
    {orig scheduled : ℕ → ℕ} {decl : LengthDeclaration dim g.groups}
    (select : Packet dim g.groups blocks → Selector dim K h) (pass : passesLengths b s select decl)
    (label : Fin g.cells → Label (dim+1) g.groups) (recv : A → Fin g.cells) (dataWidth : A → ℕ)
    (layout : CellBanks.ScheduleLayout banks g teams) (res : GroupWeights.ScheduleResult g teams orig scheduled)
    (image : GroupWeights.PhysicalImage g orig blocks b K h decl label recv dataWidth)

include pass layout res image

/-- The installed owner column of the cell bank selects the group named by the
passing selector declaration, then reads that group's true greedy team. -/
theorem selected_cell_owner (c : Fin g.cells) :
    banks.written scheduled banks.cells (banks.dest+2*c.val) =
      (greedyOwner teams.r b s label recv dataWidth select (label c (chosen b s select))).val := by
  have axis := congrArg Prod.fst ((passesLengths_iff b s select decl).mp pass)
  change decl.1=chosen b s select at axis
  have stored := (banks.written_at scheduled (show c.val < banks.cells from layout.cells.symm ▸ c.isLt)).1
  have actual := layout.cell_owner res image c
  have group := res.owners _ (label c decl.1).isLt
  have greedy := greedyOwner_stored res select pass label recv dataWidth image (label c decl.1)
  rw [←axis]
  exact stored.trans (actual.trans (group.symm.trans greedy))

/-- A genuine native task roster reading the installed bank has the actual selected
owner at every global ordinal. This uses only the ownership words in the two-word
bank array before the task builder, so arbitrary bottom report bits are permitted. -/
theorem OwnerTable.from_selected_bank {pub : Arg → Word w} {m : Memory w} (l : TypedTaskBuilder.Layout)
    (src : ℕ → ℕ) (team base : ℕ) (id : l.team=team) (baseEq : l.calls=base) (count : l.cells=g.cells)
    (bankBase : l.banks=banks.dest)
    (kept : ∀ c : Fin g.cells, src (banks.dest+2*c.val)=banks.written scheduled banks.cells (banks.dest+2*c.val))
    (old : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src)) :
    OwnerTable pub m ⟨team,base,g.cells⟩
      (ownerWord (fun c => greedyOwner teams.r b s label recv dataWidth select (label c (chosen b s select)))) := by
  refine ⟨old.frame.trans (by rw [id,baseEq,count]),?_⟩
  intro i hi
  let c : Fin g.cells := ⟨i,hi⟩
  have word := old.atRow i (show i < l.cells by rw [count]; exact hi)
  change readings m (i*3+l.calls)=src (l.banks+2*i) at word
  change readings m (i*3+base)=_
  rw [←baseEq,word,bankBase,kept c,ownerWord,dite_eq_left hi]
  exact selected_cell_owner select pass label recv dataWidth layout res image c

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeArgumentCells.lean
section

/-! # Logical cells and compressed payloads on every true signed argument return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket.Supplement.Batch CompactMachine CellSparse

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- On the actual native producer prefix, the sparse source's compressed memory
is precisely the last input to the typed serializer. The preceding actual row emitter,
bucket, task producer and both argument writers supply the chronology. -/
theorem beforeTyped_memory (x : Returns SignedPrep.arguments pub mac s m)
    (before : Returns SignedPrep.beforeTyped pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, before.val.2.2=src.compressed := by
  intro parts src
  let prior := parts.2.1.val.2.2
  let patched := written prior src.merge src.count
  obtain ⟨es,t,merge,_,_,_⟩ := entry_run (pub:=pub) (mac:=mac) parts.2.1.val.2.1 prior src.merge src.frame src.pointer
    src.length src.base src.indirect src.taskRoom src.controlRoom src.source src.apart
  obtain ⟨bs,u,mt,pack,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) t patched src.layout src.owned
    src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have same : mt=src.compressed := funext fun a => Fin.ext (congrFun (effect.trans src.image.symm) a)
  have tail := parts.2.1.property.seq (merge.seq pack)
  have total := (Runs.block_append_iff (a := [FragmentRows.program,FragmentBucket.program])
    (b := [TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mpr (parts.1.property.seq tail)
  exact ((before.property.unique_of_deterministic (by decide) total).2.2).trans same

/-- Genuine stored sparse arguments for one returning preparation. Every claimed
logical cell below is tied to an occupied native compact row at its owning team.
Cells assigned elsewhere can contain arbitrary non-read data in this local memory. -/
structure SparseArgumentCells (n : ℕ) (src : SparseCallInput pub m) where
  /-- Original immutable site slots appearing in the typed packet. -/
  Slot : Type
  /-- Public sorted descriptors and one-copy private box bodies. -/
  placed : ℕ → CellPacket.Placed Slot
  /-- Physically emitted original-site equality and padding records. -/
  extra : ℕ → List Record
  /-- The compacted genuine spans followed by the actual guessed report tail. -/
  field : ℕ → SparseExterior.Field
  /-- The machine's private burst budget uses this input length. -/
  length : src.n=n
  /-- Every occupied global directory row fits. -/
  extent : let f := Frame.ofMemory pub src.compressed
    f.base+3*f.count ≤ 2^w
  /-- Byte-for-byte identification of the actual physical packet named by the task. -/
  source : ∀ i < (Frame.ofMemory pub src.compressed).count,
    readings src.compressed ((Frame.ofMemory pub src.compressed).address i)=(Frame.ofMemory pub src.compressed).team →
    src.cells i = ⟨(SparseExterior.logicalCell (placed i) (extra i) (field i)).directory,
      (placed i).privateWires,(field i).bytes⟩
  /-- The private interpreter decodes these real bytes and finishes within its assigned budget. -/
  paid : ∀ i < (Frame.ofMemory pub src.compressed).count,
    readings src.compressed ((Frame.ofMemory pub src.compressed).address i)=(Frame.ofMemory pub src.compressed).team →
    let c := SparseExterior.logicalCell (placed i) (extra i) (field i)
    c.directory.ProfileWidths ∧ SparseExterior.clock w c.directory c.privateWires (field i) ≤ n^25

/-- Restore the logical cell at every global ordinal, preserving its physical compact
payload and the exact packed-row witnesses from the real native serializer. -/
noncomputable def SparseArgumentCells.rows {n : ℕ} {src : SparseCallInput pub m} (data : SparseArgumentCells n src) :
    TypedRowsAt SparseExterior.driver n pub src.compressed := by
  let D i := (SparseExterior.logicalCell (data.placed i) (data.extra i) (data.field i)).directory
  let k i := (data.placed i).privateWires
  have placed : TypedBatch.PlacedRows pub src.compressed src.tasks src.count n (fun i => ⟨D i,k i,(data.field i).bytes⟩) := by
    refine ⟨?_,data.length ▸ src.typed.placed.cap⟩
    intro i hi belongs
    have receipt := src.typed.placed.task i hi belongs
    rw [data.source i hi belongs] at receipt
    exact receipt
  exact TypedRowsAt.ofSparseRows pub src.compressed src.tasks D k data.field src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
    src.typed.control data.extent placed data.paid

/-- The real logical input and physical bytes on the actual state preceding the
last typed writer. This can be passed to the positive packet theorem on every
native prefix, including every inconsistent claimed count or reported use. -/
theorem typedRows_on_arguments {n : ℕ} (x : Returns SignedPrep.arguments pub mac s m)
    (before : Returns SignedPrep.beforeTyped pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ (src : SparseCallInput pub parts.2.1.val.2.2) (data : SparseArgumentCells n src),
      ∃ rows : TypedRowsAt SparseExterior.driver n pub before.val.2.2,
        rows.cells=(fun i => SparseExterior.logicalCell (data.placed i) (data.extra i) (data.field i)) ∧
        rows.payload=(fun i => CellSparse.Packet.input
          (SparseExterior.logicalCell (data.placed i) (data.extra i) (data.field i)).directory (data.placed i).privateWires
          (data.field i).bytes) := by
  intro parts src data
  rw [beforeTyped_memory x before src]
  exact ⟨data.rows,rfl,rfl⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointSparseWindow.lean
section

/-! # Clock and sparse arguments at jointly reachable private-call boundaries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine BorderVNP.Cube ScheduleClock
open TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube.Tally
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)

local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
local notation "A" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)

/-- The complete joint input before the private calls. The independent report choices
need not agree with the subtotals that will be checked later. -/
abbrev JointPrefix := (u : Fin (R+1)) → (U u).Prefix id

/-- Replay exactly the true seven stages on the original physical pin spelling. -/
noncomputable abbrev visits {u} (localRun : (U u).Prefix id) :=
  let pin := (U u).pins localRun.1
  (SignedPrep.visitsEquiv id (U u).pub mac(u) pin.val.2.1 pin.val.2.2).symm localRun.2

/-- The actual post-route argument run, retaining constant installation, owner guesses,
reports and the task publisher, at its original memory and event stream. -/
noncomputable abbrev afterRoute {u} (p : (U u).Prefix id) :=
  let v := visits id U p
  SignedPrep.inputVisitsEquiv id (U u).pub mac(u) (TeamRows.ownedGroups dim box lanes selectors symbols)
    v.routing.val.2.1 v.routing.val.2.2 ⟨v.constants,v.owned,v.controls,v.reports,v.arguments⟩

private theorem prep_ticks {u} (p : (U u).Prefix id) :
    traceCost p.2.val.1 = traceCost (visits id U p).profile.val.1 + traceCost (visits id U p).routing.val.1 +
      traceCost (afterRoute id U p).val.1 := by
  let v := visits id U p
  have h := SignedPrep.cost id (U u).pub mac(u) v
  change traceCost ((SignedPrep.visitsEquiv id (U u).pub mac(u) _ _)
    ((SignedPrep.visitsEquiv id (U u).pub mac(u) _ _).symm p.2)).val.1 = _ at h
  rw [Equiv.apply_symm_apply] at h
  refine h.trans ?_
  simp only [v,afterRoute,SignedPrep.inputVisitsEquiv_val,Transmission.cost_append,Nat.add_assoc]

private theorem prep_after {u} (p : (U u).Prefix id) : p.2.val.2 = (afterRoute id U p).val.2 := by
  have states := SignedPrep.visitsEquiv_outState id (U u).pub mac(u) (visits id U p)
  simpa only [afterRoute,SignedPrep.inputVisitsEquiv_val,visits,Equiv.apply_symm_apply] using states

/-- The memory immediately after the fragment producer and typed-task constructor,
prior to installing the supplementary descriptors and the compressed field. -/
noncomputable def sparseMemory {u} (p : (U u).Prefix id) : Memory w :=
  let v := visits id U p
  let parts := (argumentVisitsEquiv (U u).pub mac(u) v.reports.val.2.1 v.reports.val.2.2).symm v.arguments
  parts.2.1.val.2.2

/-- Logical cells and compressed payloads at the point where the real task builder
published its directory. The private driver restores the occupied spans on these
same bytes. -/
structure SparseSource {u} (p : (U u).Prefix id) where
  /-- Native published tasks, RLE pointers and compressed-cell image at this cut. -/
  source : SparseCallInput (U u).pub (sparseMemory id U p)
  /-- Logical cell and original packed-call clock attached to each occupied native row. -/
  arguments : SparseArgumentCells (pub := (U u).pub) (m := sparseMemory id U p) n source

/-- The immutable reference data for the other teams can be fixed once per exterior.
This extension always uses the given team's actual returning preparation. -/
noncomputable def reference (ok : jointSupport id U) {u} (p : (U u).Prefix id) : JointPrefix id U :=
  Function.update (fun t => (ok t).some) u p

theorem reference_self (ok : jointSupport id U) {u} (p : (U u).Prefix id) :
    reference id U ok p u = p := Function.update_self ..

/-- Reindex an observation on a joint run to a locally returning preparation
without requiring any bound, allocation or source on an unfinishable prefix. -/
noncomputable def onLocal {f : ∀ u, (U u).Prefix id → Sort*} (ok : jointSupport id U)
    (read : ∀ a : JointPrefix id U, ∀ u, f u (a u)) {u} (p : (U u).Prefix id) : f u p :=
  reference_self id U ok p ▸ read (reference id U ok p) u

local notation3 (prettyPrint := false) "logicalCells(" d ")" => fun i =>
  SparseExterior.logicalCell ((SparseSource.arguments d).placed i)
    ((SparseSource.arguments d).extra i) ((SparseSource.arguments d).field i)
local notation3 (prettyPrint := false) "packetBytes(" d ")" => fun i =>
  CellSparse.Packet.input ((logicalCells(d) i).directory) ((SparseSource.arguments d).placed i).privateWires
    ((SparseSource.arguments d).field i).bytes

variable (used : Fin (R+1) → ℕ) (c : PhaseCharges)

/-- The other teams can be kept at their own true pre-call states when a local private
return is inspected. The clock pays the receipt of the original profile, the complete
argument writer and the discovered private calls. The finishing and reader bounds
apply to all local returning suffixes, including a zero-valued residue entry. -/
structure JointClock : Prop where
  early : ∀ (a : JointPrefix id U) u, let v := visits id U (a u)
    used u+traceCost ((U u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ c.core+c.before
  arguments : ∀ (a : JointPrefix id U) u, let input := afterRoute id U (a u)
    traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2 ≤ c.argumentsCalls
  finish : ∀ (a : JointPrefix id U) u, let p := (a u).2
    ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
      traceCost z.val.1 ≤ c.finish
  reader : ∀ (a : JointPrefix id U) u, let p := (a u).2
    ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
    ∀ v : Returns leadEntry (U u).pub mac(u) z.val.2.1 z.val.2.2, traceCost v.val.1 ≤ c.reader

/-- All genuine returning local continuations fit the physical residual clock on
this jointly supported exterior, including prefixes later rejected by a different team. -/
noncomputable def JointClock.window (ok : jointSupport id U) {limit : ℕ}
    (paid : c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ limit)
    (measured : JointClock id U used c) (u : Fin (R+1)) :
    SignedStageWindow id (U u).pub (U u).routines SparseExterior.driver n (U u).bank (U u).memory
      (U u).pins (used u) limit where
  tallyTicks := c.finish
  readerTicks := c.reader
  fitted b p := by
    let a : (U u).Prefix id := ⟨b,p⟩
    have front := measured.early (reference id U ok a) u
    have after := measured.arguments (reference id U ok a) u
    rw [reference_self] at front after
    dsimp only at front after
    have cp := prep_ticks id U a
    have mp := congrArg Prod.snd (prep_after id U a)
    change p.val.2.2 = (afterRoute id U a).val.2.2 at mp
    change traceCost p.val.1 = _ at cp
    change used u+traceCost ((U u).pins b).val.1+_+_ ≤ _ at front
    rw [cp,mp]
    omega
  tally b p := by
    let a : (U u).Prefix id := ⟨b,p⟩
    have cut := measured.finish (reference id U ok a) u
    rw [reference_self] at cut
    exact cut
  reader b x := by
    let e := expansionReturnEquiv (U u).pub mac(u) ((U u).pins b).val.2.1 ((U u).pins b).val.2.2
      epochPlacement groups A signedOccurrences
    obtain ⟨⟨p,q,z⟩,rfl⟩ := e.surjective x
    let a : (U u).Prefix id := ⟨b,p⟩
    have cut := measured.reader (reference id U ok a) u
    rw [reference_self] at cut
    exact cut q z

/-- A single complete public preparation at every other team suffices to identify this
team's physical compact call rows. Its positive continuation uses these actual bytes
and reconstructs their logical private cells at every returning pin and preparation. -/
theorem joint_sparse_continuation (ok : jointSupport id U) {limit : ℕ}
    (paid : c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ limit)
    (measured : JointClock id U used c)
    (source : ∀ a : JointPrefix id U, ∀ u, SparseSource id U (a u)) (u : Fin (R+1)) :
    ∃ C : PositiveContinuation id SparseExterior.driver n (U u).pub (U u).routines (U u).bank (U u).memory
      (U u).pins (used u) limit,
      ∀ b p, let data := onLocal id U ok source (u := u) ⟨b,p⟩
        (C.cells b p).cell = logicalCells(data) ∧ (C.cells b p).payload = packetBytes(data) := by
  let data (a : (U u).Prefix id) := onLocal id U ok source a
  have rows (a : (U u).Prefix id) := typedRows_on_arguments (visits id U a).arguments
    (SignedPrep.typedParts id (U u).pub mac(u) (visits id U a)).1 (data a).source (data a).arguments
  obtain ⟨C,h⟩ := exists_positive_continuation id (U u).pub (U u).routines SparseExterior.driver n
    (U u).bank (U u).memory (U u).pins (measured.window id U used c ok paid u) (fun b p => (rows ⟨b,p⟩).choose)
  exact ⟨C,fun b p => ⟨(h b p).1.trans (rows ⟨b,p⟩).choose_spec.1,(h b p).2.trans (rows ⟨b,p⟩).choose_spec.2⟩⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointSparseReadback.lean
section

/-! # Occupied signed inputs on every joint completion of the same local prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch BorderVNP.Cube ScheduleClock
open TeamContraction.ProcessorSlots CellMacro.Generator

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)

local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
variable {id U} in
/-- Signed input after expanding the actual sparse row at this global index. -/
noncomputable abbrev SparseSource.logicalAt {u} {p : (U u).Prefix id} (data : SparseSource id U p) (i : ℕ) :=
  SparseExterior.logicalCell (data.arguments.placed i) (data.arguments.extra i) (data.arguments.field i)

variable {id U} in
/-- Packed payload before expansion of the locally received sparse bank. -/
noncomputable abbrev SparseSource.bytesAt {u} {p : (U u).Prefix id} (data : SparseSource id U p) (i : ℕ) :=
  CellSparse.Packet.input (data.logicalAt i).directory (data.arguments.placed i).privateWires (data.arguments.field i).bytes

/-- Replay the actual argument and typed writers for this source all the
way to the local dispatch memory. -/
theorem SparseSource.generated {u} {p : (U u).Prefix id} (data : SparseSource id U p) :
    ∃ A : GeneratedCells SparseExterior.driver n (U u).pub p.2.val.2.2, A.cell=data.logicalAt ∧ A.payload=data.bytesAt := by
  let v := visits id U p
  let cut := SignedPrep.typedParts id (U u).pub mac(u) v
  obtain ⟨rows,read,wire⟩ := typedRows_on_arguments v.arguments cut.1 data.source data.arguments
  obtain ⟨A,ha,hp,_⟩ := signedPrep_generated id (U u).pub (U u).routines SparseExterior.driver n (U u).bank (U u).memory
    (U u).pins p.1 p.2 rows
  exact ⟨A,ha.trans read,hp.trans wire⟩

/-- Any two honest argument receipts at the same reached preparation
agree on every cell executed by its team. -/
theorem SparseSource.same_owned {u} {p : (U u).Prefix id} (d e : SparseSource id U p) (i : ℕ)
    (fit : i<(Frame.ofMemory (U u).pub p.2.val.2.2).count)
    (mine : readings p.2.val.2.2 ((Frame.ofMemory (U u).pub p.2.val.2.2).address i)=
      (Frame.ofMemory (U u).pub p.2.val.2.2).team) : d.logicalAt i=e.logicalAt i := by
  obtain ⟨A,ha,hp⟩ := d.generated id U
  obtain ⟨B,hb,hq⟩ := e.generated id U
  have eq := SparseExterior.owned_input_unique A B i fit mine (congrFun hp i) (congrFun hq i)
    (congrFun ha i) (congrFun hb i)
  exact (congrFun ha i).symm.trans (eq.trans (congrFun hb i))

variable (used : Fin (R+1) → ℕ) (c : PhaseCharges)

/-- One continuation implements the reached sparse cell on *every* joint
input, even though the scalar clock certificate for each local prefix was
obtained with one chosen completion on the other teams. -/
theorem joint_sparse_continuation_on_inputs (ok : jointSupport id U) {limit : ℕ}
    (paid : c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ limit)
    (measured : JointClock id U used c) (source : ∀ a : JointPrefix id U, ∀ u, SparseSource id U (a u))
    (u : Fin (R+1)) :
    ∃ C : PositiveContinuation id SparseExterior.driver n (U u).pub (U u).routines (U u).bank (U u).memory
      (U u).pins (used u) limit, ∀ a : JointPrefix id U, let f := Frame.ofMemory (U u).pub (a u).2.val.2.2
        ∀ i < f.count, readings (a u).2.val.2.2 (f.address i)=f.team →
          (C.cells (a u).1 (a u).2).cell i= (source a u).logicalAt i := by
  obtain ⟨C,read⟩ := joint_sparse_continuation id U used c ok paid measured source u
  refine ⟨C,?_⟩
  intro a f i hi here
  let d := onLocal id U ok source (a u)
  have native := congrFun (read (a u).1 (a u).2).1 i
  exact native.trans (SparseSource.same_owned id U d (source a u) i hi here)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedSparseTeams.lean
section

/-! # The supported signed teams read the exact sparse cells of every complete tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args pin w ext ∧
  preCallSupport (fun x u => (B x u).start) id ext}
local notation3 (prettyPrint := false) "bt(" x ", " u ")" => B ⟨Subtype.val x,(Subtype.property x).1⟩ u
local notation3 (prettyPrint := false) "U(" x ")" => fun u => BootedPinStart.start (bt(x,u))
local notation3 (prettyPrint := false) "used(" x ")" => fun u => BootedPinStart.used (bt(x,u))
local notation3 (prettyPrint := false) "logical(" src ")" => fun i => SparseExterior.logicalCell
  ((SparseSource.arguments src).placed i) ((SparseSource.arguments src).extra i) ((SparseSource.arguments src).field i)

/-- Select one true private continuation at each supported team. On all
joint preparations, regardless of later rejection or a zero scalar, its
dispatched cell at an owned ordinal is exactly the cell decoded from the
sparse packet prepared on that tuple. The same prefix may be compared
with any number of different complete tuples. -/
theorem exists_sparse_teams (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (charges : PhaseCharges)
    (fits : charges.core+charges.before+charges.argumentsCalls+charges.finish+charges.reader ≤ limit)
    (measured : ∀ x : X, JointClock id (U(x)) (used(x)) charges)
    (source : ∀ (x : X) (a : JointPrefix id (U(x))) u, SparseSource id (U(x)) (a u)) :
    ∃ next : (x : X) → (u : Fin (R+1)) →
      let b := bt(x,u)
      PositiveContinuation id SparseExterior.driver n (pub u) b.start.routines b.start.bank b.memory b.pins b.used limit,
    ∀ (x : X) (a : JointPrefix id (U(x))) u,
      let team := supportedTeam id B limit burst cap next x u
      let frame := Frame.ofMemory team.pub (team.postMemory (a u))
      ∀ i < frame.count, readings (team.postMemory (a u)) (frame.address i)=frame.team →
        (team.generated (a u)).cell i = (logical(source x a u)) i := by
  let ok (x : X) : jointSupport id (U(x)) :=
    (preCallSupport_iff (fun z u => (B z u).start) x.val x.property.1).mp x.property.2
  let candidate (x : X) (u : Fin (R+1)) :=
    joint_sparse_continuation_on_inputs id (U(x)) (used(x)) charges (ok x) fits (measured x) (source x) u
  refine ⟨fun x u => (candidate x u).choose,?_⟩
  exact fun x a u => (candidate x u).choose_spec a

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedNativeCalls.lean
section

/-! # The selected native sparse continuations and their readbacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args pin w ext ∧
  preCallSupport (fun x u => (B x u).start) id ext}
local notation3 (prettyPrint := false) "bt(" x ", " u ")" => B ⟨Subtype.val x,(Subtype.property x).1⟩ u
local notation3 (prettyPrint := false) "U(" x ")" => fun u => BootedPinStart.start (bt(x,u))
local notation3 (prettyPrint := false) "used(" x ")" => fun u => BootedPinStart.used (bt(x,u))
local notation3 (prettyPrint := false) "logical(" src ")" => fun i => SparseExterior.logicalCell
  ((SparseSource.arguments src).placed i) ((SparseSource.arguments src).extra i) ((SparseSource.arguments src).field i)

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2)≤burst)

universe u v

/-- A selected native continuation with its absolute boot bound and
the exact post-call readout certified for that continuation. -/
structure SelectedCalls (paidBound : Prop) {Continuations : Type u} (readback : Continuations → Prop) where
  /-- The original absolute boot times fit the deployed limit. -/
  paid : paidBound
  /-- The continuations selected on all genuinely productive exteriors. -/
  next : Continuations
  /-- The cell readback on every attained tuple for these same continuations. -/
  reads : readback next

private abbrev selectedBy {cost : Type v} {fits measured : cost → Prop}
    {continuations : Type u} {reads : continuations → Prop} (paid : Prop)
    (_ : ∀ c, fits c → measured c → ∃ k, reads k) := SelectedCalls paid reads

/-- Sparse sources of the actual complete tuples at the common physical boot. -/
abbrev NativeSources := ∀ (x : X) (p : JointPrefix id (U(x))) u, SparseSource id (U(x)) (p u)

/-- The selected family uses exactly the joint sparse team's native readback
predicate, on the prefix domain measured by the original boot. -/
abbrev NativeCalls (source : NativeSources id B) :=
  selectedBy (∀ x u, (B x u).used≤limit)
    (fun charges fits measured => exists_sparse_teams id B limit burst cap charges fits measured source)

/-- Select the continuations once, before inspecting any private result. -/
noncomputable def nativeCalls (source : NativeSources id B)
    (paid : ∀ v u, (B v u).used≤limit) (charges : PhaseCharges)
    (fits : charges.core+charges.before+charges.argumentsCalls+charges.finish+charges.reader≤limit)
    (measured : ∀ x : X, JointClock id (U(x)) (used(x)) charges) : NativeCalls id B limit burst cap source :=
  let checked := exists_sparse_teams id B limit burst cap charges fits measured source
  ⟨paid,checked.choose,checked.choose_spec⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSelectedContinuation.lean
section

/-! # The native continuation of a supported, booted team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (limit : ℕ)

/-- A physical continuation for each team in the actually supported exterior,
at the installed native routines and the original post-boot bank and memory. -/
def NativeNext : Type :=
  (x : {ext // PositiveExterior G args pin w ext ∧ preCallSupport (fun z u => (B z u).start) id ext}) →
  (u : Fin (R+1)) →
  let boot := B ⟨x.val,x.property.1⟩ u
  PositiveContinuation id SparseExterior.driver n (pub u)
    (TeamSiteEvents.macros (w := w) (siteLibrary SparseExterior.driver) (nativeClock n))
    boot.start.bank boot.memory boot.pins boot.used limit

variable (burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) (source : NativeSources id B)
    (calls : NativeCalls id B limit burst cap source)

/-- Read the continuation chosen together with its genuine sparse input rows. -/
noncomputable def nativeNext : NativeNext id B limit := calls.next

/-- The rows certified by the sparse team are attached to this literal continuation. -/
theorem nativeNext_eq : nativeNext id B limit burst cap source calls = calls.next := rfl

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointVisitCalls.lean
section

/-! # The private-call state at the end of an actual joint preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube TeamContraction CompactMachine CellMacro.Generator
open TeamContraction.ProcessorSlots

variable {R n w d b h K s : ℕ} (id : TableEntry d b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w)
local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines

/-- The original full pre-call return and its last argument visit have the
same register and memory contents. -/
theorem visits_state {u} (p : (U u).Prefix id) : p.2.val.2=(visits id U p).arguments.val.2 := by
  have eq := SignedPrep.visitsEquiv_outState id (U u).pub mac(u) (visits id U p)
  simpa only [visits,Equiv.apply_symm_apply] using eq

/-- The very same private-call trace starting from the last actual argument
visit, with the same returned bank, memory and instruction transcript. -/
def callAtArguments {u} (p : (U u).Prefix id)
    (call : Returns callOwnedCells (U u).pub mac(u) p.2.val.2.1 p.2.val.2.2) :
    let v := visits id U p
    Returns callOwnedCells (U u).pub mac(u) v.arguments.val.2.1 v.arguments.val.2.2 :=
  ⟨call.val, by rw [← visits_state id U p]; exact call.property⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedNativeSources.lean
section

/-! # Restoring the native source and its certified report and geometry together -/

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)

set_option maxHeartbeats 900000 in
/-- Retain the exact data chosen at the routed report and the evidence about
its marker rows, signed private width and published report. This operation is
defined on every original bare visit, including arbitrarily chosen reports. -/
noncomputable def PreparedHistoryDecoder.issuedSources
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (z : Bare) : Σ source : Inputs(z), Data z source :=
  decoder.issuedNative routed (fun a => Σ source : Inputs(a), Data a source) make z

/-- At a source tuple, all the original sparse inputs and the proofs about
the actual geometric arrays are recovered at once. -/
theorem PreparedHistoryDecoder.issuedSources_routed
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (f : Issued) : decoder.issuedSources routed Data make (front(f)) = make f :=
  decoder.issuedNative_routed routed (fun a => Σ source : Inputs(a), Data a source) make f

set_option maxHeartbeats 900000 in
/-- On the positive jointly supported part, the same family of inputs is
available before choosing a private continuation. The retained certificate
is indexed by these precise inputs and their reached team memories. -/
noncomputable def PreparedHistoryDecoder.supportedIssuedSources
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (x : {ext // PositiveExterior G args pin w ext ∧ active ext})
    (p : PinStart.JointPrefix id (fun u => (B ⟨x.val,x.property.1⟩ u).start)) :
    let z : Bare := ⟨⟨x.val,x.property.1⟩,p⟩
    Σ source : Inputs(z), Data z source :=
  decoder.issuedSources routed Data make ⟨⟨x.val,x.property.1⟩,p⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedIssuedFacts.lean
section

/-! # The issued-source observations on the positive continuation's actual prefix -/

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)


variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

/-- On the actual all-team pre-call tuple for any proposed report, the decoded
source index is that very proposal, after dropping the derived support proof. -/
theorem PreparedHistoryDecoder.issued_on_positive_prefix (f : Issued) :
    let s := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨s.1.val,s.1.property.1⟩,s.2⟩
    decoder.issuedEquiv routed z=f := by
  intro s z
  have pre := decoder.supported_bare_symm SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw
    size base fit B routed limit burst privateSize next f
  have original : z=(decode).symm f := pre
  change (decode) z=f
  rw [original,Equiv.apply_symm_apply]

/-- Keep a source-indexed certificate while reindexing authentic sparse tables
from the original routed prefix. The recovered evidence belongs to exactly the
same report and native source at which the private continuation will read. -/
noncomputable def PreparedHistoryDecoder.supportedIssuedFacts
    (Fact : Issued → (z : Bare) → Inputs(z) → Type*)
    (actual : ∀ f : Issued, Σ native : Inputs(front(f)), Fact f (front(f)) native)
    (f : Issued) :
    let data := fun (z : Bare) (s : Inputs(z)) => Fact (decoder.issuedEquiv routed z) z s
    let make : ∀ g : Issued, Σ n : Inputs(front(g)), data (front(g)) n := fun g =>
      ⟨(actual g).1,(congrArg (fun h => Fact h (front(g)) (actual g).1)
        ((decoder.issuedEquiv routed).apply_symm_apply g).symm).mp (actual g).2⟩
    let orig := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨orig.1.val,orig.1.property.1⟩,orig.2⟩
    let sampled := decoder.supportedIssuedSources routed data make orig.1 orig.2
    Fact f z sampled.1 := by
  intro data make orig z sampled
  exact (congrArg (fun g => Fact g z sampled.1)
    (decoder.issued_on_positive_prefix routed limit burst privateSize next f)).mp sampled.2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedFactFamily.lean
section

/-! # The native source family retained together with its issued facts -/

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)



set_option maxHeartbeats 1200000 in
/-- Select the booted native source from the same original packet that retains
the owner and placement evidence. This family is available before continuing. -/
noncomputable def PreparedHistoryDecoder.issuedNativeFamily
    (record : Issued → (z : Bare) → Inputs(z) → Type*)
    (packet : ∀ f : Issued, Σ native : Inputs(front(f)), record f (front(f)) native) : NativeSources id B :=
  let data := fun (z : Bare) (ss : Inputs(z)) => record (decoder.issuedEquiv routed z) z ss
  let make : ∀ f : Issued, Σ ns : Inputs(front(f)), data (front(f)) ns := fun f =>
    ⟨(packet f).1,(congrArg (fun g => record g (front(f)) (packet f).1)
      ((decoder.issuedEquiv routed).apply_symm_apply f).symm).mp (packet f).2⟩
  fun x p => (decoder.supportedIssuedSources routed data make x p).1

variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

set_option maxHeartbeats 1400000 in
/-- Recover the simultaneous stored data on the very same native family at
every selected supported positive prefix. -/
noncomputable def PreparedHistoryDecoder.issuedFamilyFacts
    (record : Issued → (z : Bare) → Inputs(z) → Type*)
    (packet : ∀ f : Issued, Σ native : Inputs(front(f)), record f (front(f)) native) (f : Issued) :
    let a := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨a.1.val,a.1.property.1⟩,a.2⟩
    record f z (decoder.issuedNativeFamily routed record packet a.1 a.2) :=
  decoder.supportedIssuedFacts routed limit burst privateSize next record packet f

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedLeadDigits.lean
section

/-! # Lead pin digits on the fixed source decoder -/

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)


/-- The prepared source inverse recovers the original lead pin on every
reported tuple. The physical lead reader uses precisely this vector when
it signs the terminal packet for a guarded completion. -/
theorem PreparedHistoryDecoder.supportedLeadDigits (f : Issued) :
    let found := decoder.supported limit burst privateSize next Route Report routed
    let z := found.val.symm f
    List.ofFn (z.2 0).1=List.ofFn ((G.jointGuess (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase)).symm f.1 0) := by
  obtain ⟨i,q,v,c,a⟩ := f
  exact (((decoder.supported limit burst privateSize next Route Report routed).property i q v c a).2 0).2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDecodedOwnerTables.lean
section

/-! # The controller's returned owner table on every recovered positive prefix -/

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

open CellDispatch

/-- Transfer each complete owner table read from the physical route's final argument RAM
to the exact supported returned prefix used by the private compiler. This preserves the count,
global numbering and every owned or unowned control row, including empty rows. -/
theorem PreparedHistoryDecoder.supported_owner_tables
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (C : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (C q) → Fin (R+1))
    (baseWord : (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) →
      Fin (R+1) → ℕ)
    (sourceRows : ∀ i q v claim (rows : Report i q v) u,
      let source := (routed i q claim).symm ⟨v,rows⟩
      OwnerTable (pub u) (source.2.2 u).val.2.2 ⟨u.val,baseWord ⟨i,q,v,claim,rows⟩ u,C q⟩
        (PositiveTeam.ownerWord (owner q v))) :
    let team := supportedTeam id B limit burst room next
    let prep := (decoder.supported limit burst room next Route Report routed).val
    ∀ (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) u,
      let z := prep.symm f
      OwnerTable (team z.1 u).pub ((team z.1 u).postMemory (z.2 u)) ⟨u.val,baseWord f u,C f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)) := by
  intro team prep f u
  obtain ⟨i,q,v,claim,rows⟩ := f
  let z := prep.symm ⟨i,q,v,claim,rows⟩
  have cut := (decoder.supported limit burst room next Route Report routed).property i q v claim rows
  have finalMemory := congrArg Prod.snd (congrArg Prod.snd ((cut.2 u).1))
  change OwnerTable (pub u) (z.2 u).2.val.2.2 _ _
  rw [finalMemory]
  exact sourceRows i q v claim rows u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenPostReportWords.lean
section

/-! # The signed control words read on each actual frozen report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

/-- The compacted directory and the words returned by the native fragment
launcher on this team's own report memory. -/
abbrev IssuedReportFrame {w : ℕ} (task : SignedTaskArena.Layout) (pub : Arg → Word w) (m : Memory w)
    (offsets ctl rows : ℕ) : Prop :=
  let out := readings m
  ∃ fr : FragmentDirectoryInput pub m,
    (FragmentRows.Layout.fromFrame (pub 0).val out).Fits w out ∧ fr.layout.count=rows ∧
    fr.bucket=task.fragments.bucket (fr.layout.stream out).length ∧ task.fragments.cells=fr.layout.cells ∧
    fr.layout.host.count=task.cube.cables ∧ fr.control=ctl ∧
    (∀ i : Fin 37, out (ctl+i.val)=task.controls i.val) ∧ FragmentRows.SparseGeometry task fr.layout offsets ctl

/-- Read the six post-report conditions directly from the compacted directory
at the returned memory. The row count is the one consumed by the native
fragment program. -/
theorem FragmentDirectoryInput.postReportWords {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    (fr : FragmentDirectoryInput pub m) (task : SignedTaskArena.Layout) {offsets ctl num : ℕ}
    (compacted : fr.layout.count=num) (cells : task.fragments.cells=fr.layout.cells)
    (cables : fr.layout.host.count=task.cube.cables)
    (controls : ∀ i : Fin 37, readings m (ctl+i.val)=task.controls i.val)
    (sparse : FragmentRows.SparseGeometry task fr.layout offsets ctl) (room : num ≤ task.cube.maxRows) :
    let head := (pub 0).val
    let out := readings m
    let actual := FragmentRows.Layout.fromFrame head out
    actual.Fits w out ∧ out (head+92)=ctl ∧ (∀ i : Fin 37, out (ctl+i.val)=task.controls i.val) ∧
      actual.host.count=task.cube.cables ∧ out (head+9)≤task.cube.maxRows ∧ out (head+11)=task.cube.cells := by
  intro head out actual
  have atFrame : fr.layout=actual := fr.loaded
  refine ⟨atFrame ▸ fr.fit, ?_, controls, atFrame ▸ cables, ?_, ?_⟩
  · exact (congrArg FragmentRows.Layout.control atFrame).symm.trans sparse.control
  · exact (congrArg FragmentRows.Layout.count atFrame).symm.le.trans (compacted.trans_le room)
  · exact (congrArg FragmentRows.Layout.cells atFrame).symm.trans cells.symm

end RoutingISA.Evaluator.ScheduleClock

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena
open TeamContraction TeamContraction.ProcessorSlots GeometryAdvice BorderVNP.Cube BorderVNP.Cube.Physical
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- On the chosen frozen task, the reserved row table contains all public
directory entries. Each returning visited report thus has its complete
fragment frame, including an empty compacted directory. -/
theorem JointSchedule.frozen_post_report_words (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
    (pp lp : ℕ → ℕ × ℕ) {offsets ctl R : ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n (b.physical.word n)) :
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    ∀ (u : Fin (R+1)) (p : (U u).Prefix task.id),
    let pub := (U u).pub
    let head := (pub 0).val
    let reported := (PinStart.visits task.id U p).reports.val.2.2
    let out := readings reported
    let actual := FragmentRows.Layout.fromFrame head out
    IssuedReportFrame task pub reported offsets ctl (dir.directory pp lp).length →
    actual.Fits (b.physical.word n) out ∧ out (head+92)=ctl ∧ (∀ i : Fin 37, out (ctl+i.val)=task.controls i.val) ∧
      actual.host.count=task.cube.cables ∧ out (head+9)≤task.cube.maxRows ∧ out (head+11)=task.cube.cells := by
  intro task u p pub head reported out actual receipt
  obtain ⟨fr,_,count,_,cells,cables,_,controls,geo⟩ := receipt
  exact fr.postReportWords task count cells cables controls geo
    ((dir.directory_length_le pp lp).trans (Nat.le_add_right dir.candidates (task.cube.header.d.choose 2)))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedIssuedReportFrame.lean
section

/-! # The issued report frame on the original frozen signed publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally ScheduleClock Packing GeometryAdvice
open TeamContraction TeamContraction.ProcessorSlots DiagonalTallyAllocation DiagonalTallyCellReports

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (u : Fin (R+1)) (active : (U u).Prefix a.id) {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {next : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin a.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    (slot : SlottedWriter a.cube dir pp lp pins (U u).pub slotted next host key sizes)
    {head : ℕ} (atHead : head=readings (U u).pub 0)
    {frame : BroadcastFrame} {old : Fin 81 → Word w} {gates bits off ell tail depth : ℕ}
    {history : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast a.cube.n a.cube.header.d a.cube.header.cap}
    {X : ℕ}

local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "vr" => visits a.id U active
local notation3 (prettyPrint := false) "fresh" => next+7*dir.candidates
local notation3 (prettyPrint := false) "live" => dir.teams*dir.sites
local notation3 (prettyPrint := false) "ordinary" => PackedHistoryCircuit.TerminalCells.signedGridOutputCount
  a.cube.cables a.cube.cells dir.entries live 37 tail
local notation3 (prettyPrint := false) "words" => ordinary+(2^depth+2^depth)
local notation3 (prettyPrint := false) "dest" => Allocation.dest fresh history.length gates words bits
local notation3 (prettyPrint := false) "ctl" => RoutingOutputs.controlsBase dest a.cube.cables a.cube.cells dir.entries live
local notation3 (prettyPrint := false) "offsets" => (RoutingOutputs.bases dest a.cube.cables a.cube.cells dir.entries).ends
local notation3 (prettyPrint := false) "rows" => (dir.directory pp lp).length
local notation3 (prettyPrint := false) "installed" => Directory.ISA.publish slotted head next (dir.directory pp lp)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

include atHead slot in
/-- Apply the arbitrary-prefix opening on the same publisher that ran at
this team. The frozen packet includes the two marked banks after its
ordinary sections. Its native slot pointer, size and endpoints all come
from the returned source before the report was guessed. -/
theorem issued_from_pinned_writer
    (room : SignedPrep.PinnedRawInput (ar:=a.cube) (D:=dir) (pp:=pp) (lp:=lp) («pub»:=pub)
      (slotted:=slotted) (base:=next) frame old fresh gates words bits off ell ctl history claims pad raw R X)
    {inputs guesses readerGates : ℕ} (endFits : a.endAddress w inputs guesses readerGates < 2^w)
    {L : ReportLayout} {cs : List (ReportCell L)} {cur : ReportCursor} {description : ℕ} {bl : CellBanks.Layout}
    (seed : PreparedReportInput pub (vr).controls.val.2.2 cs cur description)
    (alloc : ReportAllocation a.before a.after bl L cs cur) (bank : bl.bankStart=a.cube.cellBank)
    (opening : ∀ prof gateBound outputs outWidth suffix query guess read : ℕ,
      dest=Allocation.dest fresh prof gateBound outputs outWidth →
      a.cube.header.header=Allocation.stop fresh prof gateBound outputs outWidth w →
      PackedHistoryCircuit.TerminalCells.signedGridOutputCount a.cube.cables a.cube.cells dir.entries live 37 suffix ≤ outputs →
      a.endAddress w query guess read < 2^w → readings slotted (head+8)=next →
      rows+a.cube.header.d.choose 2 ≤ a.cube.maxRows →
      LabelIndex.Endpoints (LabelIndex.layout head (readings installed)) (readings installed) →
      ∀ {b : CellBanks.Layout} {l : ReportLayout} {cells : List (ReportCell l)} {cursor : ReportCursor} {desc : ℕ},
        PreparedReportInput pub (vr).controls.val.2.2 cells cursor desc →
        ReportAllocation a.before a.after b l cells cursor → b.bankStart=a.cube.cellBank →
        IssuedReportFrame a pub (vr).reports.val.2.2 offsets ctl rows) :
    IssuedReportFrame a pub (vr).reports.val.2.2 offsets ctl rows ∧ rows ≤ a.cube.maxRows := by
  have count : rows+a.cube.header.d.choose 2 ≤ a.cube.maxRows := room.records
  refine ⟨?_,(Nat.le_add_right ..).trans count⟩
  apply opening history.length gates words bits tail inputs guesses readerGates rfl
    (congrArg CubeHeaderInstall.Inputs.header room.geometry) (Nat.le_add_right ..) endFits _ count _ seed alloc bank
  · rw [atHead]
    exact slot.pointers.1
  · rw [atHead]
    exact room.labels.endpoints

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

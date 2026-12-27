-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalPositiveCoreAbsent
import OAI.Computability.BorderVNP.DiagonalCompletedReader
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalRegisteredHostScan
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.CellScanCost
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalPositiveUncheckedCores.lean
section

/-! # Passing private native weights force all original cell guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open RoutingISA.Evaluator RoutingISA.CompactMachine DiagonalTallyCellReports VPVNP.BurstRAM
open scoped Classical BigOperators

variable {D C ns ne np n d blocks b h K s T w order : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))
    (q : Routed (b:=b) (s:=s) owners)
local notation3 "size" => placedSize N state
variable (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {layout : Fin T → ReportLayout} (ss : ∀ u,List (AssignedCell (layout u)))

/-- Identify every original finite cell with the actual received owned row
at its native team. The table and the bank include its guessed internal
wires, retained-site staging and addressed path supply. -/
structure OriginalRows where
  /-- Actual local report ordinal at the native owner. -/
  atRow : Fin C → Σ u : Fin T,Fin (ss u).length
  directory : ∀ c, ((ss (atRow c).1).get (atRow c).2).initial=
    FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program) c.val (reports c)
  coreBank : ∀ c, ((ss (atRow c).1).get (atRow c).2).pre=
    bank N cell c size (privateWires N cell size c (raw c)) (privateStaging N cell size c (raw c))
      (pathSupply N cell edgeID portID owners slot ports q c)
  unsigned : ∀ c,((ss (atRow c).1).get (atRow c).2).initial.SignFree

variable (image : OriginalRows N cell siteID edgeID portID state owners slot ports owner reports q raw ss)
    (ho : ∀ v,owner (siteID v)=(cell v).val) (hin : ∀ v,(state v).program.incoming=incoming N v)
    (schema : ∀ v,(state v).program.Schema) (locality : ∀ v,(state v).program.Local)
    (relative : ∀ v,(state v).program.RelativeBoxes)

local notation3 "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports
local notation3 "dir" c => FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program) (Fin.val c) (reports c)
local notation3 (prettyPrint := false) "before" c => bank N cell c size (privateWires N cell size c (raw c)) (privateStaging N cell size c (raw c))
  (pathSupply N cell edgeID portID owners slot ports q c)

include ho hin schema locality relative in
/-- Failure is preserved on every possible byte suffix at the actual ordinal. -/
theorem OriginalRows.absent_tail (c : Fin C) (bad : (dir c).guardedObservations (lookup (before c))=none) :
    let j := image.atRow c
    let A := (ss j.1).get j.2
    ∀ tail,A.initial.guardedObservations (lookup (A.pre++tail))=none := by
  intro j A tail
  change ((ss (image.atRow c).1).get (image.atRow c).2).initial.guardedObservations
    (lookup (((ss (image.atRow c).1).get (image.atRow c).2).pre++tail))=none
  rw [image.directory c,image.coreBank c]
  exact (FinalCell.finite_guarded_tail N cell c siteID edgeID portID owner state (reports c) ho hin schema
    locality relative _ _ _ tail).trans bad

include ho hin schema locality relative in
/-- At a failed original cell no actual clocked validator can return, for
either sign and for any received report digits. -/
theorem OriginalRows.no_return (c : Fin C) (bad : (dir c).guardedObservations (lookup (before c))=none) :
    let j := image.atRow c
    let A := (ss j.1).get j.2
    0<w → A.initial.ProfileWidths →
    (∀ x : Fin A.report.tailWidth → Bool,FiniteDiagonal.CellTrace.Copied.FitsClock A.augmented w order A.privateWires
      (A.boundary++List.ofFn x)) →
    ∀ (r : ReportCell (layout j.1)), r.bits.length=A.report.tailWidth → ∀ ret,¬ A.Returns w order r ret := by
  intro j A hw profile clock r len ret
  exact A.no_return (image.unsigned c) (OriginalRows.absent_tail N cell siteID edgeID portID state owners slot ports owner reports q raw ss image ho hin schema locality relative c bad) hw profile clock r len ret

variable {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO} {Prefix : Fin T → Type}
    {pub : Fin T → RoutingISA.Arg → Word w} {mem : ∀ u,Prefix u → Memory w}
    {cells : ∀ u a,GeneratedCells gen order (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem cells pre) (z : J.Private)
    (r : NativeReports ss) (physical : J.ReportImage z ss r)

include image physical ho hin schema locality relative in
/-- Recover all original compact guards from the true positive product.
The supplied pin condition is checked by the native control visits before
the report-stage state exists. Failed original cells have zero local weight
on every proposed report, including otherwise valid subtotal headers. -/
theorem OriginalRows.guarded_of_nonzero (pins : Path.Pins N cell slot (rawPath N cell edgeID state owners q raw))
    (weight : J.privateWeight z ≠ 0) : guard q raw := by
  refine ⟨pins,?_⟩
  intro c
  let j := image.atRow c
  let A := (ss j.1).get j.2
  let row := (r j.1).val.get (Fin.cast (assignedRows_length (r j.1)).symm j.2)
  cases obs : (dir c).guardedObservations (lookup (before c)) with
  | some os => exact ⟨os,rfl⟩
  | none =>
    have zero : A.reportWeight row=0 := A.reportWeight_zero (image.unsigned c)
      (OriginalRows.absent_tail N cell siteID edgeID portID state owners slot ports owner reports q raw ss image ho hin schema locality relative c obs) row
    have nonzero := (Finset.prod_ne_zero_iff.mp weight) (physical.number ⟨j.1,j.2⟩) (Finset.mem_univ _)
    rw [physical.directory,physical.privateBits,physical.external,← List.append_assoc] at nonzero
    exact (nonzero zero).elim

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveCoreReceived.lean
section

/-! # Original private banks at their physical report ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open DiagonalTallyCellReports
open scoped Classical

/-- The owned rows in native visitation order, with their published global cell
numbers. Empty teams and cells with empty bundle inventories are included. -/
structure ReceivedRows {T : ℕ} (layout : Fin T → ReportLayout) (C : ℕ) where
  /-- The physically published compact report rows of each team. -/
  cells : ∀ u, List (ReportCell (layout u))
  /-- The global numeral for every compact team-local ordinal. -/
  order : (Σ u : Fin T, Fin (cells u).length) ≃ Fin C
  number : ∀ u i, ((cells u).get i).number=(order ⟨u,i⟩).val

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "size" => placedSize N state
local notation3 "guessed" c => privateWires N cell size c (raw c)
local notation3 "staged" c => privateStaging N cell size c (raw c)
local notation3 "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)

/-- Native addresses of all report count bits at the team which visits the cell. -/
noncomputable def ReceivedRows.countReports (c : Fin C) : List (List ℕ) :=
  let l := layout (R.order.symm c).1
  countFields (FinalCell.countBase N key progs c.val) l.gadgets l.countWidth

local notation3 "fields" => R.countReports N cell state
local notation3 "initial" c => FinalCell.directory owner N key siteID edgeID portID progs (Fin.val c) (fields c)

/-- Attach the routed supply and the original private bank to the physical row.
The observation payload uses the actual guard result even before acceptance
has been checked. -/
noncomputable def ReceivedRows.assignedAt (u : Fin T) (i : Fin (R.cells u).length) : AssignedCell (layout u) :=
  let c := R.order ⟨u,i⟩
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  FinalCell.assignedReport N key c.val siteID edgeID portID owner progs ((R.cells u).get i)
    ((guessed c) ∘ Fin.cast widths.1) ((staged c) ∘ Fin.cast widths.2.1)
    ((supplied c) ∘ Fin.cast widths.2.2) (bottom c)
    (((initial c).guardedObservations (lookup (originalBank c))).getD [])

local notation3 "row" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The directory is assembled at the published global number of this very row. -/
theorem ReceivedRows.assignedAt_directory (u : Fin T) (i : Fin (R.cells u).length) :
    (row u i).initial=initial (R.order ⟨u,i⟩) := by
  simp only [assignedAt,FinalCell.assignedReport,countReports,Equiv.symm_apply_apply]

/-- The compact validator receives the original guessed, staged and supplied
bits consecutively, with precisely the same ordering under the native numeral. -/
theorem ReceivedRows.assignedAt_pre (u : Fin T) (i : Fin (R.cells u).length) :
    (row u i).pre=originalBank (R.order ⟨u,i⟩) := by
  let c := R.order ⟨u,i⟩
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  let g := (guessed c) ∘ Fin.cast widths.1
  let a := (staged c) ∘ Fin.cast widths.2.1
  let x := (supplied c) ∘ Fin.cast widths.2.2
  change List.ofFn (Fin.append g a) ++ List.ofFn x=originalBank c
  rw [List.ofFn_fin_append,List.append_assoc]
  exact FinalTies.bank_nat N cell c progs (guessed c) (staged c) (supplied c)

/-- A successful original guard supplies the actual observation list in the
received cell, including the case of a successful empty observation list. -/
theorem ReceivedRows.assignedAt_observed (u : Fin T) (i : Fin (R.cells u).length)
    (passed : ∃ os, (initial (R.order ⟨u,i⟩)).guardedObservations
      (lookup (originalBank (R.order ⟨u,i⟩)))=some os) :
    (row u i).initial.guardedObservations (lookup (row u i).pre)=some (row u i).observations := by
  obtain ⟨os,ok⟩ := passed
  rw [R.assignedAt_directory,R.assignedAt_pre,ok]
  change some os=some (((initial (R.order ⟨u,i⟩)).guardedObservations
    (lookup (originalBank (R.order ⟨u,i⟩)))).getD [])
  rw [ok]
  rfl

/-- All physical private assignments on one team, in the visit order of
its frozen report rows. -/
noncomputable def ReceivedRows.assigned (u : Fin T) : List (AssignedCell (layout u)) :=
  List.ofFn (row u)

local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The native report-stage input is exactly the immutable row list on which
the assignment was constructed. -/
theorem ReceivedRows.assigned_report (u : Fin T) :
    (allRows u).map AssignedCell.report=R.cells u := by
  simp [assigned,assignedAt,FinalCell.assignedReport,List.map_ofFn,Function.comp_def]

/-- Every original cell occurs once at its actual local ordinal. This
receipt is defined on arbitrary original banks, including failed guards. -/
noncomputable def OriginalRows.ofReceived (unsigned : ∀ v,(state v).program.SignFree) :
    OriginalRows N cell siteID edgeID portID state owners slot ports owner fields q raw allRows := by
  let ordinal (c : Fin C) : Σ u : Fin T, Fin (allRows u).length :=
    let j := R.order.symm c
    ⟨j.1,Fin.cast (List.length_ofFn (f:=row j.1)).symm j.2⟩
  have dir (c : Fin C) : ((allRows (ordinal c).1).get (ordinal c).2).initial=initial c := by
    let j := R.order.symm c
    have h := R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
    change (row j.1 j.2).initial=initial (R.order j) at h
    rw [show R.order j=c from R.order.apply_symm_apply c] at h
    simpa [ordinal,ReceivedRows.assigned,j] using h
  refine ⟨ordinal,dir,?_,?_⟩
  · intro c
    let j := R.order.symm c
    have h := R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
    change (row j.1 j.2).pre=originalBank (R.order j) at h
    rw [show R.order j=c from R.order.apply_symm_apply c] at h
    simpa [ordinal,ReceivedRows.assigned,j] using h
  · intro c
    rw [dir c]
    exact sortedDirectory_signFree N key siteID edgeID portID owner progs c.val (fields c) unsigned

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedCoreSound.lean
section

/-! # Soundness on every physically assigned row before the private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellMacro.Generator
open RoutingISA.Evaluator DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T dim digits word input : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (v : PinnedRaw (s:=s) N cell state owners slot)
    {id : TableEntry n b h K s → ℕ} {gen : Fragment IO} (A : UncheckedCandidate id gen input word T dim digits)
    (R : ReceivedRows A.layout C)
    (same : A.assigned = R.assigned N cell siteID edgeID portID state owners slot ports owner bottom v.1.val v.2)
    (stored : ∀ x, owner (siteID x)=(cell x).val)
    (schema : ∀ x, (state x).program.Schema) (locality : ∀ x, (state x).birth.Local)
    (relative : ∀ x, (state x).program.RelativeBoxes) (sign : ∀ x, (state x).program.SignFree)

include same stored schema locality relative sign in
/-- A nonzero product on arbitrary proposed report/tally fields forces every
original signed directory to have passed. Only the actual received-cell order
is required, and the hypothesis holds before the local reports have been
screened. Both endpoint padding tests come from the stored routed assignment. -/
theorem ReceivedRows.guarded_of_privateWeight (r : NativeReports A.assigned) (claim : Fin (T*dim*digits) → Bool)
    (weight : (A.joined r claim (A.candidate r claim).1).privateWeight (A.candidate r claim).2 ≠ 0) :
    GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) v.1.val v.2 := by
  have rows : OriginalRows N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state)
      v.1.val v.2 A.assigned := by
    rw [same]
    exact OriginalRows.ofReceived R N cell siteID edgeID portID state owners slot ports owner bottom v.1.val v.2 sign
  exact OriginalRows.guarded_of_nonzero N cell siteID edgeID portID state owners slot ports owner
    (R.countReports N cell state) v.1.val v.2 A.assigned rows stored (fun x => (state x).size) schema
    (fun x => (state x).retention.locality (locality x)) relative
    (A.joined r claim (A.candidate r claim).1) (A.candidate r claim).2 r (A.image r claim)
    ((routedPins_iff N cell edgeID state owners slot v.1.val v.2).mp v.1.property) weight

section

variable {N} {teamsPred : ℕ} (B : CoreDirectory N n d blocks b h K teamsPred)
    (pin : Ports bits) (reportedOwner : Fin B.siteRows → ℕ) (originalBundles : Fin B.cells → List Bundle)
    (physical : ∀ x, reportedOwner (B.siteID x) = (B.cell x).val)
    (legal : ∀ x, (B.programs x).birth.Local ∧ (B.programs x).program.Schema ∧
      (B.programs x).program.RelativeBoxes ∧ (B.programs x).program.SignFree)

include physical in
/-- The normalized source guard and the received guard have identical
acceptance on every proposed private bank, before checking its report. -/
theorem CoreDirectory.guard_iff_received (v : B.Route s × B.Bank) (reports : Fin B.cells → List (List ℕ)) :
    B.Guard pin v ↔ GuardedCores N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
      pin reportedOwner reports v.1.val v.2 :=
  guardedCores_congr_occupied N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin
    B.owner reportedOwner (fun x => (B.owner_site x).trans (physical x).symm)
    (fun _ => []) reports v.1.val v.2

include physical legal in
/-- A native nonzero product on the physically received rows forces the
fixed source guard, even if an empty published owner row was malformed or
the visiting team's count-field addresses depended on its chosen schedule. -/
theorem CoreDirectory.receivedSound (v : B.Route s × B.Bank)
    (A : UncheckedCandidate id gen input word (teamsPred+1) dim digits)
    (R : ReceivedRows A.layout B.cells)
    (same : A.assigned = R.assigned N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
      pin reportedOwner originalBundles v.1.val v.2)
    (r : NativeReports A.assigned) (claim : Fin ((teamsPred+1)*dim*digits) → Bool)
    (weight : (A.joined r claim (A.candidate r claim).1).privateWeight (A.candidate r claim).2 ≠ 0) : B.Guard pin v := by
  have actual := R.guarded_of_privateWeight N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin
    reportedOwner originalBundles v A same physical (fun x => (legal x).2.1) (fun x => (legal x).1)
    (fun x => (legal x).2.2.1) (fun x => (legal x).2.2.2) r claim weight
  exact (B.guard_iff_received pin reportedOwner physical v (R.countReports N B.cell B.programs)).mpr actual

end

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveCoreDirectories.lean
section

/-! # Enumerating the original cell banks from the compact native report directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open RoutingISA TypedTaskBuilder DiagonalTallyCellReports ReportDirectory Packing.BundleDirectory
open Packing.BottomReports CellSparse
open scoped Classical

variable {T C : ℕ} (layout : Fin T → ReportLayout)
    (d : Fin T → Packing.BundleDirectory.Layout) (rows : Fin T → CellControlRows.Layout)
    (host : ∀ u, Fin (d u).bundles → Fin (d u).cells) (source : ∀ u, Fin (d u).bundles → ReportBundle)
    (prior : Fin T → ℕ → ℕ) (digits : ∀ u, ℕ → Fin (layout u).gadgets → Fin (layout u).countWidth → Bool)
    (team : Fin C → Fin T)
    (size : ∀ u,(rows u).cells=C) (nativeTeam : ∀ u,(rows u).team=u.val)
    (stored : ∀ u (c : Fin C),(rows u).owner (grouped (d u) (host u) (source u) (prior u)) c.val=(team c).val)

local notation3 "middle" u => grouped (d u) (host u) (source u) (prior u)
local notation3 "directory" u => directoryCells (d u) (rows u) (layout u) (host u) (source u) (middle u) (digits u)

private theorem atDirectory (u : Fin T) (i : Fin (directory u).length) :
    (directory u).get i = directoryCell (d u) (rows u) (layout u) (host u) (source u)
      (middle u) (digits u) (globalCell (rows u).toLayout (middle u) i.val) :=
  List.get_ofFn _ i

private noncomputable def localOrder (u : Fin T) :
    Fin (directory u).length ≃ {c : Fin C // team c=u} := by
  refine (finCongr (List.length_ofFn)).trans ((ownedOrder (rows u).toLayout (middle u)).symm.trans
    (Equiv.subtypeEquiv (finCongr (size u)) ?_))
  intro j
  change (rows u).owner (middle u) j.val=(rows u).team ↔ team (Fin.cast (size u) j)=u
  rw [nativeTeam u,← Fin.val_inj,← stored u (Fin.cast (size u) j)]
  rfl

/-- The actual marker-free grouped directory and compact native owner scan
enumerate every original cell exactly once, using their global cell numbers.
Only the stored owner words and team frame numbers enter this proof. -/
noncomputable def ofDirectories : ReceivedRows layout C where
  cells := fun u => directory u
  order := (Equiv.sigmaCongrRight (localOrder layout d rows host source prior digits team size nativeTeam stored)).trans
    (Equiv.sigmaFiberEquiv team)
  number := by
    intro u i
    have lim : i.val < (rows u).before (middle u) (rows u).cells := by
      simpa only [directoryCells,List.length_ofFn] using i.isLt
    change ((directory u).get i).number=(localOrder layout d rows host source prior digits team size nativeTeam stored u i).val.val
    rw [atDirectory layout d rows host source prior digits u i]
    change globalCell (rows u).toLayout (middle u) i.val=_
    rw [globalCell,dite_eq_left lim]
    rfl

local notation3 "received" => ofDirectories layout d rows host source prior digits team size nativeTeam stored

/-- The grouped native directory presents this cell on its actual owning team. -/
theorem ofDirectories_owner (u : Fin T) (i : Fin ((received).cells u).length) :
    team ((received).order ⟨u,i⟩)=u :=
  (localOrder layout d rows host source prior digits team size nativeTeam stored u i).property

/-- At its global numeral the emitted row has precisely the stable filter of
all original bundle source ordinals, even if the filter is empty. -/
theorem ofDirectories_bundles (u : Fin T) (i : Fin ((received).cells u).length) :
    (((received).cells u).get i).bundles =
      (sourceRows (host u) ((received).order ⟨u,i⟩).val).map (source u) := by
  rw [← (received).number u i]
  change ((directory u).get i).bundles=(sourceRows (host u) ((directory u).get i).number).map (source u)
  rw [atDirectory layout d rows host source prior digits u i]
  rfl

/-- On the actual one-copy physical payload, the stable group has exactly the
marked copy count required by the native private validator. Its uses may be
resampled on any candidate report tape. -/
theorem ofDirectories_useCount (u : Fin T) (i : Fin ((received).cells u).length)
    (bundle : Fin (d u).bundles → Bundle) (body : Fin (d u).bundles → List Factor)
    (bank : Fin (d u).bundles → ℕ → Bool)
    (payload : ∀ j,source u j=physicalBundle (bundle j).header (body j) (bundle j).factors (bank j))
    (tape : ℕ → Bool) (offset : ℕ) :
    ((tapeBundles tape offset (((received).cells u).get i).bundles).map ReportBundle.useCount).sum=
      (((sourceRows (host u) ((received).order ⟨u,i⟩).val).map bundle).map Bundle.useBits).sum := by
  rw [ofDirectories_bundles]
  simp only [tapeBundles_useCount,List.map_map,Function.comp_def,payload,physicalBundle,ReportBundle.useCount,
    positions_length,Bundle.useBits]

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveGuardedReports.lean
section

/-! # Passing native reports of every genuinely guarded original routed core -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Filter Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports TeamScales
open scoped Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Source and size hypotheses for the actual retained, owner-numbered
directories and the genuine bottom bundles in each frozen received row. -/
structure ReceivedBounds {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
    {layout : Fin T → ReportLayout} (R : ReceivedRows layout C) (N : Network D P bits)
    (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    (M E Z high table rows digitBound : ℕ) : Prop where
  ownerID : ∀ v,owner (siteID v)=(cell v).val
  incoming : ∀ v,(state v).program.incoming=Packing.Inherited.incoming N v
  schema : ∀ v,(state v).program.Schema
  locality : ∀ v,(state v).program.Local
  relative : ∀ v,(state v).program.RelativeBoxes
  unsigned : ∀ v,(state v).program.SignFree
  publicLoad : ∀ c : Fin C,Shortening.localRecords N false (fun v => (state v).program.staticNodes)
    (fun v => (state v).program.expandedLoad) (fun v => (cell v).val=c.val) ≤ M
  expandedLoad : ∀ c : Fin C,Shortening.localRecords N true (fun v => (state v).program.staticNodes)
    (fun v => (state v).program.expandedLoad) (fun v => (cell v).val=c.val) ≤ M
  gadgetCount : ∀ u,(layout u).gadgets ≤ M+1
  countWidth : ∀ u,(layout u).countWidth ≤ M+1
  widthBound : ∀ u,(layout u).countWidth ≤ digitBound
  digitFit : ∀ u,M < 2^(layout u).countWidth
  space : ∀ u,3*M+(layout u).gadgets*(layout u).countWidth ≤ E
  scalars : ∀ v,(state v).program.ScalarBound Z
  rowSize : ∀ v,(state v).program.RowBound rows
  tableSize : ∀ v,(state v).program.TableBound table
  split : ∀ v,(state v).program.SplitFields (4*(M+E+1)^3) high
  ids : ∀ u i v, v ∈ FinalCell.sites siteID owner (R.order ⟨u,i⟩).val →
    ∀ fs∈(state v).program.boxes,∀ f∈fs,f.IDRange (layout u).gadgets
  retained : RetainedBirths N (fun v => (cell v).val) (fun v => (state v).program) siteID host bundle
  unique : ∀ c,(origins c).Nodup
  belongs : ∀ c j,j ∈ origins c → (cell (host j)).val=c.val
  copies : ∀ c j,j ∈ origins c → 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride
  uses : ∀ u i,(((R.cells u).get i).bundles.map ReportBundle.useCount).sum =
    (((origins (R.order ⟨u,i⟩)).map bundle).map Bundle.useBits).sum

/-- After the true native core guards pass, every real cell in its owner's
native report batch is passing. The private time bound applies to all
proposed report spellings and the radius and word-width schedule is uniform
over the core, the padding, and the choice of route. -/
theorem eventually_guarded_reports (table rows B j coeff k : ℕ) (enough : 9≤rows) :
    ∃ ω : ℝ,0<ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1≤r → (r:ℝ)≤2^((order:ℝ)^ω) → M≤TeamScales.width order (1/5) → E≤TeamScales.width order (1/4) →
      0<w → w≤order → high.size+1≤B*(logWidth r order+1)^j → 3*M+Z≤4*(M+E+1)^3 →
      ∀ {T C D ns ne np n d blocks b h K s : ℕ} {P J Team : Type} [Fintype P] [Fintype J]
        {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
        (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
        (portID : P ↪ Fin np) (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
        (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits) (owner : Fin ns → ℕ)
        (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J),
      ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows (coeff*(logWidth r order+1)^k) →
      ∀ (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool),
      GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) q raw →
      ∀ u A, A ∈ R.assigned N cell siteID edgeID portID state owners slot ports owner (fun c => (origins c).map bundle)
        q raw u → A.Passing w order := by
  obtain ⟨ω,pos,event⟩ := FinalCell.eventually_retained_passing table rows B j coeff k enough
  refine ⟨ω,pos,?_⟩
  filter_upwards [event] with order valid
  intro r M E w Z high hr hω hM hE hw hwn bound size T C D ns ne np n d blocks b h K s P J Team instP instJ
    bits layout R N cell siteID edgeID portID state owners slot ports owner host bundle origins good q raw guard u A inList
  let bottom := fun c => (origins c).map bundle
  let key := fun v => (cell v).val
  let progs := fun v => (state v).program
  let row := R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
  change A ∈ List.ofFn (row u) at inList
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
  let c := R.order ⟨u,i⟩
  let widths := FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.1
  let a := privateStaging N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.2.1
  let x := pathSupply N cell edgeID portID owners slot ports q c ∘ Fin.cast widths.2.2
  have sg := sortedDirectory_signFree N key siteID edgeID portID owner progs c.val
    (countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth) good.unsigned
  have observed := R.assignedAt_observed N cell siteID edgeID portID state owners slot ports owner bottom q raw u i (guard.2 c)
  have pre : CellAddresses.bank N key c.val (fun v => (progs v).size) g a x = (row u i).pre := by
    change List.ofFn g ++ (List.ofFn a ++ List.ofFn x)=List.ofFn (Fin.append g a)++List.ofFn x
    rw [List.ofFn_fin_append,List.append_assoc]
  exact valid r M E w Z high hr hω hM hE hw hwn bound size N key siteID edgeID portID owner progs c.val
    ((R.cells u).get i) host bundle (origins c) good.ownerID good.incoming good.schema good.locality good.relative
    (good.publicLoad c) (good.expandedLoad c) (good.gadgetCount u) (good.countWidth u) (good.widthBound u)
    (good.digitFit u) (good.space u) (fun v _ => good.scalars v) (fun v _ => good.rowSize v) good.tableSize good.split
    (good.ids u i) good.retained (good.unique c) (good.belongs c) (good.copies c) (good.uses u i)
    g a x (row u i).observations sg (pre.symm ▸ observed)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEmittedReceivedNumber.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The original global number of every received compact ordinal -/

namespace Cube.Physical.NativeAssignments

open DiagonalTallyCellReports

/-- Reindexing an emitted array by its true length recovers the received row number at the
same natural ordinal. -/
theorem ReceivedRows.emittedNumber {T C n : ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (u : Fin T) (size : n=(R.cells u).length) (number : Fin n → Fin C) (global : ℕ → ℕ)
    (read : ∀ j, (number j).val=global j.val)
    (scheduled : ∀ j, number j=R.order ⟨u,Fin.cast size j⟩) :
    ∀ i : Fin (R.cells u).length, (R.cells u)[i].number=global i.val := by
  intro i
  let j := Fin.cast size.symm i
  have ij : Fin.cast size j=i := Fin.ext rfl
  have row := scheduled j
  rw [ij] at row
  exact (R.number u i).trans ((congrArg Fin.val row).symm.trans (read j))

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalReceivedLedgerOrder.lean
section

/-! # The signed operand order on the actual compact native report table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports

variable {T C : ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (owner : Fin C → Fin T) (stored : ∀ j, owner (R.order j) = j.1)

/-- Restrict the joint physical cell enumeration to the records visited by
one processor, in their actual memory order. -/
noncomputable def compactOrder (t : Fin T) :
    Fin (R.cells t).length ≃ {c : Fin C // owner c=t} := Equiv.ofBijective
  (fun i => ⟨R.order ⟨t,i⟩,stored ⟨t,i⟩⟩) (by
    constructor
    · intro i j eqn
      exact heq_iff_eq.mp ((Sigma.mk.inj_iff.mp (R.order.injective (congrArg Subtype.val eqn))).2)
    · rintro ⟨c,owned⟩
      obtain ⟨⟨v,i⟩,sameCell⟩ := R.order.surjective c
      have same : v=t := (stored ⟨v,i⟩).symm.trans ((congrArg owner sameCell).trans owned)
      subst v
      exact ⟨i,Subtype.ext sameCell⟩)

open Crossing Diagonal.CellEntries NativeLedger FiniteEvaluator BorderVNP.Cube.Tally
open scoped Classical

variable {D n d blocks b h K s B H U : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C}
    (tags : N.Tables (Entry (Fin H) (Fin U))) (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (path : Path N cell n d blocks b h K s)
    (owners : ∀ j, pathCellOwner label team path (R.order j)=j.1)

/-- An order on the sources of a signed team. Cell ordinals come from
its real compact report table and cube ordinals from the signed vertex
scanner on this path. Unary slots have their complete finite enumeration. -/
noncomputable def ledgerOrder (t : Fin T) : Orders tags words label team path t where
  nUse := Fintype.card {i // routedPowerOwner tags words label team path i=t}
  uses := (Fintype.equivFin _).symm
  nCell := (R.cells t).length
  cells := R.compactOrder (pathCellOwner label team path) owners t
  nVertex := (CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ team) t.val).length
  vertices := nativeVertexOrder label team path t

variable {l : ReportLayout} (rc : ReceivedRows (fun _ : Fin T => l) C)

/-- Obtain the descriptor of a global cell at its actual publishing processor and
compact ordinal, including cells that have no private rows. -/
def nativeReport (c : Fin C) : ReportCell l :=
  let j := rc.order.symm c
  (rc.cells j.1).get j.2

variable (numTags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets)))
    (numWords : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N numTags)
    (hosts : ∀ j, pathCellOwner label team path (rc.order j) = j.1)

/-- The report cells passed to the signed subtotal routine are exactly the
list returned by this processor. The physical vertex ordering operation preserves
this equality. -/
theorem teamReports_native (t : Fin T) :
    let o := rc.ledgerOrder numTags numWords label team path hosts t
    teamReports numTags numWords label team path t (Orders.withNativeVertices numTags numWords label team path t o)
      rc.nativeReport = rc.cells t := by
  intro o
  change (List.ofFn fun j => rc.nativeReport (rc.order ⟨t,j⟩))=_
  let get (j : (t : Fin T) × Fin (rc.cells t).length) := (rc.cells j.1).get j.2
  exact (congrArg List.ofFn (funext fun i => congrArg get (rc.order.symm_apply_apply ⟨t,i⟩))).trans
    (List.ofFn_get (rc.cells t))

/-- The row for a global cell after the native count and use choices were
written onto its owner's actual compact report bank. -/
def reportedWithTape (stream : Fin T → ℕ → Bool) (start : Fin T → ℕ) (c : Fin C) : ReportCell l :=
  let j := rc.order.symm c
  let updated := tapeCells (stream j.1) (start j.1) (rc.cells j.1)
  updated.get (Fin.cast (tapeCells_length ..).symm j.2)

/-- A single source array works on every reported word of every team, at the
same report cursor and in the same native cell order as the signed suffix. -/
theorem teamReports_withTape (stream : Fin T → ℕ → Bool) (start : Fin T → ℕ) (t : Fin T) :
    let o := rc.ledgerOrder numTags numWords label team path hosts t
    teamReports numTags numWords label team path t (Orders.withNativeVertices numTags numWords label team path t o)
      (rc.reportedWithTape stream start) = tapeCells (stream t) (start t) (rc.cells t) := by
  intro o
  change (List.ofFn fun j => rc.reportedWithTape stream start (rc.order ⟨t,j⟩))=_
  let rows := fun t => tapeCells (stream t) (start t) (rc.cells t)
  let get (j : (t : Fin T) × Fin (rc.cells t).length) := (rows j.1).get (Fin.cast (tapeCells_length ..).symm j.2)
  refine (congrArg List.ofFn (funext fun i => congrArg get (rc.order.symm_apply_apply ⟨t,i⟩))).trans ?_
  apply List.ext_getElem
  · exact List.length_ofFn.trans (tapeCells_length ..).symm
  · intro i h h'
    simp only [List.getElem_ofFn]
    rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalReportReaders.lean
section

/-! # The native count and use readers that identify a physical path subtotal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal.CellEntries DiagonalTallyCellReports DiagonalTallyMaterialize
open scoped Classical

variable {D C n d blocks b h K s T B : ℕ} {P : Type} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {l : ReportLayout}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s)
    (t : Fin T) (o : Orders tags words label team a t) (reports : Fin C → ReportCell l)
local_atom "cs" => teamReports tags words label team a t o reports

/-- The actual passing sparse call of each cell supplies its complete checked
scalar rows in the native numbering and its observed report addresses. -/
structure ReportCellReaders (reports : Fin C → ReportCell l) where
  /-- The ordered count reader at each physically assigned cell. -/
  cells : ∀ c, CellRead {v : N.Site // cell v=c} l.gadgets
  siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val =
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g
  fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
    l.gadgets l.countWidth
  digits : ∀ c g j,(reports c).counts g j=(cells c).bank
    ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)

/-- All operands read from a real signed report table: physical selected-bit
addresses, per-cell scalar counts, and the chronological ownership bijection. -/
structure ReportReaders where
  /-- Pointers of the native unary occurrence at its owning report cursor. -/
  use : PowerSlot (Fin T) (Fin l.parameters) B → UseRead
  /-- The ordered count reader at each physically assigned cell. -/
  cells : ∀ c, CellRead {v : N.Site // cell v=c} l.gadgets
  /-- Native report occurrences in bijection with this team's original numbered powers. -/
  source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t}
  useBit : ∀ i, (use i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2
  align : ∀ row, let i := (source row).val
    occurrencePair cs row=(i.2.1.val,if (use i).bit then 2^i.2.2.val else 0)
  siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val =
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g
  fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
    l.gadgets l.countWidth
  digits : ∀ c g j,(reports c).counts g j=(cells c).bank
    ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalReceivedReportReaders.lean
section

/-! # The operand readers on the native report tape for a single path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Diagonal.CellEntries DiagonalTallyCellReports NativeLedger
open scoped Classical

/-- The report tape supplies the operands in the physical cell order and native
vertex order of the given path, at the actual cursors for every team. -/
noncomputable def pathReportReaders {D C n d blocks b h K s T B : ℕ} {P : Type} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {l : ReportLayout}
    (R : ReceivedRows (fun _ : Fin T => l) C)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s)
    (hosted : ∀ j,pathCellOwner label team a (R.order j)=j.1)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ) (t : Fin T) : Type :=
  let o := R.ledgerOrder (N:=N) (cell:=cell) (H:=l.parameters) (U:=l.gadgets) (B:=B) tags words label team a hosted t
  ReportReaders (N:=N) (cell:=cell) (l:=l) (B:=B) slot tags x words label team a t
    (Orders.withNativeVertices (N:=N) (cell:=cell) (B:=B) tags words label team a t o) (R.reportedWithTape tape start)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedReportExtent.lean
section

/-! # The true sparse-call size on an arbitrary report spelling -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)
    (u : Fin T) (i : Fin (R.cells u).length)

include bound in
/-- Counts and expanded uses in the tail are allocated on the received cell before
their bits are guessed. Replacing the whole report tape, even by values which
subsequently fail the validator, preserves the full sparse call's resource bounds. -/
theorem ReceivedBounds.fieldInputs (field : SparseExterior.Field)
    (width : field.width=suppliedSize N (fun v => (cell v).val) (R.order ⟨u,i⟩).val)
    (len : field.tail.length=((R.cells u).get i).tailWidth) :
    let bs := (origins (R.order ⟨u,i⟩)).map bundle
    (bs.map (fun x => count x.factors)).sum+bs.length ≤ 2*(M+1) ∧
      field.width+field.tail.length ≤ E ∧
      field.tail.length=(layout u).gadgets*(layout u).countWidth+(bs.map Bundle.useBits).sum ∧
      ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3 := by
  intro bs
  let c := R.order ⟨u,i⟩
  have resource := retained_call_bounds N (fun v => (cell v).val) (fun v => (state v).program) siteID host bundle
    bound.retained c.val M E (layout u).gadgets (layout u).countWidth (origins c) (bound.unique c)
    (bound.belongs c) (bound.copies c) bound.incoming (bound.publicLoad c) (bound.expandedLoad c) (bound.space u)
  have size : field.tail.length=(layout u).gadgets*(layout u).countWidth+(bs.map Bundle.useBits).sum := by
    rw [len,ReportCell.tailWidth,bound.uses u i]
  refine ⟨resource.1,?_,size,resource.2.2⟩
  simpa only [width,size,←Nat.add_assoc] using resource.2.1

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalScheduledGuardedReports.lean
section

/-! # Original unsigned cell reports on the selected true native schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports TeamScales RoutingISA RoutingISA.TypedBatch
open scoped Classical

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- Every guarded original route has passing private reports at exactly its
receiving sites. The ordinary cell allowance comes from the same physical
schedule as the sparse input driver, and covers every possible report tail. -/
theorem scheduled_guarded_reports {order r M E w Z high table rows B j coeff k : ℕ}
    (scheduled : Diagonal.PrivateCellBudgetAt 3076 table (B+10) (j+1) rows coeff k order r)
    (hn : 1 ≤ order) (hr : 1≤r) (enough : 9≤rows)
    (hM : M≤TeamScales.width order (1/5)) (hE : E≤TeamScales.width order (1/4))
    (hw : 0<w) (hwn : w≤order) (hhigh : high.size+1≤B*(logWidth r order+1)^j)
    (hz : 3*M+Z≤4*(M+E+1)^3) :
    ∀ {T C D ns ne np n d blocks b h K s : ℕ} {P J Team : Type} [Fintype P] [Fintype J]
        {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
        (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
        (portID : P ↪ Fin np) (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
        (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits) (owner : Fin ns → ℕ)
        (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J),
      ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows (coeff*(logWidth r order+1)^k) →
      ∀ (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool),
      GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) q raw →
      ∀ u A, A ∈ R.assigned N cell siteID edgeID portID state owners slot ports owner (fun c => (origins c).map bundle)
        q raw u → A.Passing w order := by
  intro T C D ns ne np n d blocks b h K s P J Team instP instJ bits layout R N cell siteID edgeID portID state owners slot ports owner host bundle origins good q raw guard u A inList
  let bottom := fun c => (origins c).map bundle
  let key := fun v => (cell v).val
  let progs := fun v => (state v).program
  let row := R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
  change A ∈ List.ofFn (row u) at inList
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
  let c := R.order ⟨u,i⟩
  let widths := FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.1
  let a := privateStaging N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.2.1
  let x := pathSupply N cell edgeID portID owners slot ports q c ∘ Fin.cast widths.2.2
  have sg := sortedDirectory_signFree N key siteID edgeID portID owner progs c.val
    (countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth) good.unsigned
  have observed := R.assignedAt_observed N cell siteID edgeID portID state owners slot ports owner bottom q raw u i (guard.2 c)
  have pre : CellAddresses.bank N key c.val (fun v => (progs v).size) g a x = (row u i).pre := by
    change List.ofFn g ++ (List.ofFn a ++ List.ofFn x)=List.ofFn (Fin.append g a)++List.ofFn x
    rw [List.ofFn_fin_append,List.append_assoc]
  let bs := (origins c).map bundle
  let report := (R.cells u).get i
  let start := FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth
  let reps := countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth
  let reg := CellAddresses.bank N key c.val (fun v => (progs v).size) g a x
  have seen := pre.symm ▸ observed
  have targets := FinalCell.retained_use_cores N key siteID edgeID portID owner good.ownerID progs c.val reps reg
    (origins c) host bundle (fun j => (good.retained j).2.choose) (good.belongs c)
    (fun j _ => (good.retained j).2.choose_spec.1) (fun j _ => (good.retained j).2.choose_spec.2)
    (fun j _ => (good.retained j).1) (by simp [reg,CellAddresses.bank]) seen
  obtain ⟨sum,tail,boxes⟩ := retained_call_bounds N key progs siteID host bundle good.retained c.val M E
    (layout u).gadgets (layout u).countWidth (origins c) (good.unique c) (good.belongs c) (good.copies c)
    good.incoming (good.publicLoad c) (good.expandedLoad c) (good.space u)
  have sizes := FinalCell.supplement_resources N progs key good.incoming (good.expandedLoad c) bs sum tail boxes
  apply FinalCell.assigned_passing N key c.val siteID edgeID portID owner progs report g a x bs (row u i).observations
    w order M hw good.ownerID good.incoming good.schema good.locality good.relative sg seen (good.ids u i)
    (good.expandedLoad c) (good.digitFit u) targets (good.uses u i)
  intro proposed
  let ext := List.ofFn x ++ List.ofFn proposed
  have length : ext.length ≤ E := by
    rw [show ext.length = suppliedSize N key c.val+report.tailWidth by simp [ext,key]]
    simpa only [ReportCell.tailWidth,report,good.uses u i,Nat.add_assoc] using tail
  let task := FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
    (layout u).countWidth ext) (supplements start bs)
  have cert := FinalCell.wiring_clock_format hn hr enough hM hE hhigh hz N key siteID edgeID portID owner progs
    c.val (layout u).gadgets (layout u).countWidth ext good.ownerID good.incoming good.schema
    (good.publicLoad c) (good.expandedLoad c) (good.gadgetCount u) (good.countWidth u) (good.widthBound u)
    (fun v _ => good.scalars v) (fun v _ => good.rowSize v) good.tableSize good.split (supplements start bs)
    sizes.1 sizes.2.1 sizes.2.2
  exact (scheduled M E w _ hM hE hw hwn task length cert.static cert.compact cert.records cert.reports
    cert.mass cert.raw cert.rawDigits cert.format cert.tables cert.digits cert.widths).2.1

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalScheduledCorePassing.lean
section

/-! # Passing of the actual received cells on an original guarded source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing CellSparse Packing.BottomReports DiagonalTallyCellReports
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator
open scoped Classical

variable {D n d blocks b h K s R dim width word order batch M E Z high table rows coeff k B j : ℕ}
    {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {N : Network D P bits}
    (dir : CoreDirectory N n d blocks b h K R) (pin : Ports bits) (owner : Fin dir.siteRows → ℕ)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin dir.cells → List J)
    (v : dir.Route s × dir.Bank) {id : TableEntry n b h K s → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen order word (R+1) dim width) (received : ReceivedRows X.layout dir.cells)
    (assigned : X.assigned=received.assigned N dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners
      dir.slot pin owner (fun c => (origins c).map bundle) v.1.val v.2)
    (source : ReceivedBounds received N dir.cell dir.siteID owner dir.programs host bundle origins M E Z high table rows
      (coeff*(TeamScales.logWidth batch order+1)^k))
    (scheduled : Diagonal.PrivateCellBudgetAt 3076 table (B+10) (j+1) rows coeff k order batch)

include assigned source scheduled in
/-- This provides the original-input passing proof required by the native
report completion, on the scheduled processor and its actual compact rows. -/
theorem CoreDirectory.receivedPassing (hn : 1≤order) (hr : 1≤batch) (format : 9≤rows)
    (localCap : M≤TeamScales.width order (1/5)) (privateCap : E≤TeamScales.width order (1/4))
    (positive : 0<word) (small : word≤order) (idBits : high.size+1≤B*(TeamScales.logWidth batch order+1)^j)
    (marked : 3*M+Z≤4*(M+E+1)^3) (guard : dir.Guard pin v) :
    ∀ t c, c ∈ X.assigned t → c.Passing word order := by
  have live := (dir.guard_iff_received pin owner source.ownerID v (received.countReports N dir.cell dir.programs)).mp guard
  have pass := scheduled_guarded_reports scheduled hn hr format localCap privateCap positive small idBits marked received
    N dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners dir.slot pin owner host bundle origins source v.1.val v.2 live
  rw [assigned]
  exact pass

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedPrivateGap.lean
section

/-! # The immutable source report fits its native private gap and word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)
    (u : Fin T) (i : Fin (R.cells u).length)


open TeamScales
open private small_width from OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec

include bound in
/-- The actual tail in an immutable received source row fits the native n² gap
without running a sparse call. The private, supplied and selected report
parts fit the machine word together on that same ordinal. -/
theorem ReceivedBounds.reportGap_word {n r w : ℕ} (hn : 1≤n) (hr : 1≤r)
    (mass : M≤TeamScales.width n (1/5)) (exterior : E≤TeamScales.width n (1/4)) (word : 60*logWidth r n≤w)
    (supply : ((R.cells u).get i).supplied=suppliedSize N (fun v => (cell v).val) (R.order ⟨u,i⟩).val)
    (wires : ((R.cells u).get i).privateWires=FinalCell.privateBits N (fun v => (cell v).val)
      (fun v => (state v).program) (R.order ⟨u,i⟩).val) :
    let row := (R.cells u).get i
    row.tailWidth≤n^2 ∧ row.privateWires+row.supplied+row.tailWidth<2^w := by
  intro row
  let c := R.order ⟨u,i⟩
  let field : SparseExterior.Field := ⟨row.supplied,[],List.replicate row.tailWidth false⟩
  have tail : field.tail.length=row.tailWidth := List.length_replicate
  have cap : field.width+field.tail.length≤E :=
    (bound.fieldInputs R N cell siteID owner state host bundle origins u i field supply tail).2.1
  have packed := SignedTaskArena.report_tail_in_gap field hn cap exterior
  have hw := merged_bank_capacity N (fun v => (state v).program)
    (fun v => (cell v).val) c.val bound.incoming
  have htotal := hw.trans (Nat.mul_le_mul_left 3 (bound.expandedLoad c))
  have hM := mass.trans (small_width hn (1/5) (by norm_num))
  have hE := exterior.trans (small_width hn (1/4) (by norm_num))
  have hnWord : n<2^(logWidth r n) := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  have pos : 0<logWidth r n := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hnWord; omega
  have four : 4*n<2^w := by
    have fourPower : 4*2^logWidth r n=2^(logWidth r n+2) := by rw [pow_add]; ring
    exact (Nat.mul_lt_mul_of_pos_left hnWord (by decide : 0<4)).trans_le
      (fourPower ▸ Nat.pow_le_pow_right (by decide) (show logWidth r n+2≤w by omega))
  change row.supplied+field.tail.length≤E at cap
  have wp : row.privateWires≤3*M := wires ▸ (Nat.le_add_right _ _).trans htotal
  rw [tail] at cap packed
  omega

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedSparseCall.lean
section

/-! # The pre-call resource certificate on every received report proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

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

include b paid in
/-- The received cell and its actual tape length suffice for both the native
producer's burst bound and the residual private-call clock, before the individual
count digits or marked uses are validated. -/
theorem ReceivedBounds.scheduledArgument
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (field : SparseExterior.Field) (sorted : SparseExterior.Ordered field.width 0 field.spans)
    (pos : ∀ s ∈ field.spans, 0<s.bits.length)
    (supplied : field.width=suppliedSize N (fun v => (cell v).val) (c).val)
    (length : field.tail.length=((R.cells u).get i).tailWidth)
    (placed : CellPacket.Placed Origin) (extra : List Record)
    (seen : SparseExterior.logicalCell placed extra field =
      FinalCell.withWiring (input field.values) (supplements cursor ((origins c).map bundle))) :
    let logical := SparseExterior.logicalCell placed extra field
    (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
      logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  obtain ⟨total,room,tail,boxes⟩ := b.fieldInputs R N cell siteID owner state host bundle origins u i field supplied length
  exact FinalCell.scheduled_placed_call (Diagonal.sparseCellBudget_of_privateCalls paid) hn hr hH hm he hw hwn
    digits size N (fun v => (cell v).val) siteID edgeID portID owner (fun v => (state v).program) (c).val
    (layout u).gadgets (layout u).countWidth field b.ownerID b.incoming b.schema (b.publicLoad c) (b.expandedLoad c)
    (b.gadgetCount u) (b.countWidth u) (b.widthBound u) sorted pos (fun v _ => b.scalars v) (fun v _ => b.rowSize v)
    b.tableSize b.split ((origins c).map bundle) total supplied tail room boxes placed extra seen

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveReportMap.lean
section

/-! # The native received report rows are independent of the original private choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Transport assignments between two received directories that agree after
erasing the proposed digits. The actual list of report rows is kept literally. -/
def sameReportAssignments {l : ReportLayout} {cs ds : List (ReportCell l)}
    (same : eraseReportBits cs=eraseReportBits ds) : ReportAssignments cs ≃ ReportAssignments ds where
  toFun x := ⟨x.val,x.property.trans same⟩
  invFun x := ⟨x.val,x.property.trans same.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end DiagonalTallyCellReports

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports DiagonalResidueRAM

variable {D C ns ne np n d blocks b h K s T w : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (physical : ∀ u,List (ReportCell (layout u))) (same : ∀ u,eraseReportBits (physical u)=eraseReportBits (R.cells u))

local notation3 "ss" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The reports indexed by the physical preparation and the reports indexed
by the original core have exactly the same rows, even on a failed original
core and on every malformed report. -/
noncomputable def physicalReportEquiv :
    ((u : Fin T) → ReportAssignments (physical u)) ≃ NativeReports ss :=
  Equiv.piCongrRight fun u => sameReportAssignments ((same u).trans (congrArg eraseReportBits
    (R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q raw u)).symm)

local notation3 "E" => R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q raw physical same

/-- Both directions keep every proposed physical byte and its immutable cell
header at the same team and native ordinal. -/
theorem physicalReportEquiv_rows (r : (u : Fin T) → ReportAssignments (physical u)) (u : Fin T) :
    ((E r) u).val=(r u).val := rfl

theorem physicalReportEquiv_symm_rows (r : NativeReports ss) (u : Fin T) :
    (((E).symm r) u).val=(r u).val := rfl

/-- Read the chronological physical report choices and the resulting cell
images on an arbitrary original-core-indexed assignment through the actual
native report-return bijection. -/
theorem physicalReportEquiv_return (u : Fin T) {pub : Arg → Word w} {mem : Memory w} {cursor : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub mem (physical u) cursor description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (r : NativeReports ss) :
    let z := assignedReportReturnEquiv seed mac reg ((E).symm r u)
    TraceOK z.val.1 (reportBits (r u).val) z.val.1.length ∧
      readings z.val.2.2=Function.update (cellImages (r u).val cursor (readings mem))
        ((layout u).frame+35) (cellOperands (r u).val cursor).length :=
  assignedReportReturnEquiv_spec seed mac reg ((E).symm r u)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveCoreFrozenDirectory.lean
section

/-! # Comparing the actual grouped report directories across proposed claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA TypedTaskBuilder Evaluator.SignedPrep Packing.BundleDirectory
open scoped Classical

/-- The geometry retained by each one-copy site. Only its expanded uses are
assigned after the report directory is built. -/
structure SameBundleSource (a b : ReportBundle) : Prop where
  header : a.header=b.header
  factors : a.factors=b.factors
  positions : a.positions=b.positions

/-- Readable immutable columns at each global cell, allowing distinct physical
memories and row control layouts. -/
structure SameCellColumns (a b : CellControlRows.Layout) (m n : ℕ → ℕ) : Prop where
  count : a.cells=b.cells
  owned : ∀ c<a.cells, a.owner m c=a.team ↔ b.owner n c=b.team
  bank : ∀ c<a.cells, m (a.banks+2*c+1)=n (b.banks+2*c+1)
  supplied : ∀ c<a.cells, m (a.offsets+2*a.cables+c)=n (b.offsets+2*b.cables+c)
  privateWires : ∀ c<a.cells, m (a.live+2*a.ports+c)=n (b.live+2*b.ports+c)

private def frozenBundle (b : ReportBundle) := b.withTape (fun _ => false) 0

private def frozenCell {l : ReportLayout} (c : ReportCell l) : ReportCell l :=
  {c with counts := fun _ _ => false, bundles := c.bundles.map frozenBundle}

private theorem freeze_bundles (bs : List ReportBundle) (p : ℕ) :
    tapeBundles (fun _ => false) p bs=bs.map frozenBundle := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp only [tapeBundles,List.map_cons,ih]; rfl

private theorem freeze_cells {l : ReportLayout} (cs : List (ReportCell l)) (p : ℕ) :
    tapeCells (fun _ => false) p cs=cs.map frozenCell := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [tapeCells,List.map_cons,ReportCell.withTape,freeze_bundles,ih]; rfl

private theorem frozen_source {a b : ReportBundle} (eq : SameBundleSource a b) : frozenBundle a=frozenBundle b := by
  obtain ⟨h,fs,ps,us⟩ := a
  obtain ⟨k,gs,qs,vs⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

private theorem frozen_groups {A B C E : ℕ} (h : Fin A → Fin C) (k : Fin B → Fin E)
    (f : Fin A → ReportBundle) (g : Fin B → ReportBundle) (size : A=B)
    (home : ∀ j, (h j).val=(k (Fin.cast size j)).val)
    (rows : ∀ j, SameBundleSource (f j) (g (Fin.cast size j))) :
    (groups h (fun j => (f j).header))=groups k (fun j => (g j).header) ∧
    ∀ c, ((sourceRows h c).map f).map frozenBundle=((sourceRows k c).map g).map frozenBundle := by
  subst B
  have indices (c : ℕ) : sourceRows h c=sourceRows k c := by simp only [sourceRows,home,Fin.cast_refl,id_eq]
  have head (j : Fin A) : (f j).header=(g j).header := (rows j).header
  have source (j : Fin A) : frozenBundle (f j)=frozenBundle (g j) := frozen_source (rows j)
  constructor
  · funext c
    simp only [groups,indices,head]
  · intro c
    simp only [indices,List.map_map,Function.comp_def,source]

private theorem SameCellColumns.before {a b : CellControlRows.Layout} {m n : ℕ → ℕ} (cols : SameCellColumns a b m n)
    (c : ℕ) (bound : c≤a.cells) : a.before m c=b.before n c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [TypedTaskBuilder.Layout.before,ih (by omega),cols.owned c (by omega)]

private theorem SameCellColumns.global {a b : CellControlRows.Layout} {m n : ℕ → ℕ} (cols : SameCellColumns a b m n)
    (i : ℕ) (valid : i<a.before m a.cells) : globalCell a.toLayout m i=globalCell b.toLayout n i := by
  let c := globalCell a.toLayout m i
  obtain ⟨inside,owned,ordinal⟩ := global_spec a.toLayout m valid
  have native := global_at b.toLayout n (c:=c) (inside.trans_eq cols.count) ((cols.owned c inside).mp owned)
  rw [← cols.before c inside.le,ordinal] at native
  exact native.symm

/-- The actual owner scan and stable bundle grouping on any two physical memories
give the same report inputs after clearing the sampled digits and uses. The first
bundle offset is derived from the stable grouping, independently of the guesses. -/
theorem directoryCells_same_reports {l k : ReportLayout} (d e : Packing.BundleDirectory.Layout)
    (a b : CellControlRows.Layout) (host : Fin d.bundles → Fin d.cells) (host' : Fin e.bundles → Fin e.cells)
    (f : Fin d.bundles → ReportBundle) (g : Fin e.bundles → ReportBundle) (m n : ℕ → ℕ)
    (x : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (y : ℕ → Fin k.gadgets → Fin k.countWidth → Bool)
    (layout : l=k) (cols : SameCellColumns a b m n) (size : d.bundles=e.bundles)
    (home : ∀ j,(host j).val=(host' (Fin.cast size j)).val)
    (source : ∀ j,SameBundleSource (f j) (g (Fin.cast size j))) :
    SameReportCells (directoryCells d a l host f m x) (directoryCells e b k host' g n y) := by
  subst k
  obtain ⟨groupsEq,bs⟩ := frozen_groups host host' f g size home source
  have length : a.before m a.cells=b.before n b.cells := (cols.before _ le_rfl).trans (congrArg (b.before n) cols.count)
  refine ⟨rfl,?_⟩
  change eraseReportBits _=eraseReportBits _
  simp only [eraseReportBits,freeze_cells,directoryCells,List.map_ofFn,Function.comp_def]
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length
  · intro i hi hj
    have bound : i<a.before m a.cells := by simpa only [List.length_ofFn] using hi
    let c := globalCell a.toLayout m i
    have fit : c<a.cells := (global_spec a.toLayout m bound).1
    simp only [List.getElem_ofFn,← cols.global i bound]
    change frozenCell (directoryCell d a l host f m x c)=frozenCell (directoryCell e b l host' g n y c)
    simp only [directoryCell,frozenCell,cols.bank c fit,cols.supplied c fit,cols.privateWires c fit,groupsEq,bs]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedCoreTerminal.lean
section

/-! # The published cell directory and the source used by the signed path decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellSparse.Packet
open RoutingISA.CompactMachine SparseExterior

variable {D n d blocks b h K teams slots : ℕ} {P Orig : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) (fs : Orig → List Factor)
    (header : ℕ) (places : Fin (B.cells+1) → CellPacket.Placed Orig)
    (shape : TypedBatch.SourceShape places geometry) (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout) (c : Fin B.cells)

local_atom "sites" => fun v => (B.programs v).program
local_atom "home" => fun v => (B.cell v).val
local_atom "counts" => countFields (FinalCell.countBase N home sites c.val) layout.gadgets layout.countWidth

include shape occupied
/-- Private wiring and the whole sorted sparse directory of a genuine cell of
the returned placement. The floor between the used cells and the spare row is
the same one used by the native ownership scan. -/
theorem CoreDirectory.placedAtReceivedCell
    (body : (places c.castSucc).factors = fs)
    (wires : geometry.privateWires c.castSucc = FinalCell.privateBits N home sites c.val)
    (reported : geometry.reports c.castSucc = counts)
    (published : ((geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory) =
      FinalCell.directory publishedOwner N home B.siteID B.edgeID B.portID sites c.val (geometry.reports c.castSucc))
    : (places c.castSucc).directory = FinalCell.directory parsedOwner N home B.siteID B.edgeID B.portID sites c.val counts ∧
      (places c.castSucc).privateWires=FinalCell.privateBits N home sites c.val := by
  let placed := places c.castSucc
  have emitted : placed.directory=(geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (placed.boxes.map (Source.factors placed.factors)) placed.rows placed.reports =
      CellSparse.Directory.mk ((geometry.cellBoxes c.castSucc).map (Source.factors fs)) (geometry.cellRecords c.castSucc)
        (geometry.reports c.castSucc)
    simp only [placed,shape.boxes,shape.records,shape.reports,body]
  have merged := emitted.trans published
  rw [reported] at merged
  have owners := FinalCell.directory_congr_occupied N home B.siteID B.edgeID B.portID sites
    parsedOwner publishedOwner occupied c.val counts
  exact ⟨merged.trans owners.symm,(shape.privateWires c.castSucc).trans wires⟩

/-- Read a real cell of the published terminal (before the spare row) on its
native allocation. Only occupied site ordinals affect the directory; guessed
subtotal and use bits can be arbitrary. -/
theorem CoreDirectory.logicalReceivedCell
    (body : (places c.castSucc).factors = fs)
    (wires : geometry.privateWires c.castSucc = FinalCell.privateBits N home sites c.val)
    (reported : geometry.reports c.castSucc = counts)
    (published : ((geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory) =
      FinalCell.directory publishedOwner N home B.siteID B.edgeID B.portID sites c.val (geometry.reports c.castSucc))
    (report : ReportCell layout) (cursor : LocalReportCursor) (field : Field) (supply : List Bool)
    (bytes : field.values=supply++report.bits) :
    logicalCell (places c.castSucc) (bindingRows report.bundles cursor) field =
      FinalCell.withWiring (FinalCell.cellInput N home B.siteID B.edgeID B.portID parsedOwner sites c.val
        layout.gadgets layout.countWidth (supply++report.bits)) (bindingRows report.bundles cursor) := by
  obtain ⟨live,pw⟩ := B.placedAtReceivedCell geometry fs header places shape parsedOwner publishedOwner occupied layout c
    body wires reported published
  change CellInput.mk (BottomReports.appendRows (places c.castSucc).directory _) (places c.castSucc).privateWires field.values = _
  rw [live,pw,bytes]
  rfl

end Cube.Physical.NativeAssignments

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D n d blocks b h K teams slots : ℕ} {P Orig E : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)

/-- A true native geometry publication yields one common pair of marker tables
for all owned cells. For every genuine cell the directory and width agree with
the signed core used by the path decoder, on this same reached memory. -/
theorem CoreDirectory.nativePublishedRows
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) {p chunk dest header : ℕ}
    (ptr : Orig → E) (args : E → ℕ) (ram : ℕ → ℕ) (publication : Published geometry p chunk dest header ptr args ram)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (ext scratch burst : Fin (B.cells+1) → ℕ)
    (bytes : Fin (B.cells+1) → List Bool) (address : ∀ i, args (ptr i)=slot i)
    (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout)
    (returned : ∀ c : Fin B.cells,
      (geometry.privateWires c.castSucc=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val ∧
        geometry.reports c.castSucc=countFields (FinalCell.countBase N (fun v => (B.cell v).val)
          (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
      ∀ addr pb db eb sc bu bs, (geometry.placed c.castSucc header addr fs pb db eb sc bu bs).directory =
        FinalCell.directory publishedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (geometry.reports c.castSucc)) :
    ∃ hf : B.cells+1+geometry.words.length+(B.cells+1)≤2^p,
    ∃ hs : B.cells+1+(Schema.coords (geometry.referenceRows ptr).length).length+(B.cells+1)≤2^chunk,
      let places := atRanges (dest := dest) (H := header) geometry ptr hf hs ram slot fs ext scratch burst bytes
      (∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+ram (descriptorBank dest p+(2^chunk+(Markers.stop hs c).val))) ram) ∧
      ∀ c : Fin B.cells,
        (places c.castSucc).directory = FinalCell.directory parsedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (countFields
            (FinalCell.countBase N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
        (places c.castSucc).privateWires = FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val := by
  obtain ⟨hf,hs,shape,mem⟩ := publication.places geometry ptr ram slot fs ext scratch burst bytes address
  refine ⟨hf,hs,mem,fun c => ?_⟩
  exact B.placedAtReceivedCell geometry fs header _ shape parsedOwner publishedOwner occupied layout c rfl
    (returned c).1.1 (returned c).1.2 ((returned c).2 (fun _ => 0) 0 0 0 0 0 [])

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedSourceReports.lean
section

/-! # The pinned source report rows of each routed cube assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ)

/-- Numeric owner of an original cell in the selected coordinate. The
report directory scans only its finite real cell range. -/
def routedOwnerWord (q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners) (c : ℕ) : ℕ :=
  if hc : c < ar.cells then (owners q.1 (label ⟨c,hc⟩ (chosen ar.b ar.s q.1))).val else 0

/-- The actual two-ended zero padding and the mathematical ordered cells
received by each team; all sampled report positions start at zero before
the native report choices are made. -/
noncomputable def routedSourceReports : SourceReports ar owners where
  pins := RoutedPins N cell owners slot
  layout _ := charts
  cells q u := sourceCells (charts u) home bodies u.val (routedOwnerWord ar owners label q)
    (fun c => ar.cellBank+c*ar.cellStride) supplied wires (fun _ _ _ => false)

/-- At every genuine cell the selection uses the declared coordinate of its
own labels and the owner of that coordinate on the actual routed selector. -/
theorem routedOwnerWord_at (q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners) (c : Fin ar.cells) :
    routedOwnerWord ar owners label q c.val=(owners q.1 (label c (chosen ar.b ar.s q.1))).val :=
  dite_eq_left c.isLt

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

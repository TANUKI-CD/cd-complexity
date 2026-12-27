-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalReportOrder
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
import OAI.Computability.BorderVNP.DiagonalCubeNetwork
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.CellPacketDispatch
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
import OAI.Computability.BorderVNP.CubeLabelISASelect
import Mathlib.Algebra.BigOperators.Intervals
import OAI.Computability.BorderVNP.CellPacketPhysical
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.CellSparseExteriorNative

-- OAI/Computability/BorderVNP/CubeHostScatterTeamClock.lean
section

/-! # Charging the native host scatter to the physical team budget of Section 8.2

A cable can charge both ends to one team. The public owner table assigns those
ends to coordinate symbols, and the native group schedule charges one millionth
of each padded raw wire to the corresponding symbol. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical directed bins and stored owner words associated with the host cable rows. -/
structure Layout.ScheduledCables (l : Layout) (before : ℕ → ℕ) {n d : ℕ}
    (capacity : ℕ) (axis : Fin (n+1)) (owner : Fin d → ℕ) where
  /-- Directed endpoint labels of the cables in their actual row order. -/
  pair : Fin l.count → Label (n+1) d × Label (n+1) d
  /-- The total live cable width of a bin fits its padded block interval. -/
  binFit : ∀ p, Physical.load pair (l.liveWidth before) p ≤ capacity
  /-- For every positive-width crossing cable the physical cell owners agree with the schedule. -/
  owners : ∀ j : Fin l.count, l.width before j ≠ 0 → l.cell before j false ≠ l.cell before j true →
    l.owner before j false = owner ((pair j).1 axis) ∧ l.owner before j true = owner ((pair j).2 axis)

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Actual owned endpoint incidence is at most twice the exterior limit in integer
millionths, using the stored load of the team executing this frame. -/
theorem Layout.incident_le_teamLimit (l : Layout) (before : ℕ → ℕ)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (teamEq : l.team = team.val)
    (rows : l.ScheduledCables before (blocks*(h*b)) D.1 (fun u : Fin g.groups => assigned (teams.owners+u.val)))
    (X : ℕ) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    l.incident before ≤ 2*(1000000*X/256) := by
  have raw := l.incident_le_raw before D.1 rows.pair
    (fun u : Fin g.groups => assigned (teams.owners+u.val)) rows.binFit rows.owners
  rw [teamEq] at raw
  have stored := TeamRowClock.ownedRaw_le_stored schedule image team
  have limit := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 cap
  exact raw.trans (Nat.mul_le_mul_left 2 (stored.trans limit))

/-- A successful native budget guard supplies the exact rational cap on its stored
team-total word. This also covers equality at the rounded integer threshold. -/
theorem teamCap_of_budget_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (budget : TeamBudget.Layout) (s : Bank w) (m : Memory w)
    (fields : budget.Fields (readings pub 0) (readings m)) (fit : budget.Fits (readings pub 0) w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros TeamBudget.check s m es t mt) (team : Fin budget.teams) :
    TeamNative.unscale (readings m (budget.totals+team.val)) ≤ (budget.X₀ : ℚ)/256 := by
  have passed := ((TeamBudget.check_test pub macros budget s m fields fit).sound run).1
  exact (budget.le_teamLimit _).1 (passed.1 team.val team.isLt)

/-- The complete decoded-frame scatter executes within the physical exterior clock,
including the setup and the two endpoint tests for every public cable row. -/
theorem run_fromFrame_teamClock {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X : ℕ)
    (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    l.team = team.val → l.ScheduledCables before (blocks*(h*b)) D.1 (fun u : Fin g.groups => assigned (teams.owners+u.val)) →
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w →
    BoundedRun pub macros program s m (68+82*l.count+44*(1000000*X/256)) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  intro before base l teamEq rows fit frameFit headerFit
  have bound := l.incident_le_teamLimit before schedule image team teamEq rows X cap
  apply (run_fromFrame pub macros s m fit frameFit headerFit).mono _ (fun _ hz => hz)
  change 68+82*l.count+22*l.incident before ≤ 68+82*l.count+44*(1000000*X/256)
  omega

/-- A team that returns from the actual budget guard can start the scatter in the
guard's resulting register bank and memory, with no separate assumption on its load. -/
theorem run_after_budget_check {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (schedule : GroupWeights.ScheduleResult g teams orig (readings m))
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X : ℕ) {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (guard : Runs pub macros TeamBudget.check s m es t mt) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    let budget := TeamBudget.Layout.mk (teams.r+1) X teams.totals
    budget.Fields base before → budget.Fits base w → l.team = team.val →
    l.ScheduledCables before (blocks*(h*b)) D.1 (fun u : Fin g.groups => before (teams.owners+u.val)) →
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w →
    BoundedRun pub macros program t mt (68+82*l.count+44*(1000000*X/256)) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  intro before base l budget fields budgetFit teamEq rows fit frameFit headerFit
  have cap := teamCap_of_budget_run pub macros budget s m fields budgetFit guard team
  have preserved : readings mt = readings m :=
    ((TeamBudget.check_test pub macros budget s m fields budgetFit).sound guard).2
  have eq : mt = m := funext fun a => Fin.ext (congrFun preserved a)
  subst mt
  exact run_fromFrame_teamClock pub macros t m schedule image team X cap teamEq rows fit frameFit headerFit

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTeamIncomingCharge.lean
section

/-! # Charging true cell inputs to the checked group schedule

The exterior bank of an owned cell consists of its original attached port
words and the incident ends of surviving crossing cables. Port deliveries and
one-copy opaque site descriptions charge the actual received intervals. Both
ends of a real cable may belong to the same processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Crossing Packing.CellAddresses
open scoped Classical

/-- Sum a quantity only over members assigned to the running team. -/
def assignedSum {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (size : I → ℕ) :=
  ∑ i, if owner i = team then size i else 0

/-- Grouping a family of delivered or attached items by its actual receiving cell
preserves the selected total with its complete multiplicities. -/
theorem assignedSum_fibers {I C : Type*} [Fintype I] [Fintype C] (cell : I → C)
    (owner : C → ℕ) (team : ℕ) (size : I → ℕ) :
    assignedSum owner team (fun c => ∑ i : {i // cell i=c}, size i.val) =
      assignedSum (owner ∘ cell) team size := by
  classical
  rw [assignedSum,assignedSum,← Fintype.sum_fiberwise cell (fun i => if (owner ∘ cell) i=team then size i else 0)]
  apply Finset.sum_congr rfl
  intro c _
  have eq (i : {i // cell i=c}) : cell i.val=c := i.property
  by_cases own : owner c=team <;> simp [Function.comp_apply,eq,own]

/-- Charge a subset of the genuinely delivered fields at their true receiver.
Injectivity prevents a paid private site string from being reused as multiple
independently transported boxes. -/
theorem assignedSum_subitems {I A C : Type*} [Fintype I] [Fintype A] (select : I ↪ A)
    (cell : I → C) (recv : A → C) (owner : C → ℕ) (team : ℕ) (size : I → ℕ) (incoming : A → ℕ)
    (route : ∀ i, recv (select i)=cell i) (span : ∀ i, size i ≤ incoming (select i)) :
    assignedSum (owner ∘ cell) team size ≤ assignedSum (owner ∘ recv) team incoming := by
  classical
  let load (a : A) := if owner (recv a)=team then incoming a else 0
  calc
    _ ≤ ∑ i : I, load (select i) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [Function.comp_apply,load]
      rw [route]
      split <;> first | exact span i | rfl
    _ = ∑ a ∈ Finset.univ.map select, load a := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Incoming width counts the actual words in the stored group weight at its
full scale. Thus the true checked native team total bounds every received bit. -/
theorem assignedIncoming_le_stored (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1)) :
    let owner := fun s : Fin g.groups => mem (teams.owners+s.val)
    1000000*assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ mem (teams.totals+team.val) := by
  classical
  intro owner
  let group (a : A) := label (recv a) D.1
  have byGroup : assignedSum (fun a => owner (group a)) team.val incoming =
      assignedSum owner team.val (incomingWidth label recv incoming D.1) := by
    change assignedSum (owner ∘ group) team.val incoming = _
    rw [← assignedSum_fibers group owner team.val incoming]
    apply Finset.sum_congr rfl
    intro s _
    by_cases yes : owner s = team.val
    · simp only [yes,ite_true,incomingWidth]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun _ => by simp [group]) _).symm
    · simp [yes]
  rw [byGroup,assignedSum,Finset.mul_sum,stored_team_eq result team]
  apply Finset.sum_le_sum
  intro s _
  by_cases owns : owner s = team.val
  · simp only [← show mem (teams.owners+s.val) = owner s from rfl] at owns
    simp only [show owner s = mem (teams.owners+s.val) from rfl,owns,ite_true,result.weights _ s.isLt,
      image.weight_eq s,TeamNative.scaledWeight,Nat.mul_add]
    omega
  · change 1000000*(if owner s=team.val then _ else _) ≤ (if owner s=team.val then _ else _)
    simp [owns]

/-- Exact physical delivery words and raw padded incidence charged to one successful
native capacity check, in the unscaled bit units used by the cell preparer. -/
theorem assigned_input_bounds (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1))
    (X : ℕ) (pass : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    let owner := fun s : Fin g.groups => mem (teams.owners+s.val)
    assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ X ∧
      ownedRaw owner team.val (blocks*(h*b)) D.1 ≤ 1000000*X/256 := by
  intro owner
  have limit := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 pass
  change mem (teams.totals+team.val) ≤ 1000000*X/256 at limit
  have h := assignedIncoming_le_stored result image team
  have d := Nat.div_le_self (1000000*X) 256
  change 1000000*assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ mem (teams.totals+team.val) at h
  exact ⟨by omega,(ownedRaw_le_stored result image team).trans limit⟩

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTeamBitDelivery.lean
section

/-! # Charging source bits to genuinely split physical delivery rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open scoped Classical

/-- One bit of a source field or of an emitted interval. -/
abbrev FieldBit {I : Type*} (width : I → ℕ) := (i : I) × Fin (width i)

/-- Source-bit positions inject into real receiving row offsets. A source is
allowed to span multiple rows, including two adjacent processor literals. -/
structure BitDelivery {I A C : Type*} (cell : I → C) (bits : I → ℕ) (recv : A → C) (width : A → ℕ) where
  /-- Actual target row and offset for every source-field bit. -/
  index : FieldBit bits ↪ FieldBit width
  /-- The physical recipient is the cell hosting that original source. -/
  route : ∀ x, recv (index x).1=cell x.1

private theorem bit_sum {I C : Type*} [Fintype I] (cell : I → C) (width : I → ℕ) (owner : C → ℕ) (team : ℕ) :
    assignedSum (fun x : FieldBit width => owner (cell x.1)) team (fun _ => 1) = assignedSum (owner ∘ cell) team width := by
  simp only [assignedSum,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : owner (cell i)=team <;> simp [h]

/-- Charge the team's selected source bits to the true sum of the corresponding
native delivery widths even when the physical rows split a field. -/
theorem BitDelivery.load_le {I A C : Type*} [Fintype I] [Fintype A] {cell : I → C} {bits : I → ℕ}
    {recv : A → C} {width : A → ℕ} (d : BitDelivery cell bits recv width) (owner : C → ℕ) (team : ℕ) :
    assignedSum (owner ∘ cell) team bits ≤ assignedSum (owner ∘ recv) team width := by
  rw [←bit_sum cell bits owner team,←bit_sum recv width owner team]
  exact assignedSum_subitems d.index (fun x : FieldBit bits => cell x.1) (fun x : FieldBit width => recv x.1)
    owner team (fun _ => 1) (fun _ => 1) d.route (fun _ => le_rfl)

/-- Equal-size one-copy entries at each selected cell can be charged bitwise. -/
theorem BitDelivery.ordinal_load {C A : Type*} [Fintype C] [Fintype A] {recv : A → C} {width : A → ℕ}
    (num : C → ℕ) (desc : ℕ) (d : BitDelivery (fun i : (c : C) × Fin (num c) => i.1) (fun _ => desc) recv width)
    (owner : C → ℕ) (team : ℕ) : desc*assignedSum owner team num ≤ assignedSum (owner ∘ recv) team width := by
  apply le_trans _ (d.load_le owner team)
  simp only [assignedSum,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  by_cases h : owner c=team <;> simp [h,Nat.mul_comm]

end Cube.TeamRowClock

namespace Packing.Directory

open Cube.TeamRowClock

/-- A logical delivery row and a physical compact RAM row agree on the two fields
used in the load. The ordinal map allows the surrounding runtime to reserve
additional data rows alongside this source directory. -/
structure RowLocations {A C : Type*} (rows : List Row) (encode : C → ℕ) (recv : A → C) (width : A → ℕ) where
  /-- Where the positive-width rows occur in the installed native array. -/
  ordinal : Fin rows.length ↪ A
  /-- The first projected field is the true receiving cell number. -/
  cell : ∀ i, encode (recv (ordinal i))=(rows.get i).cell
  /-- The native stored width is precisely the compact row width. -/
  span : ∀ i, width (ordinal i)=(rows.get i).width

/-- A real compact row and offset, retaining its full processor/source coordinates. -/
abbrev Layout.RowBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  FieldBit (fun i : Fin (d.directory pp lp).length => ((d.directory pp lp).get i).width)

private theorem private_source {d : Layout} (pp lp : ℕ → ℕ × ℕ) (tail : 0<d.literal/2) (short : d.description≤d.literal/2)
    (x : FieldBit (fun _ : Fin d.entries => d.description)) :
    ∃ y : d.RowBit pp lp, let r := (d.directory pp lp).get y.1
      r.cell=(pp x.1).1 ∧ (r.team*d.processors+r.processor)*(d.literal/2)+
        (r.offset+y.2.val-(d.literal-d.literal/2)) = x.1.val*d.description+x.2.val := by
  obtain ⟨row,hr,j,hj,recv,_,source⟩ := d.private_delivered pp lp x.1 tail short x.2
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hr
  subst row
  exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,recv,source⟩

/-- The bit-addressed embedding for the actual two-piece private field format.
Distinct source bits have distinct returned row offsets by their original linear
processor-tail addresses. -/
noncomputable def Layout.privateBitDelivery {I A C : Type*} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (cell : I → C) (entry : I ↪ Fin d.entries) (encode : C ↪ ℕ) (recv : A → C) (width : A → ℕ)
    (rows : RowLocations (d.directory pp lp) encode recv width)
    (placed : ∀ i, (pp (entry i)).1=encode (cell i)) (tail : 0<d.literal/2) (short : d.description≤d.literal/2) :
    BitDelivery cell (fun _ => d.description) recv width := by
  let get (x : FieldBit (fun _ : I => d.description)) :=
    (private_source pp lp tail short ⟨entry x.1,x.2⟩).choose
  let row (x : FieldBit (fun _ : I => d.description)) := (d.directory pp lp).get (get x).1
  let send (x : FieldBit (fun _ : I => d.description)) : FieldBit width :=
    ⟨rows.ordinal (get x).1,Fin.cast (rows.span (get x).1).symm (get x).2⟩
  have source (x : FieldBit (fun _ : I => d.description)) :
      (row x).cell=(pp (entry x.1)).1 ∧
      ((row x).team*d.processors+(row x).processor)*(d.literal/2)+
        ((row x).offset+(get x).2.val-(d.literal-d.literal/2)) = (entry x.1).val*d.description+x.2.val :=
    (private_source pp lp tail short ⟨entry x.1,x.2⟩).choose_spec
  refine ⟨⟨send,?_⟩,fun x => encode.injective ((rows.cell _).trans ((source x).1.trans (placed x.1)))⟩
  intro x y eq
  have index : (get x).1=(get y).1 := rows.ordinal.injective (congrArg Sigma.fst eq)
  have pos : (get x).2.val=(get y).2.val := congrArg (fun z : FieldBit width => z.2.val) eq
  have same : row x=row y := congrArg (d.directory pp lp).get index
  have key := (source x).2
  rw [same,pos,(source y).2] at key
  have quotient (z : FieldBit (fun _ : I => d.description)) :
      ((entry z.1).val*d.description+z.2.val)/d.description=(entry z.1).val := by
    rw [Nat.mul_comm (entry z.1).val,Nat.mul_add_div (Nat.zero_lt_of_lt z.2.isLt),Nat.div_eq_of_lt z.2.isLt,Nat.add_zero]
  have first := entry.injective (Fin.ext ((quotient y).symm.trans ((congrArg (·/d.description) key).trans (quotient x))))
  apply Sigma.ext first.symm
  apply heq_of_eq
  apply Fin.ext
  rw [first] at key
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTeamExteriorCharge.lean
section

/-! # The total exterior-bank width of the cells on one native team

Only crossing cables and attached ports enter the canonical supplied bank.
A crossing cable contributes its width to each owned endpoint. Each directed
label bin has its actual rounded slot capacity. Port fields form a subset of
the scheduled deliveries, so their true widths use the same checked team limit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Crossing Packing.CellAddresses
open private twoEnds ends_le_raw from OAI.Computability.BorderVNP.DiagonalReportOrder
open scoped Classical

private theorem fiber_eq {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] (size : I → ℕ) :
    (∑ i : {i // p i}, size i.val) = ∑ i, if p i then size i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun _ => by simp) _).symm

private theorem assigned_add {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (x y : I → ℕ) :
    assignedSum owner team (fun i => x i+y i)=assignedSum owner team x + assignedSum owner team y := by
  unfold assignedSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

private theorem assigned_congr {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (x y : I → ℕ)
    (eq : ∀ i, x i=y i) : assignedSum owner team x=assignedSum owner team y := by rw [funext eq]

/-- Split every owned cell's actual bank into its two endpoint roles and its supplied ports. -/
theorem supplied_eq {z : ℕ} {P : Type*} {C : Type} [Fintype P] [Fintype C] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → C) (owner : C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => suppliedSize N cell c) =
      assignedSum (owner ∘ crossSrc N cell) team (crossWidth N cell) +
      assignedSum (owner ∘ crossDst N cell) team (crossWidth N cell) +
      assignedSum (owner ∘ cell ∘ N.attach) team bits := by
  classical
  let src := crossSrc N cell
  let dst := crossDst N cell
  let w := crossWidth N cell
  let port := cell ∘ N.attach
  let S (c : C) := ∑ e : {e // src e=c}, w e.val
  let T (c : C) := ∑ e : {e // dst e=c}, w e.val
  let B (c : C) := ∑ p : {p // port p=c}, bits p.val
  have per (c : C) : suppliedSize N cell c = S c+T c+B c := by
    rw [suppliedSize,Fintype.sum_sum_type]
    apply congrArg (·+B c)
    change (∑ e : {e // src e=c ∨ dst e=c}, w e.val) = _+_
    dsimp only [S,T]
    rw [fiber_eq,fiber_eq,fiber_eq,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have diff : src e ≠ dst e := e.property
    by_cases hs : src e=c <;> by_cases hd : dst e=c <;> simp_all
  rw [assigned_congr owner team _ _ per,assigned_add,assigned_add]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add (assignedSum_fibers src owner team w) (assignedSum_fibers dst owner team w))
    (assignedSum_fibers port owner team bits)

private theorem incidence {n d m : ℕ} (S : ℕ) (axis : Fin (n+1))
    (pair : Fin m → Label (n+1) d × Label (n+1) d) (w : Fin m → ℕ) (owner : Fin d → ℕ) (team : ℕ)
    (cap : ∀ p, load pair w p ≤ S) :
    assignedSum (fun e => owner ((pair e).1 axis)) team w + assignedSum (fun e => owner ((pair e).2 axis)) team w ≤
      2 * ownedRaw owner team S axis := by
  classical
  let left (e : Fin m) := (pair e).1 axis
  let right (e : Fin m) := (pair e).2 axis
  change assignedSum (owner ∘ left) team w + assignedSum (owner ∘ right) team w ≤ _
  rw [← assignedSum_fibers left owner team w,← assignedSum_fibers right owner team w,← assigned_add,
    assignedSum,ownedRaw,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  by_cases yes : owner u=team
  · simp only [yes,ite_true,fiber_eq,← Finset.sum_add_distrib]
    apply le_trans _ (ends_le_raw axis u pair w S cap)
    apply Finset.sum_le_sum
    intro e _
    by_cases hl : (pair e).1 axis = u <;> by_cases hr : (pair e).2 axis = u <;>
      (simp [left,right,twoEnds,hl,hr]; try omega)
  · simp [yes]

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Canonical supplied words over all assigned cells fit the per-team exterior
bound, directly from the actual checked loads, packed bin capacities and real
port-delivery intervals. -/
theorem supplied_le {z m : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → Fin g.cells) (ord : N.CrossingEdge cell ≃ Fin m)
    (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X : ℕ) (pass : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (capacity : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b))
    (portDelivery : BitDelivery (cell ∘ N.attach) bits recv incoming) :
    let owner := fun u : Fin g.groups => mem (teams.owners+u.val)
    assignedSum (fun c => owner (label c D.1)) team.val (fun c => suppliedSize N cell c) ≤ 2*(1000000*X/256)+X := by
  intro owner
  let who (c : Fin g.cells) := owner (label c D.1)
  let pair := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let w := crossWidth N cell
  have edge (ft : Fintype (N.CrossingEdge cell)) (endPoint : N.CrossingEdge cell → Fin g.cells) :
      @assignedSum (N.CrossingEdge cell) ft (who ∘ endPoint) team.val w = assignedSum (who ∘ endPoint ∘ ord.symm) team.val (w ∘ ord.symm) := by
    let : Fintype (N.CrossingEdge cell) := ft
    exact (ord.symm.sum_comp (fun e => if who (endPoint e)=team.val then w e else 0)).symm
  have inc := incidence (blocks*(h*b)) D.1 pair (w ∘ ord.symm) owner team.val capacity
  change assignedSum who team.val (fun c => suppliedSize N cell c) ≤ _
  rw [supplied_eq]
  rw [edge _ (crossSrc N cell),edge _ (crossDst N cell)]
  have ⟨del,raw⟩ := assigned_input_bounds result image team X pass
  exact Nat.add_le_add (inc.trans (Nat.mul_le_mul_left 2 raw))
    ((portDelivery.load_le who team.val).trans del)

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACellControlProgram.lean
section

/-! # Verified native pre-sidecar owned-cell header production -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM TypedTaskBuilder
open private both emit_exact from OAI.Computability.BorderVNP.DiagonalReportOrder

private theorem updated (l : Layout) (i j k : ℕ) (z t : NatState) (old : l.Ready i j z)
    (keep : ∀ r : Reg, r.val < 20 → r ≠ 18 → r ≠ 19 → t.reg r=z.reg r)
    (ci : t.reg 18=i+1) (cj : t.reg 19=k) : l.Ready (i+1) k t := by
  intro r hr
  by_cases h : r=18
  · subst r; exact ci
  by_cases h' : r=19
  · subst r; exact cj
  rw [keep _ hr h h',old r hr]
  rcases r with ⟨r,rr⟩; change r < 20 at hr
  interval_cases r <;> first | rfl | contradiction

private theorem commit_effect (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (i w : ℕ)
    (z : NatState) (fit : l.Room w) (hi : i < l.cells) (h : l.Gathered mem i (l.before mem i) z)
    (hm : z.mem=l.image mem i) :
    commit.fixedSafe w pub z ∧ l.Ready (i+1) (l.before mem (i+1)) (commit.fixedEval pub z) ∧
      (commit.fixedEval pub z).mem=l.image mem (i+1) := by
  let j := l.before mem i
  have ji : j < l.cells := (l.before_le mem i).trans_lt hi
  have he := emit_exact l mem pub w i j z h ji fit
  let b : Code := .ifEq 21 5 emit .nop
  let v := b.fixedEval pub z
  have team : z.reg 5=l.team := h.ready 5 (by decide)
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have idx : z.reg 18=i := h.ready 18 (by decide)
  have cur : z.reg 19=j := h.ready 19 (by decide)
  have ev : v=if l.owner mem i=l.team then both l mem i j z else z := by
    change (if z.reg 21=z.reg 5 then emit.fixedEval pub z else Code.nop.fixedEval pub z) = _
    rw [h.owner,team,he.2]
    rfl
  have sb : b.fixedSafe w pub z := by
    change (if z.reg 21=z.reg 5 then emit.fixedSafe w pub z else Code.nop.fixedSafe w pub z)
    split
    · exact he.1
    · trivial
  have same (r : Reg) (h19 : r ≠ 19) (h20 : r ≠ 20) : v.reg r=z.reg r := by
    rw [ev]; split <;> simp [both,h19,h20]
  have vx := (same 18 (by decide) (by decide)).trans idx
  have v1 := (same 1 (by decide) (by decide)).trans one
  have vj : v.reg 19=l.before mem (i+1) := by rw [ev,TypedTaskBuilder.Layout.before]; split <;> simp [both,cur,j]
  have vm : v.mem=l.image mem (i+1) := by rw [ev,Layout.image]; split <;> simp [both,hm,j]
  have s : commit.fixedSafe w pub z := by
    change b.fixedSafe w pub z ∧ v.reg 18 + v.reg 1 < 2^w
    refine ⟨sb,?_⟩; rw [vx,v1]; have := fit.result.1; omega
  have end' : commit.fixedEval pub z = ⟨Function.update v.reg 18 (i+1),v.mem⟩ := by
    change (Code.binary .add 18 18 1).fixedEval pub v=_
    simp only [Code.fixedEval,Code.evalNat,addressOp,vx,v1]
  rw [end']
  refine ⟨s,updated l i j _ z _ h.ready ?_ ?_ ?_,vm⟩
  · intro r hr h18 h19
    have h20 : r ≠ 20 := fun eq => by subst r; exact (by decide : ¬(20 : Reg).val < 20) hr
    exact (Function.update_of_ne h18 ..).trans (same r h19 h20)
  · change Function.update v.reg (18 : Reg) (i+1) 18=i+1
    simp
  · change Function.update v.reg (18 : Reg) (i+1) 19=l.before mem (i+1)
    rw [Function.update_of_ne (by decide : (19 : Reg) ≠ 18)]
    exact vj

private theorem body_run {w : ℕ} (l : Layout) (orig : ℕ → ℕ) (fit : l.Room w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (i : ℕ) (hi : i < l.cells) (s : Bank w) (m : Memory w)
    (hr : l.Ready i (l.before orig i) (.ofWords s m)) (hm : readings m=l.image orig i) :
    BoundedRun pub mac body s m body.slots (fun z => l.Ready (i+1) (l.before orig (i+1)) z ∧ z.mem=l.image orig (i+1)) := by
  have read (a : ℕ) (ha : l.inputs i a) : readings m a=orig a := by
    rw [hm]
    exact image_outside l orig hi.le (fit.inputApart i hi a ha)
  apply (gather_run pub mac s m l orig fit i _ hi hr read).seq
  rintro u mu ⟨h,memory⟩
  have hh := commit_effect l orig (readings pub) i w (.ofWords u mu) fit hi h (memory.trans hm)
  exact (commit.runFixed pub mac u mu hh.1).mono le_rfl (fun out eq => eq ▸ hh.2)

private theorem finish_run {w : ℕ} (l : Layout) (orig : ℕ → ℕ) (fit : l.Room w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (hp : (pub 0).val=l.frame) (s : Bank w) (m : Memory w)
    (r : l.Ready l.cells (l.before orig l.cells) (.ofWords s m)) (mem : readings m=l.image orig l.cells) :
    BoundedRun pub mac finish s m finish.slots (fun z => z.mem=l.published orig) := by
  have f : readings pub 0=l.frame := hp
  have n : readings s 19=l.before orig l.cells := r 19 (by decide)
  have hs : finish.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [finish,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,f]
    have := fit.frame.1; omega
  apply (finish.runFixed pub mac s m hs).mono le_rfl
  rintro z rfl
  simp (config := {decide:=true}) [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,f,n,mem,Layout.published]

/-- Real unsigned word-RAM execution producing both compact owned-cell tables and
their shared true count, before any private sidecar is parsed. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (fields : l.Fields (readings m)) (fit : l.Room w) :
    BoundedRun pub mac program s m (setup.slots+l.cells*(body.slots+1)+1+finish.slots)
      (fun z => z.mem=l.published (readings m)) := by
  let orig := readings m
  let P := fun i (z : NatState) => l.Ready i (l.before orig i) z ∧ z.mem=l.image orig i
  have first := (setup_run pub mac s m l hp fields fit).mono le_rfl (Q := P 0) (fun _ h => h)
  have loop (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.whileLt 18 6 body) u mu (l.cells*(body.slots+1)+1) (P l.cells) := by
    apply run_counted_loop pub mac 18 6 body l.cells body.slots P _ _ 0 (Nat.zero_le _) u mu start
    · intro i z h; exact ⟨h.1 18 (by decide),h.1 6 (by decide)⟩
    · intro i hi z mz h; exact body_run l orig fit pub mac i hi z mz h.1 h.2
  have tail (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.seq (.whileLt 18 6 body) finish) u mu (l.cells*(body.slots+1)+1+finish.slots)
        (fun z => z.mem=l.published orig) :=
    (loop u mu start).seq (fun v mv h => finish_run l orig fit pub mac hp v mv h.1 h.2)
  exact (first.seq tail).mono (by omega) (fun _ h => h)

/-- The native pre-sidecar producer has one positive execution and consumes no private
choice bits. Both compact output tables are determined by the live shared memory. -/
theorem native_program {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (fields : l.Fields (readings m)) (fit : l.Room w) :
    ∃ es t mt, Runs pub mac program s m es t mt ∧ readings mt=l.published (readings m) ∧
      traceCost es ≤ setup.slots+l.cells*(body.slots+1)+1+finish.slots ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs=es ∧ bits=es.map TeamRAM.Event.choices) := by
  obtain ⟨es,t,mt,run,cost,output⟩ := program_run pub mac s m l hp fields fit
  refine ⟨es,t,mt,run,output,cost,run.unsigned_events (by decide),?_⟩
  intro bits fs
  rw [Code.execute_iff_runs (by decide : program.withoutAccept=true)]
  constructor
  · rintro ⟨⟨u,mu,r⟩,hbits⟩
    obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) run
    exact ⟨rfl,hbits.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,run⟩,rfl⟩

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactBatchRow.lean
section

/-! # Reading and executing one packed cell-preparation task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Actual seed writes establish all payload bits in scratch memory and retain the suffix. -/
theorem Task.source_after_seed (t : Task) (m : Memory w) (hw : 0 < w) (input : t.Input m) :
    CompactWrite.Source (t.seed m) t.scratch t.payload := by
  intro j hj
  let bs := CompactMachine.externalRecords t.external
  let digits := bs.map (fun b => DiagonalResidueRAM.word w b.toNat)
  have len : digits.length = bs.length := List.length_map ..
  change j < (bs ++ t.suffix).length at hj
  change (putWords m t.scratch digits (t.scratch+j)).val = (bs++t.suffix)[j].toNat
  by_cases left : j < bs.length
  · let p : Fin digits.length := ⟨j,len ▸ left⟩
    have h := putWords_read m t.scratch digits p
    change putWords m t.scratch digits (t.scratch+j) = digits[j] at h
    rw [h, List.getElem_append_left left]
    simp only [digits, List.getElem_map]
    apply DiagonalResidueRAM.word_val
    have hh := Nat.one_lt_two_pow hw.ne'
    have hbit := (bs[j]).toNat_le
    omega
  · have le : bs.length ≤ j := by omega
    have pos : j-bs.length < t.suffix.length := by simp only [List.length_append] at hj; omega
    rw [putWords_outside m t.scratch (t.scratch+j) digits (Or.inr (by omega)), List.getElem_append_right le]
    have h := input.2 _ pos
    have hlen : bs.length = 12*t.external.length := CompactMachine.length_externalRecords _
    rwa [show t.scratch+12*t.external.length+(j-bs.length) = t.scratch+j by omega] at h

private theorem kept {table count i : ℕ} {s m es t mt} {c : Code} (r : Runs pub macros c s m es t mt)
    (h : Ready table count i s)
    (h39 : c.keeps 39 = true) (h2 : c.keeps 2 = true) (h32 : c.keeps 32 = true)
    (h33 : c.keeps 33 = true) (h34 : c.keeps 34 = true) (h35 : c.keeps 35 = true) :
    Ready table count i t := by
  simpa only [Ready,r.keepsReg h39,r.keepsReg h2,r.keepsReg h32,r.keepsReg h33,
    r.keepsReg h34,r.keepsReg h35] using h

private theorem fetch_run {table count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready table count i s) (row : a.Stored m table i)
    (fits : table+5*count ≤ 2^w) (hi : i < count) :
    ∃ es t, Runs pub macros fetch s m es t m ∧ traceCost es ≤ fetch.slots ∧ Ready table count i t ∧
      (t 3).val = a.extBase ∧ (t 4).val = a.external.length ∧ (t 5).val = a.scratch ∧
      (t 37).val = a.payload.length ∧ (t 38).val = a.dest := by
  have control := ready
  obtain ⟨one,_,base,_,ix,stride⟩ := control
  change readings s 39 = 1 at one
  change readings s 32 = table at base
  change readings s 34 = i at ix
  change readings s 35 = 5 at stride
  have safe : fetch.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetch, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOpFits,addressOp,base,ix,stride,one]
    omega
  obtain ⟨es,t,r,c,eq⟩ := fetch.runReadOnly pub macros m s safe
  obtain ⟨h0,h1,h2,h3,h4⟩ := row
  refine ⟨es,t,r,c,kept r ready (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  change readings t 3 = _ ∧ readings t 4 = _ ∧ readings t 5 = _ ∧ readings t 37 = _ ∧ readings t 38 = _
  rw [eq]
  simp (config := {decide := true}) [fetch, Code.block, Code.evalNat, addressOp,base,ix,stride,one]
  exact ⟨h0,h1,h2,h3,h4⟩

private theorem move_run (s : Bank w) (m : Memory w) :
    ∃ t, Runs pub macros move s m [tick w,tick w,tick w] t m ∧ t 3=s 5 ∧ t 4=s 37 ∧ t 5=s 38 := by
  let a := Function.update s 3 (s 5)
  let b := Function.update a 4 (a 37)
  let c := Function.update b 5 (b 38)
  have h : Runs pub macros (.copy 3 5) s m [tick w] a m := .localStep m rfl rfl
  have j : Runs pub macros (.copy 4 37) a m [tick w] b m := .localStep m rfl rfl
  have k : Runs pub macros (.copy 5 38) b m [tick w] c m := .localStep m rfl rfl
  exact ⟨_,h.seq (j.seq k),by simp (config := {decide := true}) [c,b,a]⟩

/-- The actual table read and two writers complete one task, preserve the high control
registers, and advance the loop cursor. The bound charges the seed and payload lengths separately. -/
theorem body_run {table count i : ℕ} (a : Task) (s : Bank w) (m : Memory w) (hw : 0 < w)
    (ready : Ready table count i s) (hi : i < count) (room : table+5*count ≤ 2^w)
    (row : a.Stored m table i) (input : a.Input m) (fit : a.Fits w) :
    ∃ es u, Runs pub macros body s m es u (a.write m) ∧ traceCost es ≤ a.cost ∧ Ready table count (i+1) u := by
  obtain ⟨xs,x,fr,fc,hx,x3,x4,x5,x37,x38⟩ := fetch_run (pub := pub) (macros := macros) a s m ready row room hi
  obtain ⟨ys,y,seed,sc,_⟩ := ExternalSeed.writer_runs (pub := pub) (macros := macros)
    x m a.external hw x3 x4 x5 input.1 fit.extSeparate fit.ext fit.prefixFit
  have hy : Ready table count i y :=
    kept seed hx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z,mv,z3,z4,z5⟩ := move_run (pub := pub) (macros := macros) y (a.seed m)
  have hz := kept mv hy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k (j : Reg) (hj : ExternalSeed.writer.keeps j = true) : y j = x j := seed.keepsReg hj
  have bs : (z 3).val = a.scratch := (congrArg Fin.val (z3.trans (k 5 (by decide)))).trans x5
  have bl : (z 4).val = a.payload.length := (congrArg Fin.val (z4.trans (k 37 (by decide)))).trans x37
  have bd : (z 5).val = a.dest := (congrArg Fin.val (z5.trans (k 38 (by decide)))).trans x38
  obtain ⟨zs,v,pack,pc⟩ := CompactWrite.writer_runs (pub := pub) (macros := macros) z (a.seed m)
    a.payload hw hz.2.1 bs bl bd (a.source_after_seed m hw input) fit.packSeparate fit.scratch fit.dest
  have hv := kept pack hz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let u := Function.update v 34 (BinaryOp.add.eval (v 34) (v 39))
  have inc : Runs pub macros (.binary .add 34 34 39) v (a.write m) [tick w] u (a.write m) := .localStep _ rfl rfl
  refine ⟨_,u,fr.seq (seed.seq (mv.seq (pack.seq inc))),?_,?_⟩
  · simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    change _ + (_ + (3+(_+1))) ≤ a.cost
    unfold Task.cost
    change _ ≤ _ + 3 + _ + _ + 2 + 1
    omega
  · obtain ⟨one,width,base,size,index,stride⟩ := hv
    have bound := size.symm.trans_lt (v 33).isLt
    simp (config := {decide := true}) [Ready,u,BinaryOp.eval,Fin.val_add,one,width,base,size,index,
      stride,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactBatchScan.lean
section

/-! # Native batch scan over all compact cell inputs

The scan executes one physical seed writer and one physical packer per cell. Its tick
allowance sums the actual per-row payload and external lengths, including the loop guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {table count : ℕ}

private theorem setup_run (s : Bank w) (m : Memory w) (five : 5 < 2^w)
    (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready table count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change 1 < 2^w ∧ 0 < 2^w ∧ 5 < 2^w
    exact ⟨by omega, Nat.two_pow_pos _, five⟩
  obtain ⟨es,t,r,c,he⟩ := setup.runReadOnly pub macros m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 39 = 1 ∧ readings t 2 = w ∧ readings t 32 = table ∧
    readings t 33 = count ∧ readings t 34 = 0 ∧ readings t 35 = 5
  rw [he]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readings,width,base,len]

private theorem loop_run (m : Memory w) (tasks : ℕ → Task) (hw : 0 < w)
    (space : table+5*count ≤ 2^w) (rows : ∀ i < count,
      (tasks i).Stored (written m tasks i) table i ∧ (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w)
    (i : ℕ) (le : i ≤ count) (s : Bank w) (h : Ready table count i s) :
    ∃ es t, Runs pub macros (.whileLt 34 33 body) s (written m tasks i) es t (written m tasks count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, ((tasks j).cost+1))+1 ∧ Ready table count count t := by
  by_cases last : i = count
  · subst i
    have guard : ¬ s 34 < s 33 := show ¬ (s 34).val < (s 33).val by rw [h.2.2.2.1,h.2.2.2.2.1]; omega
    exact ⟨_,s,Runs.whileDone guard,by change 1 ≤ _; omega,h⟩
  · have lt : i < count := by omega
    have guard : s 34 < s 33 := show (s 34).val < (s 33).val by rw [h.2.2.2.1,h.2.2.2.2.1]; exact lt
    obtain ⟨stored,input,fit⟩ := rows i lt
    obtain ⟨xs,u,first,c₁,ready⟩ := body_run (pub := pub) (macros := macros)
      (tasks i) s (written m tasks i) hw h lt space stored input fit
    obtain ⟨ys,t,rest,c₂,done⟩ := loop_run m tasks hw space rows (i+1) lt u ready
    refine ⟨_,t,Runs.whileStep guard first rest,?_,done⟩
    change 1+traceCost (xs++ys) ≤ _
    rw [show traceCost (xs++ys) = traceCost xs + traceCost ys from VPVNP.RAMBuckets.cost_append ..,
      Finset.sum_eq_sum_Ico_succ_bot lt]
    omega
termination_by count-i

/-- Execute all public descriptor rows, producing the exact accumulated word memory and
paying the sum of the actual task lengths. The team index and public frame are not needed
by this preparation phase. -/
theorem scan_run (s : Bank w) (m : Memory w) (tasks : ℕ → Task) (five : 5 < 2^w)
    (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count)
    (space : table+5*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) table i ∧
      (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w) :
    ∃ es t, Runs pub macros scan s m es t (written m tasks count) ∧
      traceCost es ≤ setup.slots+(∑ i ∈ range count, ((tasks i).cost+1))+1 ∧ Ready table count count t := by
  have hw : 0 < w := by
    cases w with
    | zero => contradiction
    | succ w => exact Nat.succ_pos _
  obtain ⟨xs,u,first,c₁,ready⟩ := setup_run (pub := pub) (macros := macros) s m five width base len
  obtain ⟨ys,t,rest,c₂,done⟩ := loop_run m tasks hw space rows 0 (Nat.zero_le _) u ready
  refine ⟨_,t,first.seq rest,?_,done⟩
  rw [show traceCost (xs++ys) = traceCost xs + traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at c₂
  omega

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactPrepared.lean
section

/-! # Chronological histories of the combined sparse-command preparation and dispatch

The preparation prefix is a genuine execution of the fixed word-level batch scan. It is
deterministic and has positive sign at every instruction. Each subsequent private call
uses its assigned burst in the memory produced by the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Native preparation of the physical bursts followed by signed execution of the cell rows. -/
def prepareDispatch : Code := .seq scan callOwnedCells

private def appendPrefix (pre : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) ↪ List (TeamRAM.Event w) :=
  ⟨(pre ++ ·), fun _ _ h => List.append_cancel_left h⟩

/-- All complete chronological histories, including the actual deterministic preparation. -/
noncomputable def preparedHistories (pre : List (TeamRAM.Event w)) (f : Frame)
    (pub : Arg → Word w) (mt : Memory w) (choices : List (Word w) → Finset Outcome) :
    Finset (List (TeamRAM.Event w)) :=
  (f.histories pub mt choices).map (appendPrefix pre)

/-- Membership in the finite set is exact acceptance by the combined assembled program,
with its full choice tape and the true memory after preparation. -/
theorem mem_prepared_iff_of {c : Code} (det : c.deterministic = true) (normal : c.withoutAccept = true) {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros c s m pre t mt)
    {choices : List (Word w) → Finset Outcome} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w)
    {es : List (TeamRAM.Event w)} {bits : List (List Bool)} :
    TeamRAM.execute ((c.seq callOwnedCells).program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es ∈ preparedHistories pre (Frame.ofMemory pub mt) pub mt choices ∧ es.map TeamRAM.Event.choices = bits := by
  rw [Code.execute_iff_runs (by simp only [Code.withoutAccept,normal,show callOwnedCells.withoutAccept = true by decide,Bool.and_self] : (c.seq callOwnedCells).withoutAccept = true)]
  apply and_congr_left
  intro _
  unfold preparedHistories
  rw [Finset.mem_map]
  constructor
  · rintro ⟨z,mz,r⟩
    obtain ⟨u,mu,xs,ys,rfl,first,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic det first
    exact ⟨ys,(Frame.mem_histories spec frameFit room ys).2 rest.execute,rfl⟩
  · rintro ⟨ys,mem,rfl⟩
    have e := (Frame.mem_histories (s := t) spec frameFit room ys).1 mem
    obtain ⟨⟨u,mu,rest⟩,_⟩ := (Code.execute_iff_runs (by decide : callOwnedCells.withoutAccept = true)).1 e
    exact ⟨u,mu,prep.seq rest⟩

/-- Membership in the finite set is exact acceptance by the combined assembled program,
with its full choice tape and the true memory after preparation. -/
theorem mem_prepared_iff {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros scan s m pre t mt)
    {choices : List (Word w) → Finset Outcome} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w)
    {es : List (TeamRAM.Event w)} {bits : List (List Bool)} :
    TeamRAM.execute (prepareDispatch.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es ∈ preparedHistories pre (Frame.ofMemory pub mt) pub mt choices ∧ es.map TeamRAM.Event.choices = bits :=
  mem_prepared_iff_of (by decide) (by decide) prep spec frameFit room

/-- Including the physical preparation in every history preserves the sum of its signed weights. -/
theorem sum_prepared_of {c : Code} (unsigned : c.unsigned = true) {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros c s m pre t mt) (f : Frame) (choices : List (Word w) → Finset Outcome) :
    ∑ es ∈ preparedHistories pre f pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ∑ es ∈ f.histories pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod := by
  have pos : (pre.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod = 1 := by
    apply List.prod_eq_one
    intro n hn
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
    simp [(prep.unsigned_events unsigned e he).2, TeamRAM.Sign.value]
  rw [preparedHistories, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro es _
  change ((pre ++ es).map _).prod = _
  rw [List.map_append, List.prod_append, pos, one_mul]

/-- Including the physical preparation in every history preserves the sum of its signed weights. -/
theorem sum_prepared {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros scan s m pre t mt) (f : Frame) (choices : List (Word w) → Finset Outcome) :
    ∑ es ∈ preparedHistories pre f pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ∑ es ∈ f.histories pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod :=
  sum_prepared_of (by decide) prep f choices

/-- Per-owned-row relation between the physical batch task and the sparse-command generator
input. The suffix carries the serialized sparse statement, whose body is already placed. -/
structure SparseRows (f : Frame) (m : Memory w) (tasks : ℕ → Task) (count d h n : ℕ)
    (cells : ℕ → CellInput) : Prop where
  /-- A live row points to the output of a task that contains its true boundary bits and
  its serialized sparse-command suffix. -/
  task : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ j < count,
    (m (f.address i+1)).val = (tasks j).dest ∧
    (m (f.address i+2)).val = (CompactFrame.pack w (tasks j).payload).length ∧
    (tasks j).external = (cells i).external ∧
    (tasks j).suffix = serialized d ((cells i).directory.program (cells i).privateWires)
  /-- Every owned row fits the native square-root burst allowance. -/
  cap : ∀ i < f.count, (m (f.address i)).val = f.team → (m (f.address i+2)).val ≤ TeamScales.width n (1/2)
  /-- Every serialized body fits the fixed finite generator. -/
  depth : ∀ i < f.count, (m (f.address i)).val = f.team →
    ((cells i).directory.program (cells i).privateWires).FitsDepth d h
  /-- All native private executions fit the paper's clock. -/
  clock : ∀ i < f.count, (m (f.address i)).val = f.team → 2*(cells i).allowance w d ≤ n^25

/-- The combined native program computes the product of the sparse signed cell values.
The word arguments are produced by the real preparation run and remain live at each call. -/
theorem native_sparse_sum {table count d h n : ℕ} (s : Bank w) (m : Memory w) (tasks : ℕ → Task)
    (five : 5 < 2^w) (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count)
    (space : table+5*count ≤ 2^w) (alloc : Allocation w table count tasks)
    (init : ∀ j < count, (tasks j).Stored m table j ∧ (tasks j).Input m ∧ (tasks j).Fits w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count))
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (cells : ℕ → CellInput) (layout : SparseRows (Frame.ofMemory pub m) m tasks count d h n cells)
    (routines : TeamOpcode.Macros w 8) :
    let mt := written m tasks count
    let f := Frame.ofMemory pub m
    let mac := install (generate d h) n routines
    let cs := choices (generate d h) n
    ∃ pre t, Runs pub mac scan s m pre t mt ∧
      traceCost pre ≤ setup.slots+(∑ j ∈ Finset.range count, ((tasks j).cost+1))+1 ∧
      (∀ bits es, TeamRAM.execute (prepareDispatch.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ preparedHistories pre f pub mt cs ∧ es.map TeamRAM.Event.choices = bits) ∧
      ∑ es ∈ preparedHistories pre f pub mt cs, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro mt f mac cs
  obtain ⟨pre,t,prep,cost,_⟩ := scan_run (pub := pub) (macros := mac) s m tasks five width base len space
    (alloc.ready m init)
  obtain ⟨ff,fields⟩ := preserve_directory m pub frame rows
  have owner (i : ℕ) (hi : i < f.count) : mt (f.address i) = m (f.address i) :=
    fields i hi 0 (by decide)
  have hw : 0 < w := by cases w with | zero => contradiction | succ w => exact Nat.succ_pos _
  have words (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
      TeamRAM.previous mt (f.burst mt i) = CompactFrame.pack w (serialized d (cells i).stmt) := by
    obtain ⟨j,hj,ptr,size,ext,suff⟩ := layout.task i hi ((owner i hi) ▸ own)
    have h := alloc.row_result m pub frame rows hi hj ptr size
    rw [ff, Task.payload, ext, suff] at h
    simpa only [CellInput.stmt, serialized_withExternal] using h
  have span (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
      (mt (f.address i+1)).val+(mt (f.address i+2)).val ≤ 2^w := by
    obtain ⟨j,hj,ptr,size,_,_⟩ := layout.task i hi ((owner i hi) ▸ own)
    rw [show mt (f.address i+1) = m (f.address i+1) from fields i hi 1 (by decide),
      show mt (f.address i+2) = m (f.address i+2) from fields i hi 2 (by decide),ptr,size]
    exact (init j hj).2.2.dest
  refine ⟨pre,t,prep,cost,?_,?_⟩
  · intro bits es
    have finalRoom : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ room
    simpa only [ff] using (mem_prepared_iff prep (mem_choices (generate d h) n routines) frameFit finalRoom
      (es := es) (bits := bits))
  · have bound (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
        (mt (f.address i+2)).val ≤ TeamScales.width n (1/2) := by
      rw [show mt (f.address i+2) = m (f.address i+2) from fields i hi 2 (by decide)]
      exact layout.cap i hi ((owner i hi) ▸ own)
    rw [sum_prepared prep, sparse_directory_sum pub cells hw span bound words
      (fun i hi own => layout.depth i hi ((owner i hi) ▸ own))
      (fun i hi own => layout.clock i hi ((owner i hi) ▸ own))]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      have lt : i < f.count := by simpa using hi
      rw [owner i lt]
    rw [same]

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAFiniteScalarCall.lean
section

/-! # A native second call on the checked finite-field subtotal suffix

The ordinary writer reads the subtotal bits at the true source address. Its final
cursor names the word with the terminator; the RAM subtracts the output base and
adds one to supply the actual packed count to fixed routine one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarCall

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

variable {w src dst : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Recover the true packed length from the last store address and the retained base. -/
def count : Code := .block [.binary .sub 15 7 5, .constant 1 1, .binary .add 15 15 1]

/-- Both the packer and the arithmetic precede the field-returning private call. -/
def prepare : Code := .seq CompactWrite.writer count

/-- Execute the finite-field scalar routine on the true contiguous packed subtotal suffix. -/
def code : Code := .seq prepare (.call 1 5 15)

/-- Exact native event of the deterministic scalar routine, in chronological word order. -/
def event (dst : ℕ) (words : List (Word w)) : TeamRAM.Event w := ⟨.burst dst words.length,words,[],.plus⟩

/-- The native outer writer and cursor arithmetic supply the true output operands. -/
theorem prepare_run (s : Bank w) (m : Memory w) (bits : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (len : readings s 4 = bits.length)
    (dest : readings s 5 = dst) (source : CompactWrite.Source m src bits)
    (separate : CompactWrite.Disjoint src bits.length dst (CompactFrame.pack w bits).length)
    (srcFit : src+bits.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bits).length ≤ 2^w)
    (countFit : (CompactFrame.pack w bits).length < 2^w) :
    let words := CompactFrame.pack w bits
    let mem := putWords m dst words
    ∃ es t, Runs pub macros prepare s m es t mem ∧
      traceCost es ≤ CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bits.length+2+count.slots ∧
      (t 5).val=dst ∧ (t 15).val=words.length := by
  intro words mem
  obtain ⟨fs,u,mu,pack,cost,memEq,cur⟩ := CompactWrite.writer_run_cursor (pub:=pub) (macros:=macros)
    s m bits hw width base len dest source separate srcFit dstFit
  have hm : mu = mem := funext fun a => Fin.ext (congrFun memEq a)
  subst mu
  have dest' : readings u 5 = dst := (congrArg Fin.val (pack.keepsReg (by decide : CompactWrite.writer.keeps 5 = true))).trans dest
  have clen : words.length = (2*bits.length)/w+1 := by
    rw [show words = CompactFrame.pack w bits from rfl,CompactFrame.length_pack,←CompactFrame.wordCount,
      CompactFrame.wordCount_terminator hw]
  have bound : (2*bits.length)/w+1 < 2^w := clen ▸ countFit
  change readings u 7 = dst + (2*bits.length)/w at cur
  have safe : count.safeReadOnly w (readings pub) (readings mem) (readings u) := by
    simp (config := {decide := true}) [count,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,cur,dest']
    omega
  obtain ⟨ys,t,next,hc,hr⟩ := count.runReadOnly pub macros mem u safe
  refine ⟨_,t,pack.seq next,?_,?_,?_⟩
  · rw [show traceCost (fs++ys) = traceCost fs + traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact (congrArg Fin.val (next.keepsReg (by decide : count.keeps 5=true))).trans dest'
  · change readings t 15 = words.length
    rw [hr,clen]
    simp (config := {decide := true}) [count,Code.block,Code.evalNat,addressOp,cur,dest']

/-- The complete native scalar call has exactly one successful trace, independently of
the value of the field element. Its final event reads precisely the newly packed words. -/
theorem run (s : Bank w) (m : Memory w) (bits : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (len : readings s 4 = bits.length)
    (dest : readings s 5 = dst) (source : CompactWrite.Source m src bits)
    (separate : CompactWrite.Disjoint src bits.length dst (CompactFrame.pack w bits).length)
    (srcFit : src+bits.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bits).length ≤ 2^w)
    (countFit : (CompactFrame.pack w bits).length < 2^w)
    (scalar : ∀ bs, macros 1 (CompactFrame.pack w bits) bs = if bs.isEmpty then some .plus else none) :
    let words := CompactFrame.pack w bits
    let mem := putWords m dst words
    ∃ pre t, Runs pub macros prepare s m pre t mem ∧ Runs pub macros code s m (pre++[event dst words]) t mem ∧
      traceCost (pre++[event dst words]) ≤ CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bits.length+
        2+count.slots+1+words.length ∧
      ∀ es u mu, Runs pub macros code s m es u mu → es=pre++[event dst words] ∧ u=t ∧ mu=mem := by
  intro words mem
  obtain ⟨pre,t,prep,cost,pointer,size⟩ := prepare_run (pub:=pub) (macros:=macros)
    s m bits hw width base len dest source separate srcFit dstFit countFit
  change (t 15).val = words.length at size
  change Runs pub macros prepare s m pre t mem at prep
  have read : TeamRAM.previous mem (.burst dst words.length) = words := CompactWrite.previous_putWords ..
  have called : Runs pub macros (.call 1 5 15) t mem [event dst words] t mem := by
    rw [private_iff]
    dsimp only
    rw [pointer,size,read]
    exact ⟨dstFit,rfl,rfl,([], .plus),by simpa only [List.isEmpty_nil,ite_true] using scalar [],rfl⟩
  refine ⟨pre,t,prep,prep.seq called,?_,?_⟩
  · rw [show traceCost (pre++[event dst words]) = traceCost pre + traceCost [event dst words] from VPVNP.RAMBuckets.cost_append ..]
    change traceCost pre + (1 + words.length + 0) ≤ _
    omega
  · intro es u mu r
    obtain ⟨v,mv,gs,fs,rfl,first,last⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) first
    obtain ⟨_,rfl,rfl,o,path,rfl⟩ := private_iff.mp last
    rw [pointer,size,read,scalar] at path
    obtain ⟨choices,sign⟩ : o.1=[] ∧ o.2=.plus := by
      cases h : o.1 <;> simp_all
    rw [pointer,size,read,choices,sign]
    exact ⟨rfl,rfl,rfl⟩

end RoutingISA.FiniteScalarCall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAFiniteScalarRow.lean
section

/-! # Recovering the true finite-field subtotal suffix from a prepared task

The seven-word task identifies its cell by the stored call-row address. The team
loads this cell's actual report width and packs the last bits of the external bank
into its reusable scratch region.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- Address computation after loading the existing seven-word task. Registers 50,
51, and 52 contain the call-directory base, the actual-tail table base, and three. -/
def suffix : Code := .block [.binary .sub 15 46 50,.binary .div 15 15 52,.binary .add 15 51 15,
  .load 12 15,.binary .sub 13 5 12,.binary .add 3 4 13,.copy 4 12,.copy 5 6,.copy 2 40]

/-- The row preparation is a deterministic native read of the compact directory and
the actual tail-length column. -/
def locate : Code := .seq TypedBatch.fetch suffix

/-- Counted cursor advance after returning from fixed field macro one. -/
def advance : Code := .binary .add 43 43 47

/-- Complete instructions of one scalar row of the team. -/
def body : Code := .seq locate (.seq FiniteScalarCall.code advance)

/-- Retained task-table and tail-table registers at each row. -/
def Ready {w : ℕ} (table count calls tails i : ℕ) (s : Bank w) : Prop :=
  TypedBatch.Ready table count i s ∧ (s 50).val=calls ∧ (s 51).val=tails ∧ (s 52).val=3

/-- The source task has this global cell number and these bit-major claim values.
The preceding bits in the exterior bank are the canonical supplied ports. -/
structure Row where
  /-- Decoded seven-word task specifying the cell buffers and its call-directory address. -/
  task : TypedBatch.Task
  /-- Global cell index recovered from the call-row address to look up the report length. -/
  cell : ℕ
  /-- Supplied port bits that precede the report in the external bank. -/
  supplied : List Bool
  /-- Bit-major subtotal claims packed into scratch words for the scalar routine. -/
  claims : List Bool

/-- The actual report-bit source address. -/
def Row.src (r : Row) := r.task.cell.externalBase+r.supplied.length

/-- The packed report words delivered to the scalar routine. -/
def Row.words (r : Row) (w : ℕ) := CompactFrame.pack w r.claims

/-- The new memory consists of the original bank with the packed claims stored
in the task's existing reusable scratch interval. -/
def Row.image {w : ℕ} (r : Row) (m : Memory w) := putWords m r.task.cell.scratchBase (r.words w)

/-- Exact addressing and contents in the shared bank on entry to this scalar row. -/
structure Stored {w : ℕ} (r : Row) (m : Memory w) (table calls tails i : ℕ) : Prop where
  task : r.task.Stored m table i
  call : r.task.callRow=calls+3*r.cell
  tail : (m (tails+r.cell)).val=r.claims.length
  bank : r.task.cell.external=r.supplied++r.claims
  bits : CompactWrite.Source m r.src r.claims

/-- Word-range and disjointness conditions for the public tail read and packed scratch output. -/
structure Fits (r : Row) (w tails : ℕ) : Prop where
  index : tails+r.cell < 2^w
  start : r.src < 2^w
  source : r.src+r.claims.length ≤ 2^w
  dest : r.task.cell.scratchBase+(r.words w).length ≤ 2^w
  count : (r.words w).length < 2^w
  apart : CompactWrite.Disjoint r.src r.claims.length r.task.cell.scratchBase (r.words w).length

variable {w table count calls tails i : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem locate_run (r : Row) (s : Bank w) (m : Memory w) (ready : Ready table count calls tails i s)
    (stored : Stored r m table calls tails i) (fit : Fits r w tails) (hi : i < count) (space : table+7*count ≤ 2^w) :
    ∃ es t, Runs pub mac locate s m es t m ∧ traceCost es ≤ locate.slots ∧
      readings t 2=w ∧ readings t 3=r.src ∧ readings t 4=r.claims.length ∧ readings t 5=r.task.cell.scratchBase := by
  obtain ⟨fs,u,fetch,hf,kept,reg,cr⟩ := TypedBatch.fetch_run (pub:=pub) (macros:=mac) r.task s m ready.1 stored.task hi space
  have c0 : readings u 50 = calls := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 50=true))).trans ready.2.1
  have t0 : readings u 51 = tails := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 51=true))).trans ready.2.2.1
  have three : readings u 52 = 3 := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 52=true))).trans ready.2.2.2
  have addr : readings u 46 = calls+3*r.cell := cr.trans stored.call
  have width : readings u 40=w := kept.1
  have ext : readings u 5 = r.supplied.length+r.claims.length := reg.externalLength.trans (by rw [stored.bank,List.length_append])
  have tail : readings m (tails+r.cell) = r.claims.length := stored.tail
  have safe : suffix.safeReadOnly w (readings pub) (readings m) (readings u) := by
    simp (config := {decide := true}) [suffix,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      c0,t0,three,addr,ext,reg.externalBase,tail]
    exact ⟨fit.index,fit.start⟩
  obtain ⟨gs,t,run,hg,hreg⟩ := suffix.runReadOnly pub mac m u safe
  refine ⟨_,t,fetch.seq run,?_,?_⟩
  · rw [show traceCost (fs++gs) = traceCost fs + traceCost gs from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add hf hg
  · rw [hreg]
    simp (config := {decide := true}) [suffix,Code.block,Code.evalNat,addressOp,
      c0,t0,three,addr,ext,reg.externalBase,reg.scratch,tail,width,Row.src]

/-- Native tick allowance for this one local task, including its scalar burst read.
The outer loop guard is charged separately. -/
def Row.cost (r : Row) (w : ℕ) := locate.slots + CompactWrite.setup.slots + (CompactWrite.step.slots+1)*r.claims.length +
  2+FiniteScalarCall.count.slots+1+(r.words w).length+1

/-- Every returning path of this row has the same positive outer trace and scalar
burst. The exposed deterministic prefix and exact event support field reweighting. -/
theorem body_run (r : Row) (s : Bank w) (m : Memory w) (hw : 0 < w) (ready : Ready table count calls tails i s)
    (stored : Stored r m table calls tails i) (fit : Fits r w tails) (hi : i < count) (space : table+7*count ≤ 2^w)
    (scalar : ∀ bs, mac 1 (r.words w) bs = if bs.isEmpty then some .plus else none) :
    ∃ pre u t, Runs pub mac (.seq locate FiniteScalarCall.prepare) s m pre u (r.image m) ∧
      let es := pre ++ [FiniteScalarCall.event r.task.cell.scratchBase (r.words w),tick w]
      Runs pub mac body s m es t (r.image m) ∧ traceCost es ≤ r.cost w ∧ Ready table count calls tails (i+1) t ∧
      ∀ gs v mv, Runs pub mac body s m gs v mv → gs=es ∧ v=t ∧ mv=r.image m := by
  obtain ⟨fs,a,loc,hf,width,src,num,dest⟩ := locate_run (pub:=pub) (mac:=mac) r s m ready stored fit hi space
  obtain ⟨gs,u,prep,call,cost,unique⟩ := FiniteScalarCall.run (pub:=pub) (macros:=mac) a m r.claims hw
    width src num dest stored.bits fit.apart fit.source fit.dest fit.count scalar
  have prior := loc.seq call
  have live : Ready table count calls tails i u := by
    simp only [Ready,TypedBatch.Ready,prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 40=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 41=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 42=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 43=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 44=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 47=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 50=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 51=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 52=true)]
    exact ready
  let v := Function.update u (43 : Reg) (VPVNP.BurstRAM.PrivateRAM.BinaryOp.add.eval (u 43) (u 47))
  have incr : Runs pub mac advance u (r.image m) [tick w] v (r.image m) := .localStep _ rfl rfl
  have eq : (fs++gs)++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w),tick w] =
      fs++((gs++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w)])++[tick w]) := by simp
  refine ⟨_,u,v,loc.seq prep,?_,?_,?_,?_⟩
  · rw [eq]; exact loc.seq (call.seq incr)
  · rw [eq]
    rw [show traceCost (fs++((gs++[_])++[_])) = traceCost fs+(traceCost (gs++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w)])+1) by
      rw [traceCost,VPVNP.RAMBuckets.cost_append,VPVNP.RAMBuckets.cost_append]; rfl]
    dsimp only [Row.cost,Row.words]
    omega
  · obtain ⟨⟨hw0,hb,hn,hix,hs,h1⟩,hc,ht,h3⟩ := live
    have hlim := hn ▸ (u 42).isLt
    simp (config := {decide := true}) [Ready,TypedBatch.Ready,v,VPVNP.BurstRAM.PrivateRAM.BinaryOp.eval,
      Fin.val_add,hw0,hb,hn,hix,hs,h1,hc,ht,h3,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]
  · intro es z mz hr
    obtain ⟨a',m',ts,ys,rfl,first,rest⟩ := Runs.seq_iff.mp hr
    obtain ⟨rfl,rfl,rfl⟩ := loc.unique_of_deterministic (by decide) first
    obtain ⟨b',mb,hs,ks,rfl,second,last⟩ := Runs.seq_iff.mp rest
    obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ second
    obtain ⟨rfl,rfl,rfl⟩ := incr.unique_of_deterministic (by decide) last
    exact ⟨eq.symm,rfl,rfl⟩

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNativeFields.lean
section

/-! # Genuine gap and live-field emissions of the sparse exterior writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Compose two physical writes while retaining their exact memory images
and the instruction trace of the first pass. -/
theorem append_run {a b : Code} {s : Bank w} {m : Memory w} {d f : ℕ} {bs cs : List Bool}
    (first : BoundedRun pub mac a s m d (Output (.ofWords s m) bs))
    (rest : ∀ t mt es, Runs pub mac a s m es t mt → Output (.ofWords s m) bs (.ofWords t mt) →
      BoundedRun pub mac b t mt f (Output (.ofWords t mt) cs)) :
    BoundedRun pub mac (.seq a b) s m (d+f) (Output (.ofWords s m) (bs++cs)) := by
  obtain ⟨es,t,mt,r,hr,eff⟩ := first
  obtain ⟨fs,z,mz,g,hg,out⟩ := rest t mt es r eff
  exact ⟨_,z,mz,r.seq g,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hg),eff.append out⟩

/-- Physical preservation of the constants consumed by all field encoders. -/
theorem keeps_constants {c : Code} {s m t mt es} (r : Runs pub mac c s m es t mt)
    (h₀ : c.keeps 0=true) (h₁ : c.keeps 1=true) (h₂ : c.keeps 18=true)
    (h : Constants (readings s)) : Constants (readings t) :=
  ⟨(congrArg Fin.val (r.keepsReg h₀)).trans h.1,(congrArg Fin.val (r.keepsReg h₁)).trans h.2.1,
    (congrArg Fin.val (r.keepsReg h₂)).trans h.2.2⟩

/-- Write one list marker directly to shared memory. -/
theorem marker_run (v : Reg) (b : Bool) (s : Bank w) (m : Memory w) (const : Constants (readings s))
    (sep : v ≠ 20) (val : readings s v = b.toNat) (room : readings s 20+1<2^w) :
    BoundedRun pub mac (emit false v) s m 4 (Output (.ofWords s m) [b]) :=
  (emit_run false s m v sep b val const room).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- Encode an arbitrary fitting gap in time linear in its binary width. -/
theorem gap_run (s : Bank w) (m : Memory w) (a : ℕ) (const : Constants (readings s))
    (reg : readings s 16=a) (room : readings s 20+(codeWord a.bits).length<2^w) :
    BoundedRun pub mac gap s m (11*a.bits.length+3) (Output (.ofWords s m) (codeWord a.bits)) := by
  rw [codeWord_pair] at room ⊢
  simp only [List.length_append,List.length_singleton] at room
  have core := inner_run (pub:=pub) (macros:=mac) false a s m const reg
    (by change readings s 20+(pairWord a.bits).length<2^w; omega)
  apply (append_run (first := core.mono le_rfl fun z h => (⟨h.2.1,h.2.2⟩ : Output _ (pairWord a.bits) z))
    (f:=2) ?_).mono (by omega) fun _ h => h
  intro t mt es r eff
  have cursor : readings t 20=readings s 20+(pairWord a.bits).length := eff.cursor
  exact (CellPacketCopy.appendOne_run t mt (keeps_constants r (by decide) (by decide) (by decide) const)
    (by omega)).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- Read every true live bit once, quoting its value, then emit the delimiter. -/
theorem value_run (s : Bank w) (m : Memory w) (bs : List Bool) (const : Constants (readings s))
    (stop : readings s 15=readings s 14+bs.length) (input : CompactWrite.Source m (readings s 14) bs)
    (apart : CompactWrite.Disjoint (readings s 14) bs.length (readings s 20) (codeWord bs).length)
    (room : readings s 20+(codeWord bs).length<2^w) :
    BoundedRun pub mac value s m (7*bs.length+3) (Output (.ofWords s m) (codeWord bs)) := by
  rw [codeWord_pair] at apart room ⊢
  simp only [List.length_append,List.length_singleton] at apart room
  have core := CellPacketCopy.copy_run (pub:=pub) (macros:=mac) true s m bs const stop
    (fun i => input i i.isLt) (split_apart apart).1
    (by change readings s 20+(pairWord bs).length<2^w; omega)
  apply (append_run (first := core.mono le_rfl fun z h => (⟨h.2.2.1,h.2.2.2⟩ : Output _ (pairWord bs) z))
    (f:=2) ?_).mono (by omega) fun _ h => h
  intro t mt es r eff
  have cursor : readings t 20=readings s 20+(pairWord bs).length := eff.cursor
  exact (CellPacketCopy.appendOne_run t mt (keeps_constants r (by decide) (by decide) (by decide) const)
    (by omega)).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- An arbitrary disjoint raw source retains its bits after an encoded prefix. -/
theorem Output.source {s t : Bank w} {m mt : Memory w} {bs cs : List Bool}
    (effect : Output (.ofWords s m) bs (.ofWords t mt)) {addr : ℕ}
    (apart : CompactWrite.Disjoint addr cs.length (readings s 20) bs.length)
    (input : CompactWrite.Source m addr cs) : CompactWrite.Source mt addr cs := by
  intro i hi
  exact (effect.unchanged apart hi).trans (input i hi)

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNativeSpan.lean
section

/-! # The native reads and writes for one live sparse exterior interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- A list marker and canonical binary gap precede an arbitrary next output
field. The caller has both the real prefix execution and its bit image. -/
theorem prefix_then {next : Code} {suffix : List Bool} {f : ℕ} (s : Bank w) (m : Memory w)
    (v : Reg) (b : Bool) (a : ℕ) (const : Constants (readings s)) (distinct : v ≠ 20)
    (bit : readings s v=b.toNat) (count : readings s 16=a)
    (room : readings s 20+1+(codeWord a.bits).length<2^w)
    (more : ∀ t mt es, Runs pub mac (.seq (emit false v) gap) s m es t mt →
      Output (.ofWords s m) ([b]++codeWord a.bits) (.ofWords t mt) →
      BoundedRun pub mac next t mt f (Output (.ofWords t mt) suffix)) :
    BoundedRun pub mac (.seq (emit false v) (.seq gap next)) s m (4+(11*a.bits.length+3+f))
      (Output (.ofWords s m) (b::(codeWord a.bits++suffix))) := by
  obtain ⟨es,t,mt,r,hr,first⟩ := marker_run (pub:=pub) (mac:=mac) v b s m const distinct bit (by omega)
  have cursor : readings t 20=readings s 20+1 := first.cursor
  obtain ⟨fs,z,mz,g,hg,second⟩ := gap_run (pub:=pub) (mac:=mac) t mt a
    (keeps_constants r (by rfl) (by rfl) (by rfl) const)
    ((congrArg Fin.val (r.keepsReg (by rfl : (emit false v).keeps 16=true))).trans count) (by omega)
  obtain ⟨gs,u,mu,q,hq,third⟩ := more z mz _ (r.seq g) (first.append second)
  refine ⟨_,_,_,r.seq (g.seq q),?_,first.append (second.append third)⟩
  rw [show traceCost (es++(fs++gs))=traceCost es+traceCost (fs++gs) from VPVNP.RAMBuckets.cost_append ..,
    show traceCost (fs++gs)=traceCost fs+traceCost gs from VPVNP.RAMBuckets.cost_append ..]
  omega

/-- All three addresses and their values are the true physical descriptor. -/
structure Row {w : ℕ} (m : Memory w) (atWord : ℕ) (s : Span) : Prop where
  logical : readings m atWord=s.start
  physical : readings m (atWord+1)=s.source
  length : readings m (atWord+2)=s.bits.length

/-- Native execution for one complete span. The descriptor cursor advances
three words and the logical cursor advances directly to the end of the live
bits. The trace bound depends on the binary width of the gap. -/
theorem span_run (s : Bank w) (m : Memory w) (r : Span) (p pos : ℕ)
    (const : Constants (readings s)) (atRow : readings s 21=p) (logical : readings s 26=pos)
    (row : Row m p r) (ordered : pos ≤ r.start)
    (input : r.Reads m)
    (tableFit : p+3<2^w) (srcFit : r.source+r.bits.length<2^w) (logicalFit : r.stop<2^w)
    (apart : CompactWrite.Disjoint r.source r.bits.length (readings s 20)
      (1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length))
    (dstFit : readings s 20+1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length<2^w) :
    BoundedRun pub mac span s m (19+11*(r.start-pos).bits.length+7*r.bits.length) (fun z =>
      z.reg 21=p+3 ∧ z.reg 26=r.stop ∧
      Output (.ofWords s m) (true::(codeWord (r.start-pos).bits++codeWord r.bits)) z) := by
  have fit : loadSpan.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config:={decide:=true}) [loadSpan,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,
      addressOpFits,const.2.1,atRow,logical,row.logical,row.physical,Nat.add_assoc,row.length]
    change r.start+r.bits.length<2^w at logicalFit
    omega
  obtain ⟨es,t,q,hq,eq⟩ := loadSpan.runReadOnly pub mac m s fit
  have regs : readings t 14=r.source ∧ readings t 15=r.source+r.bits.length ∧
      readings t 16=r.start-pos ∧ readings t 21=p+3 ∧ readings t 26=r.stop := by
    simp (config:={decide:=true}) [eq,loadSpan,Code.block,Code.evalNat,addressOp,const.2.1,
      atRow,logical,row.logical,row.physical,Nat.add_assoc,row.length,Span.stop]
  obtain ⟨src,past,num,ptr,logical'⟩ := regs
  have constants := keeps_constants q (by decide) (by decide) (by decide) const
  have dst : readings t 20=readings s 20 := congrArg Fin.val (q.keepsReg (by decide))
  have pref := prefix_then (pub:=pub) (mac:=mac) (next:=value) (suffix:=codeWord r.bits)
    (f:=7*r.bits.length+3) t m 1 true (r.start-pos) constants (by decide) constants.2.1 num
    (by omega) (fun u mu fs qr eff => by
      have offset : readings u 20=readings t 20+(1+(codeWord (r.start-pos).bits).length) := by
        simpa [NatState.ofWords,Nat.add_comm 1] using eff.cursor
      have source : readings u 14=r.source := (congrArg Fin.val (qr.keepsReg (by decide))).trans src
      have last : readings u 15=r.source+r.bits.length := (congrArg Fin.val (qr.keepsReg (by decide))).trans past
      have disj := split_apart apart
      apply value_run u mu r.bits (keeps_constants qr (by decide) (by decide) (by decide) constants)
        (by omega)
      · rw [source]
        apply eff.source _ input
        simpa [dst,Nat.add_comm 1] using disj.1
      · simpa [source,offset,dst] using disj.2
      · omega)
  obtain ⟨fs,u,mu,g,hg,effect⟩ := pref
  refine ⟨_,u,mu,q.seq g,?_,(congrArg Fin.val (g.keepsReg (by decide))).trans ptr,
    (congrArg Fin.val (g.keepsReg (by decide))).trans logical',?_⟩
  · change traceCost es ≤ 9 at hq
    rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact ⟨effect.cursor.trans (congrArg (·+_) dst),effect.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

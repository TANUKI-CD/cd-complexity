-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.FragmentDirectoryReturn

-- OAI/Computability/BorderVNP/CubeRouteRawHistogram.lean
section

/-! # Every in-range raw candidate has a fitted weight accumulator before its capacity check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

/-- Summing over the real cell table counts each physical source delivery exactly once. -/
theorem PhysicalImage.sum_demands {l : Layout} {m : ℕ → ℕ} {n blocks b K h : ℕ}
    {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {A : Type*} [Fintype A] {recv : A → Fin l.cells} {size : A → ℕ} (im : PhysicalImage l m blocks b K h D label recv size) :
    ∑ c ∈ range l.cells, m (l.demands+c) = ∑ i, size i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [im.demands]
  rw [sum_comm]
  simp

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset Transmission Packing.Directory

variable {w : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- Reconstruct the entire incoming column and the decoded declaration directly from the slotted
geometry. This bound applies before any capacity guard or row checker runs, including at false
declarations whose values fit the header cap. -/
theorem SlottedWriter.raw_histogram_room (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ) (mac : TeamOpcode.Macros w 8)
    (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let frame := (pub 0).val
    let rows := D.directory pp lp
    let m := ISA.publish slotted frame base rows
    let raw := padded (spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs bitWidth w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs bitWidth off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let wl := weightLayout a frame index
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → 0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      ∀ {fs out selected}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m fs out selected →
        declarationInRange decl → ∑ s ∈ range a.header.d, wl.weight (powerHeaderImage a f.dst (readings selected)) s < 2^w := by
  intro frame rows m raw physical ext index wl boot shape low copied positive blocks stride arenaFit fit count
    processors block two room es out selected labelRun valid
  obtain ⟨tr,r,ms,first,_,_,_,decodedTest⟩ := labelBoot_pinned pub f a old fresh gates outputs bitWidth off ell
    mac reg m G claims pad decl boot shape low copied positive blocks stride arenaFit fit
  have memEq := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  obtain ⟨_,z,mz,_,_,decoded⟩ := decodedTest.complete valid
  let dir := LabelIndex.layout frame (readings m)
  let axis := Fin.ofNat (a.n+1) index
  have alphaFit : a.alphabet < 2^w := by
    have bound : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  have image := groupImage_pinned pub mac f a old fresh G.length gates outputs bitWidth off ell reg m boot
    labelRun fit arenaFit alphaFit count positive axis decl (.ofWords z mz) decoded
  obtain ⟨nrows,columns⟩ := P.guard_columns arenaFit
  let order := finCongr (show dir.deliveryCount=rows.length from nrows).symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have volume : (∑ i, size i) = (rows.map Row.width).sum := by
    rw [← order.sum_comp size]
    have col (i : Fin rows.length) : size (order i)=rows[i.val].width := congrArg Prod.snd (columns i)
    simp_rw [col]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  have source := D.populated_width pp lp processors P.fields block P.tailRoom
  have data : ∑ c ∈ range a.cells, readings mz (a.demands+c) ≤ 3*D.teams*(D.processors*D.literal) := by
    rw [show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1]
    have sumD : (∑ c ∈ range a.cells, powerHeaderImage a f.dst (readings selected) (a.demands+c))=∑ i, size i := image.sum_demands
    rw [sumD,volume]
    calc
      _ ≤ D.teams*((D.fields+1)*(D.processors*D.literal)) := source
      _ ≤ D.teams*(3*(D.processors*D.literal)) := by gcongr; omega
      _ = _ := by ring
  have rawCap := rawHistogram_le a (readings pub) f.dst frame index decl (readings selected) (.ofWords z mz) decoded
    valid valid.1 positive
  change (∑ s ∈ range a.header.d, wl.weight (readings mz) s) ≤ 1000000*(a.stop+∑ c ∈ range a.cells,
    readings mz (a.demands+c))+2*a.stop at rawCap
  rw [← (show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1)]
  exact rawCap.trans_lt ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left data _)) _).trans_lt room)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRoutePinnedSchedule.lean
section

/-! # Pinned execution and rejection of the eleven-stage public schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w R : ℕ}

/-- The exact success criterion, clock and written row inventory for the native schedule at one team. -/
def PublicSchedule (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (ticks : ℕ) (pass : Prop) : Prop :=
  (pass → ∃ es t mt, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
    ReturnedWriters ar D pp lp owner decl group pins H ∧ traceCost es ≤ ticks) ∧
  (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) reg m es t mt → pass ∧
    ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H)

/-- Charge of both real descriptor writers after the public cell and pair directories. -/
def writerTicks (dataCount groups : ℕ) : ℕ :=
  DataWriter.setup.slots+dataCount*(DataWriter.step.slots+1)+5+SharedRows.budget groups

variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- Execute the complete signed group schedule on the real raw directory publication.
The native decisions are precisely the decoded range, least coordinate and actual team capacities. -/
theorem SlottedWriter.pinned_schedule_with_sources (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        (declarationInRange rawDecl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
            (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
          PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit dirFit
    cellNum teams reserved budget million scaled control pointers rows
  obtain ⟨tr,mid,selected,run,cost,kept,test⟩ := beforeWriters_pinned pub f a old fresh gates outputs width off ell controls
    mac reg initialRAM G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum teams reserved budget
    million scaled control pointers
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input group owner pass mass
  let Q := fun z : NatState => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w
  have before : TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass Q := by
    by_cases good : declarationInRange rawDecl
    · have ix : axis.val = index := Nat.mod_eq_of_lt good.1
      exact (test mass).mono le_rfl Iff.rfl (fun z h => ⟨h.1,by simpa only [Q,decl,ix] using h.2⟩)
    · exact ⟨fun passed => (good passed.1).elim,fun path => (good ((test mass).sound path).1.1).elim⟩
  have axes : a.header.a = a.n+1 := by rw [shape]; rfl
  exact ⟨before,P.complete_schedule before (fun _ _ => rfl) low axes
    (fun passed p j => Nat.lt_succ_iff.mp (passed.1.2 p j)) rows fit⟩

/-- Execute the complete signed group schedule on the real raw directory publication.
The native decisions are precisely the decoded range, least coordinate and actual team capacities. -/
theorem SlottedWriter.pinned_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        (declarationInRange rawDecl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
          PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit dirFit
    cellNum teams reserved budget million scaled control pointers rows
  obtain ⟨tr,mid,selected,run,cost,kept,full⟩ := P.pinned_schedule_with_sources f old fresh gates outputs width off ell controls
    mac reg G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum teams reserved budget million
    scaled control pointers rows
  exact ⟨tr,mid,selected,run,cost,kept,fun mass => (full mass).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteAllDeclarations.lean
section

/-! # The real public schedule on every binary candidate declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w : ℕ}
variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- The native eleven-pass schedule succeeds exactly when the raw range, least coordinate and
physical load guards hold. All histogram words fit prior to the guards from the concrete geometry
and literal source room, including at incorrect row declarations. -/
theorem SlottedWriter.raw_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
          (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit
    dirFit cellNum teams reserved budget million scaled control pointers processors block fields rawRoom rows
  obtain ⟨tr,mid,selected,run,cost,keep,finish⟩ := P.pinned_schedule_with_sources f old fresh gates outputs
    width off ell controls mac reg G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum
    teams reserved budget million scaled control pointers rows
  have mass := P.raw_histogram_room f old fresh gates outputs width off ell mac reg G claims pad rawDecl boot shape
    low copied (by omega) blocks bank fit dirFit cellNum processors block fields rawRoom run
  exact ⟨tr,mid,selected,run,cost,keep,finish mass⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepRange.lean
section

/-! # Range, minimum and load guards forced by the actual signed public phase

Cut an arbitrary returning preparation at its physical geometry, directory
and group-schedule instructions. The genuine pinned prefix consumes no
private bits, so its returned registers and published directory are the ones
in this run. The eleven-stage schedule then excludes every malformed raw
declaration before routing or private cells can return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s reg : Bank w} {m input : Memory w}

/-- Cut the actual profile return at the end of the genuine pinned geometry
and private-directory publication, retaining every event of the group suffix. -/
theorem groups_after_pinned {n K h : ℕ} {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg input)
    (noBits : pre.flatMap TeamRAM.Event.choices=[]) (r : Returns (schedule n K h) pub mac s m) :
    ∃ suffix, Runs pub mac (scheduleGroups n (selectorWidth n K h)) reg input suffix r.val.2.1 r.val.2.2 ∧
      r.val.1=pre++suffix := by
  have cut : Runs pub mac (.seq (.seq epochPlacement Packing.Directory.ISA.program) (scheduleGroups n (selectorWidth n K h)))
      s m r.val.1 r.val.2.1 r.val.2.2 :=
    (Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program])
      (b := [scheduleGroups n (selectorWidth n K h)]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp r.property
  obtain ⟨t,mt,es,fs,trace,prior,post⟩ := Runs.seq_iff.mp cut
  let orig : Returns (.seq epochPlacement Packing.Directory.ISA.program) pub mac s m := ⟨(pre,reg,input),prefixRun⟩
  let observed : Returns (.seq epochPlacement Packing.Directory.ISA.program) pub mac s m := ⟨(es,t,mt),prior⟩
  have eqn := return_eq_of_empty pub mac (show (Code.seq epochPlacement Packing.Directory.ISA.program).nativeOnly=true by decide)
    orig observed noBits
  obtain ⟨rfl,rfl,rfl⟩ : pre=es ∧ reg=t ∧ input=mt :=
    ⟨congrArg (fun z => z.val.1) eqn,congrArg (fun z => z.val.2.1) eqn,congrArg (fun z => z.val.2.2) eqn⟩
  exact ⟨fs,post,trace⟩

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
variable (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
variable (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
variable (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
variable (R X : ℕ)

local notation3 "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 "raw" => padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
local notation3 "physical" => geometryInputs fresh G.length gates outputs width w ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
local notation3 "ext" => jointFields (ar.extension old) fresh G.length gates outputs width off ell ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s

/-- Physical input words and numeric room for the raw scheduler on the pinned
processor. All fields are prior to any range or minimum test of the declaration. -/
structure PinnedRawInput : Prop where
  boot : BootPins pub f ext raw published
  geometry : ar.header=physical
  frameSpace : (pub 0).val+112 ≤ ar.header.header
  copied : f.dst+(raw).length ≤ ar.header.header
  alphabet : 2 ≤ ar.header.d
  blocks : 0 < ar.header.blocks
  bank : 0 < bankWidth ar.n ar.b ar.h ar.K ar.s
  arena : ar.stop < 2^w
  labels : LabelPrefixFits (pub 0).val w (readings published)
  cells : readings published ((pub 0).val+11)=ar.cells
  teamCount : f.teams=R+1
  teamArena : ar.teams=R+1
  budget : (old 0).val=X
  million : 1000000 < 2^w
  scaled : 1000000*X*(R+1) < 2^w
  controlLow : controls+10 < ar.header.header
  pointers : readings published ((pub 0).val+92)=controls ∧ readings published (controls+9)=ar.cellBank ∧
    readings published (controls+10)=ar.cellStride
  processors : 0 < D.processors
  payload : 0 < D.block
  fields : D.fields ≤ 2
  rawSpace : 1000000*(ar.stop+3*D.teams*(D.processors*D.literal))+2*ar.stop < 2^w
  records : (D.directory pp lp).length+ar.header.d.choose 2 ≤ ar.maxRows

variable (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
  f old fresh gates outputs width off ell controls G claims pad rawDecl R X)

local notation3 "wl" => weightLayout ar (pub 0).val (readCode (ar.n+1) rawDecl.1)
local notation3 "tl" => teamLayout ar R

include P room in
/-- A complete signed profile return forces the declared coordinate and every
row word in range, the actual least coordinate, and all team and global load
guards on the genuine native chooser and interval image. -/
theorem raw_guards {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg published)
    (noBits : pre.flatMap TeamRAM.Event.choices=[]) (r : Returns (schedule ar.n ar.K ar.h) pub mac s m) :
    declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ ∃ tr mid selected,
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published tr mid selected ∧
      (∀ x < ar.publicBase, readings selected x=readings published x) ∧
      capacities wl tl X (powerHeaderImage ar f.dst (readings selected)) := by
  obtain ⟨es,actual,_⟩ := groups_after_pinned prefixRun noBits r
  obtain ⟨tr,mid,selected,chooser,_,low,_,test⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad rawDecl R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  obtain ⟨⟨range,least,cap⟩,_⟩ := test.2 actual
  exact ⟨range,least,tr,mid,selected,chooser,low,cap⟩

include P room in
/-- An out-of-range coordinate or row word, or a wrong least coordinate, has
an empty fiber of complete signed preparations at these original pinned inputs. -/
theorem visits_empty_of_bad_raw {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg published)
    (noBits : pre.flatMap TeamRAM.Event.choices=[])
    (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (bad : ¬(declarationInRange rawDecl ∧ declaredMinimum rawDecl)) :
    IsEmpty (Visits table pub mac s m) := by
  refine ⟨fun visit => bad ?_⟩
  obtain ⟨range,least,_⟩ := raw_guards P f old fresh gates outputs width off ell controls G claims pad rawDecl R X room
    prefixRun noBits visit.profile
  exact ⟨range,least⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedAdmittedWriters.lean
section

/-! # The complete native group writer for an admitted signed broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing TeamContraction CubeHeaderInstall VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LocalRow JointHeader

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {cell : I → Fin ar.cells}
  {id : I ↪ ℕ} {widths : I → ℕ} (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)

local notation3 (prettyPrint := false) "published" => Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "dec" => Prod.mk axis (fun p j => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "initial" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings published)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "owners" m => fun j : Fin ar.header.d => TeamNative.owner R ((wl).weight (initial m)) j.val

include P in
/-- A declaration passing the true label and histogram guards yields a physical
eleven-stage return with its writer receipts and measured charge. Its first
label memory is available for comparison across different exterior assignments. -/
theorem admitted_writers
    (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad word R X)
    (range : declarationInRange word) (minimum : declaredMinimum word)
    (admitted : ∀ {es z m}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg
      published es z m → capacities wl tl X (initial m)) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase, readings selected j=readings published j) ∧
      TestRun pub mac (.block (beforeWriters ar.n (selectorWidth ar.n ar.K ar.h))) reg published
        ticks (declarationInRange word ∧ declaredMinimum word ∧ capacities wl tl X (initial selected))
        (fun h => WriterSources ar (pub 0).val controls f.team R dec (owners selected) (readings pub)
          (initial selected) (readings published) h.mem w) ∧
      ∃ events endReg out, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published events endReg out,
        ReturnedWriters ar D pp lp (ar.receivingOwner (pub 0).val axis R (initial selected)) dec (owners selected)
          pins H ∧ traceCost events ≤ ticks+writerTicks (D.directory pp lp).length ar.header.d := by
  obtain ⟨es,z,selected,run,cost,low,source,forward⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  exact ⟨es,z,selected,run,cost,low,source,forward.1 ⟨range,minimum,admitted run⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCanonicalWriters.lean
section

/-! # Identifying native writer receipts across the physical teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical Transmission Packing.Directory

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout}
variable {pp lp pp' lp' : ℕ → ℕ × ℕ} {owner owner' : ℕ → Fin (R+1)}
variable {decl : LengthDeclaration a.n a.header.d} {group group' : Fin a.header.d → Fin (R+1)}
variable {pins : Pins.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
variable {H : WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) pub mac r m es t mt}

/-- Receipts use only the genuine compacted delivery rows, the physical cells and the
greedy symbol owners. They transport to a common representative across all teams. -/
theorem ReturnedWriters.congr_tables (src : ReturnedWriters a D pp lp owner decl group pins H)
    (directory : D.directory pp lp = D.directory pp' lp')
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (placement : BankPlacement D pp' lp' I cell id width) (bounds : D.DestinationBounds)
    (same : ∀ c < a.cells, owner c = owner' c) (symbols : group = group') :
    ReturnedWriters a D pp' lp' owner' decl group' pins H := by
  subst group'
  have demand := DemandInput.congr_owner a R (src.emission.demand.congr_directory directory) placement bounds same
  have size := congrArg List.length directory
  refine ⟨⟨demand,src.emission.pinLayout,?_,?_,?_⟩,src.low,?_⟩
  · simpa only [← size] using src.emission.sharedFields
  · simpa only [← size] using src.emission.sharedFit
  · simpa only [← size] using src.emission.symbols
  · simpa only [← size] using src.written

/-- Every admitted local public schedule has a concrete return, with its own native entry
memories, precise choice of receiving cells and chronological clock. -/
theorem PublicSchedule.joint_forward {Team : Type*} {pp lp : Team → ℕ → ℕ × ℕ}
    {owner : Team → ℕ → Fin (R+1)} {group : Team → Fin a.header.d → Fin (R+1)} {pins : Team → Pins.Layout}
    {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8} {reg : Team → Bank w} {mem : Team → Memory w}
    {ticks : Team → ℕ} {pass : Team → Prop}
    (schedule : ∀ u, PublicSchedule a D (pp u) (lp u) (owner u) decl (group u) (pins u) (pub u) (mac u)
      (reg u) (mem u) (ticks u) (pass u)) (allowed : ∀ u, pass u) :
    ∃ (log : Team → List (TeamRAM.Event w)) (regs : Team → Bank w) (final : Team → Memory w),
      ∃ H : ∀ u, WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) (pub u) (mac u) (reg u) (mem u) (log u) (regs u) (final u),
      ∀ u, ReturnedWriters a D (pp u) (lp u) (owner u) decl (group u) (pins u) (H u) ∧ traceCost (log u) ≤ ticks u := by
  choose logs regs final histories result using fun u => (schedule u).1 (allowed u)
  exact ⟨logs,regs,final,histories,result⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedCommonPlacement.lean
section

/-! # A common signed source directory on physically different pinned memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Packing Packing.Directory TeamContraction VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Tally LocalRow JointHeader

variable {w : ℕ} {ar : CubeArena.Layout} {D : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- The native input on this particular pinned memory can use the common
representative's placement table. Equality of the actual destination keys
suffices even if unused physical cells of the two tables differ. -/
noncomputable def SlottedWriter.commonPlacement (writer : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (ref : BankPlacement D pp' lp' I cell id width) (same : ∀ k,writer.placement.key k=ref.key k) :
    SlottedWriter ar D pp' lp' pins pub slotted base cell id width where
  pinFrame := writer.pinFrame
  pointers := writer.pointers
  rawStart := writer.rawStart
  rawEnd := by
    rw [←writer.placement.directory_eq ref same writer.destinations]
    exact writer.rawEnd
  teams := writer.teams
  fields := writer.fields
  tailRoom := writer.tailRoom
  active := writer.active
  processors := writer.processors
  literal := writer.literal
  tapeRoom := writer.tapeRoom
  substituteRoom := writer.substituteRoom
  placement := ref
  destinations := writer.destinations
  slabs := writer.slabs

variable {f : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs widthBits off ell controls : ℕ}
    {G : List Bool} {claims : List (List Bool)} {pad : ℕ} {word : Broadcast ar.n ar.header.d ar.header.cap}
    {R X : ℕ}

/-- The raw scheduler guard reads the identical seven-word demand list after
renumbering unused placement addresses. Its reached memory is unchanged. -/
theorem SignedPrep.PinnedRawInput.commonPlacement
    (cert : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs widthBits off ell controls G claims pad word R X)
    (same : D.directory pp lp=D.directory pp' lp') :
    SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp') (lp:=lp') (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs widthBits off ell controls G claims pad word R X := by
  obtain ⟨boot,geometry,frame,copied,alphabet,blocks,bank,arena,labels,cells,teams,count,budget,
    million,scaled,low,pointers,processors,payload,fields,space,records⟩ := cert
  rw [same] at boot labels cells pointers records
  exact ⟨boot,geometry,frame,copied,alphabet,blocks,bank,arena,labels,cells,teams,count,budget,
    million,scaled,low,pointers,processors,payload,fields,space,records⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCanonicalSchedule.lean
section

/-! # The actual schedule return on the canonical declaration of a packet assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission
open private canonicalRead from OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

private theorem actualMinimum {n d blocks b h K s cap : ℕ} (sel : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d cap) (size : cap = declarationCap n d blocks b h s)
    (spells : (size ▸ raw) = broadcast b s sel) : declarationInRange raw ∧ declaredMinimum raw := by
  subst cap
  change raw = broadcast b s sel at spells
  subst raw
  exact broadcast_passes_minimum b s sel

/-- For the true packet declaration the reached histogram passes every capacity guard.
The returned prefix records both physical directory images, and the full eleven native passes
yield the two writer receipts and their exact clock. -/
theorem SlottedWriter.canonical_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (select : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) (rawDecl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let i := chosen a.b a.s select
    let decl : LengthDeclaration a.n a.header.d := (i,subtotals itemRow (crossCount a.b a.s select) i)
    let wl := weightLayout a frame i.val
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    CanonicalInput pub mac f a ext raw R X i.val reg initialRAM → ∀ shape : a.header = physical,
      (show a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [shape]; rfl) ▸ rawDecl = broadcast a.b a.s select →
      frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header → 2 ≤ a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → f.teams=R+1 → a.teams=R+1 → (old 0).val=X →
      1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride → num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame i R input
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks True
          (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) True := by
  intro frame raw physical ext i decl wl tl labelTicks ticks canonical shape spells low copied two blocks bank fit teams reserved
    budget million scaled control pointers rows
  have size : a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s := by rw [shape]; rfl
  obtain ⟨ix,vals⟩ := canonicalRead select rawDecl size spells
  have actual := actualMinimum select rawDecl size spells
  obtain ⟨tr,mid,selected,run,cost,kept,full⟩ := P.pinned_schedule_with_sources f old fresh gates outputs width off ell controls
    mac reg G claims pad rawDecl R X canonical.boot shape low copied two blocks bank fit canonical.fit canonical.cells
    teams reserved budget million scaled control pointers rows
  have eqFin : Fin.ofNat (a.n+1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  change readCode (a.n+1) rawDecl.1 = i.val at ix
  simp only [ix,eqFin,vals] at full
  have valid := canonical.guard run
  obtain ⟨before,complete⟩ := full (fun _ => valid.1)
  have admitted := And.intro actual.1 (And.intro actual.2 valid.2)
  refine ⟨tr,mid,selected,run,cost,kept,before.mono le_rfl ⟨fun _ => trivial,fun _ => admitted⟩ (fun _ h => h),
    fun _ => complete.1 admitted,?_⟩
  intro es t mt ret
  exact ⟨trivial,(complete.2 ret).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedScheduledBudget.lean
section

/-! # The native team budget on the scheduled RAM of a returned signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM
open private canonicalRead from OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)

include P room in
set_option maxHeartbeats 1200000 in
/-- The actual returning writer has passed the native group checks. They
control every realization of its exact greedy assignment on the same
returned label/interval output, including the one stored by NativeEntry. -/
theorem WriterHistory.pinned_budget_on_return {reg doneReg : Bank w} {es : List (TeamRAM.Event w)} {doneMem : Memory w}
    (W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published es doneReg doneMem)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg published)
    (select : Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h)
    (spells : (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
      rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s select) :
    let decl := Scatter.Assignment.Routed.trueDeclaration ar.b ar.s select
    let tl := teamLayout ar R
    let prof := powerHeaderImage ar f.dst (readings z.val.2.2)
    ∀ scheduled : ℕ → ℕ, GroupWeights.ScheduleResult (weightLayout ar (pub 0).val decl.1.val) tl prof scheduled →
      (TeamBudget.Layout.mk (R+1) X tl.totals).Passes scheduled := by
  intro decl tl prof scheduled elected
  obtain ⟨tr,mid,selected,chooser,_,_,_,test⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad raw R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  obtain ⟨⟨_,_,cap⟩,_⟩ := test.2 W.runs
  obtain rfl : selected=z.val.2.2 := (chooser.unique_of_deterministic (by decide) z.property).2.2
  have shape : ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s := by rw [room.geometry]; rfl
  have axis : decl.1.val=readCode (ar.n+1) raw.1 := (canonicalRead select raw shape spells).1.symm
  apply (elected.passes_iff X).mpr
  rw [axis]
  exact cap

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointProfileRouteClock.lean
section

/-! # Joint profile publication and four-pass transmission on the same native execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator Transmission
open PackedHistoryCircuit Packing BorderVNP.Cube BorderVNP.Cube.Physical LocalRow
open private groups_deterministic from OAI.Computability.BorderVNP.FragmentDirectoryInputArena

/-- The actual boot, substituted pin, reconstructed geometry, demand publication and
group schedule lead directly into the real send/receive passes. The startup and the
sparse-literal scan are charged once even though their code occurs in the profile
reader and the route estimate uses the same allowances. -/
theorem profile_route_visit_charge {w k : ℕ} (f : BroadcastFrame) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {initial : Memory w} {es z saved}
    (boot : Runs pub mac JointHeader.bootHeader bank initial es z saved) (stable : f.Stable (readings z))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (geometry count teams sites : ℕ) (ar : CubeArena.Layout) (dir : Directory.Layout)
    {R : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} (layout : Pins.Layout) (scheduled : ℕ) {pass : Prop}
    (paid : traceCost (profile b).val.1 ≤ jointBudget count w+f.readTicks+2+
      (pinSetup.slots+17*(f.processors*f.literal)+1)+geometry)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac
      (profile b).val.2.1 (profile b).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks dir.entries teams sites)
    (clocked : PublicSchedule ar dir pp lp owner decl group layout pub mac directory.val.2.1 directory.val.2.2 scheduled pass)
    (before : Returns (beforeRoute epochPlacement (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))) pub mac
      (pins b).val.2.1 (pins b).val.2.2)
    (routed : Returns route pub mac before.val.2.1 before.val.2.2)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (ordered : l.Ordered) (rows : l.RowsFit w row)
    (frame : (pub 0).val=l.frame) (loaded : l.frameFields (readings before.val.2.2))
    (original : l.recordsMatch row (readings before.val.2.2)) (atFrame : f.At (readings pub) (readings before.val.2.2))
    (fit : f.Fits w (pub 0).val) (size : f.teams=l.teams)
    (capacity : ∀ u v, f.header+Routing.legLoad al.teamCount (l.widthMatrix row) u v+
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : ∀ mt : Memory w, l.Image row (readings before.val.2.2) (readings mt) → RouteRanges l pub mt) :
    ∃ mt : Memory w, l.Image row (readings before.val.2.2) (readings mt) ∧
      traceCost es+2+traceCost (pins b).val.1+traceCost before.val.1+traceCost routed.val.1 ≤
        coreTicks count f l row (tableRange l mt) (directoryFrame pub mt 0) +
          (geometry+ScheduleClock.beforeDirectory teams sites dir.entries+scheduled) := by
  let upperFront := traceCost es+2+traceCost (pins b).val.1+traceCost before.val.1
  let groupTicks := geometry+ScheduleClock.beforeDirectory teams sites dir.entries+scheduled
  obtain ⟨actual,groupRun,_,cost⟩ := beforeRoute_after_profile f boot stable positive pins streams profile guesses b
    ar.n (Tally.selectorWidth ar.n ar.K ar.h) before
  obtain ⟨esame,bsame,msame⟩ := actual.property.unique_of_deterministic (by decide) directory.property
  have identical : actual = directory := Subtype.ext (Prod.ext esame (Prod.ext bsame msame))
  subst actual
  obtain ⟨_,_,_,actualSchedule,_,groupCost⟩ := clocked.1 (clocked.2 groupRun.property).1
  have groupBound : traceCost groupRun.val.1 ≤ scheduled := by
    rw [(groupRun.property.unique_of_deterministic (groups_deterministic ..) actualSchedule.runs).1]
    exact groupCost
  have scanBound : traceCost directory.val.1 ≤ ScheduleClock.beforeDirectory teams sites dir.entries := by
    simpa only [deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using scan
  change upperFront = _ at cost
  have prior : upperFront ≤ (jointBudget count w+f.readTicks+2)+(pinSetup.slots+17*(f.processors*f.literal)+1)+groupTicks := by
    dsimp only [groupTicks]
    omega
  obtain ⟨mt,image,physical⟩ := coreTicks_covers_profile_route l row pub mac before.val.2.1 before.val.2.2
    al ordered rows frame loaded original f atFrame fit size capacity ranges count upperFront groupTicks prior
  exact ⟨mt,image,physical routed⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedPublicationReturn.lean
section

/-! # The geometry and directory prefix tested by signed declaration guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit Packing CellMacro.Generator BorderVNP.Cube JointHeader
open private before_iff from OAI.Computability.BorderVNP.PackedSparseArgumentControls

variable {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub mac bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)

include boot stable positive pinChoices readChoices in
/-- Publish the authenticated geometry at the actual start of a recorded
preparation. The resulting prefix has empty choice stream, even if the
unchecked declaration or later report will be rejected. -/
theorem pinnedPublicationRun {dim bits : ℕ} (v : Fin k → Bool)
    (p : Returns (beforeRoute epochPlacement (scheduleGroups dim bits)) pub mac (pins v).val.2.1 (pins v).val.2.2)
    {publication : List (TeamRAM.Event w)} {dest : Bank w} {memory : Memory w}
    (publish : Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 publication dest memory) :
    ∃ es, Runs pub mac (.seq epochPlacement Directory.ISA.program)
      (pins v).val.2.1 (pins v).val.2.2 es dest memory ∧ es.flatMap TeamRAM.Event.choices=[] := by
  obtain ⟨z,m,gs,_,_,geometry,_⟩ := Runs.seq_iff.mp ((before_iff dim bits).mp p.property)
  obtain ⟨state,none,_⟩ := profile_at_pin_return f boot stable positive pins pinChoices profile readChoices v
    ⟨(gs,z,m),geometry⟩
  obtain ⟨z',m',es,ds,eq,slot,directory⟩ := Runs.seq_iff.mp publish
  change (profile v).val.2 = (z,m) at state
  rw [state] at slot
  refine ⟨(gs++es)++ds,(geometry.seq slot).seq directory,?_⟩
  have silent : publication.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr (fun a ha => (publish.unsigned_events (by decide) a ha).1)
  simpa only [eq, List.flatMap_append, none, List.nil_append] using silent

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExteriorParsedPrefixes.lean
section

/-! # Parsing physical exterior and substituted-index fields before the private validation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "X" => {ext : Exterior R r link → Bool // PositiveExterior G args live w ext}
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (S : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (S x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- Actual per-team native preparations at one specified substituted raw
word. The prepared local pins are numbered in the physically booted width. -/
abbrev pinnedPreps (id : TableEntry axes box lanes selectors symbols → ℕ) (x : X) (i : Fin d → Bool) :=
  (u : Fin (R+1)) → SignedPreps id (S x u).pub (S x u).routines gen n (S x u).bank (S x u).memory (S x u).pins
    ((Equiv.arrowCongr (finCongr (pinWidth x u).symm) (Equiv.refl Bool)) ((G.jointGuess ib hb sb).symm i u))

/-- Recover one substituted raw word and one full parsed public header from every
joint pre-call history. Its other external bits and every native preparation are retained. -/
noncomputable def parsedPrefixEquiv :
    ((x : X) × ((u : Fin (R+1)) → (S x u).Prefix id)) ≃
      Σ i : Fin d → Bool, Σ p : Fields, Σ ext : HeaderExterior L p.bits,
        pinnedPreps G args live S ib hb sb pinWidth id ((headers).symm ⟨p,ext⟩) i := by
  let E := headers
  let split (i : Fin d → Bool) :=
    (Equiv.sigmaCongrLeft' (β:=fun x : X => pinnedPreps G args live S ib hb sb pinWidth id x i) E).trans
      (Equiv.sigmaAssoc fun p ext => pinnedPreps G args live S ib hb sb pinWidth id (E.symm ⟨p,ext⟩) i)
  let sectionMap (x : X) := G.jointPrefixes ib hb sb fun u digits =>
    SignedPreps id (S x u).pub (S x u).routines gen n (S x u).bank (S x u).memory (S x u).pins
      ((Equiv.arrowCongr (finCongr (pinWidth x u).symm) (Equiv.refl Bool)) digits)
  let retitle (x : X) := Equiv.piCongrRight fun u => (Equiv.sigmaCongrLeft
    (β:=SignedPreps id (S x u).pub (S x u).routines gen n (S x u).bank (S x u).memory (S x u).pins)
    (Equiv.arrowCongr (finCongr (pinWidth x u).symm) (Equiv.refl Bool))).symm
  let swap : (Σ x : X, Σ i : Fin d → Bool, pinnedPreps G args live S ib hb sb pinWidth id x i) ≃
      (Σ i : Fin d → Bool, Σ x : X, pinnedPreps G args live S ib hb sb pinWidth id x i) :=
    ⟨fun a => ⟨a.2.1,a.1,a.2.2⟩,fun a => ⟨a.2.1,a.1,a.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact ((Equiv.sigmaCongrRight fun x => (retitle x).trans (sectionMap x)).trans swap).trans (Equiv.sigmaCongrRight split)

end TeamContraction

namespace TeamContraction.JointHeader.PositiveFields

open Cube.Physical
variable {reserve axes groups cap teams dim tally : ℕ} {Hist : Type}
    (code : Hist ↪ (Fin reserve → Bool))
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally
local notation "Cube" => Broadcast axes groups cap
local notation "Claim" => (Fin (teams*dim*tally) → Bool)

/-- A successful physical preparation fixes its genuine geometry history;
the cube declaration and subtotal digits are retained verbatim. -/
noncomputable def historyFieldsEquiv (F : Fields → Type) (recognized : ∀ p, F p → ∃ q, code q=p.profile) :
    (Σ p : Fields, F p) ≃ (Σ q : Hist, Σ cube : Cube, Σ claim : Claim, F ⟨code q,cube,claim⟩) := by
  let source := Σ q : Hist, Σ cube : Cube, Σ claim : Claim, F ⟨code q,cube,claim⟩
  let restore (a : source) : Σ p : Fields, F p := ⟨⟨code a.1,a.2.1,a.2.2.1⟩,a.2.2.2⟩
  refine (Equiv.ofBijective restore ⟨?_,?_⟩).symm
  · rintro ⟨q,c,d,x⟩ ⟨q',c',d',y⟩ same
    obtain ⟨fields,vals⟩ := Sigma.mk.inj same
    obtain rfl : q=q' := code.injective (congrArg PositiveFields.profile fields)
    obtain rfl : c=c' := congrArg PositiveFields.cube fields
    obtain rfl : d=d' := congrArg PositiveFields.subtotals fields
    obtain rfl := eq_of_heq vals
    rfl
  · rintro ⟨⟨p,c,d⟩,x⟩
    obtain ⟨q,eq⟩ := recognized ⟨p,c,d⟩ x
    change code q=p at eq
    subst p
    exact ⟨⟨q,c,d,x⟩,rfl⟩

end TeamContraction.JointHeader.PositiveFields

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "Cube" => Physical.Broadcast axes groups cap
local notation "Claim" => (Fin ((R+1)*dim*tally) → Bool)
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (S : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (S x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

local notation3 (prettyPrint := false) "runs(" i "," p ")" => ((ext : HeaderExterior L (PositiveFields.bits p)) ×
  pinnedPreps G args live S ib hb sb pinWidth id ((headers).symm ⟨p,ext⟩) i)

private def swapFields {A B : Type} (F : A → B → Type) :
    (Σ a : A, Σ b : B,F a b) ≃ (Σ b : B, Σ a : A,F a b) :=
  ⟨fun x => ⟨x.2.1,x.1,x.2.2⟩,fun x => ⟨x.2.1,x.1,x.2.2⟩,fun _ => rfl,fun _ => rfl⟩

/-- Compose the actual substituted pin and parsed exterior with the genuine
profile checker and the pre-call route/report reconstruction at each fixed
profile and subtotal bank. All candidate subtotal words remain in this
unfiltered prefix domain. -/
noncomputable def jointPreparedFields {Hist : Type} {Route : Hist → Type}
    {Report : (i : Fin d → Bool) → (q : Hist) → Route q → Type}
    (code : Hist ↪ (Fin reserve → Bool))
    (valid : ∀ i (p : Fields), runs(i,p) → ∃ q, code q=p.profile)
    (routed : ∀ i q (claim : Claim), (Σ c : Cube,runs(i,(⟨code q,c,claim⟩ : Fields))) ≃
      Σ v : Route q,Report i q v) :
    ((x : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext}) × ((u : Fin (R+1)) → (S x u).Prefix id)) ≃ PreparedFields (Fin d → Bool) Hist Claim Route Report := by
  let parse := parsedPrefixEquiv (id:=id) G args live L fixed hw size base fit width S ib hb sb pinWidth
  refine parse.trans (Equiv.sigmaCongrRight fun i => ?_)
  let profile := PositiveFields.historyFieldsEquiv code (fun p : Fields => runs(i,p)) (valid i)
  refine profile.trans (Equiv.sigmaCongrRight fun q => ?_)
  let swap := swapFields (fun (c : Cube) (claim : Claim) => runs(i,(⟨code q,c,claim⟩ : Fields)))
  exact ((swap.trans (Equiv.sigmaCongrRight (routed i q))).trans (swapFields (fun (_ : Claim) v => Report i q v))).trans
    (Equiv.sigmaCongrRight fun v => Equiv.sigmaEquivProd Claim (Report i q v))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedParsedFields.lean
section

/-! # Recovering the actual header and pin on joint pre-call support -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube

variable {X : Type} {R n w axes box lanes selectors symbols : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {positive support : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)
    (prepared : ∀ x : {x // positive x}, support x.val ↔ jointSupport id (U x))
    (T : {x // positive x ∧ support x} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)

/-- The pre-call domain used by the signed contraction is restricted to
shared wires at which every team can return. Removing that restriction after
choosing the whole tuple of returns preserves the wires and every return. -/
noncomputable def positivePrefixes :
    JointBeforeCells T ≃ ((x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id)) := by
  let e : {x // positive x ∧ support x} ≃ {x : {x // positive x} // jointSupport id (U x)} :=
    ⟨fun x => ⟨⟨x.val,x.property.1⟩,(prepared _).1 x.property.2⟩,
     fun x => ⟨x.val.val,x.val.property,(prepared x.val).2 x.property⟩,fun _ => rfl,fun _ => rfl⟩
  let retitle := Equiv.sigmaCongrLeft' (β:=fun x => (u : Fin (R+1)) → (T x u).Prefix) e
  exact retitle.trans (supportedPrefixes U (fun x => T (e.symm x)) fun x u => same (e.symm x) u)

/-- Every physical exterior bit survives the inverse reindexing. -/
theorem positivePrefixes_symm_wire (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id)) :
    ((positivePrefixes U prepared T same).symm a).1.val = a.1.val := rfl

private theorem castPrefixReturn {A B : PinStart gen n w} (eqn : A=B) (v : A.Prefix id) :
    ((Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) eqn) v).2.val) = v.2.val := by
  subst B
  rfl

private theorem castPrefixDigits {A B : PinStart gen n w} (eqn : A=B) (v : A.Prefix id) :
    List.ofFn ((Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) eqn) v).1) = List.ofFn v.1 := by
  subst B
  rfl

/-- Support proofs leave the actual returned chronological trace and memory intact. -/
theorem positivePrefixes_symm_return (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id))
    (u : Fin (R+1)) : (((positivePrefixes U prepared T same).symm a).2 u).2.val = (a.2 u).2.val := by
  let x : {x // positive x ∧ support x} := ⟨a.1.val,a.1.property,(prepared a.1).2 (fun v => ⟨a.2 v⟩)⟩
  exact castPrefixReturn (same x u).symm (a.2 u)

/-- Every actual pin guess retains its original physical digit order. -/
theorem positivePrefixes_symm_digits (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id))
    (u : Fin (R+1)) : List.ofFn (((positivePrefixes U prepared T same).symm a).2 u).1 = List.ofFn (a.2 u).1 := by
  let x : {x // positive x ∧ support x} := ⟨a.1.val,a.1.property,(prepared a.1).2 (fun v => ⟨a.2 v⟩)⟩
  exact castPrefixDigits (same x u).symm (a.2 u)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "Cube" => Physical.Broadcast axes groups cap
local notation "Claim" => (Fin ((R+1)*dim*tally) → Bool)
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- The entire remaining physical exterior and its actual returning
preparations at a specified raw pin and parsed positive header. -/
abbrev ParsedPreCall (id : TableEntry axes box lanes selectors symbols → ℕ)
    (i : Fin d → Bool) (p : PositiveFields reserve axes groups cap (R+1) dim tally) :=
  (ext : HeaderExterior L p.bits) × pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p,ext⟩) i

variable {Hist : Type} {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (code : Hist ↪ (Fin reserve → Bool))
    (valid : ∀ (i : Fin d → Bool) (p : PositiveFields reserve axes groups cap (R+1) dim tally),
      ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i p → ∃ q, code q=p.profile)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i ⟨code q,c,claim⟩) ≃
      Σ v : Route q,Report i q v)

local notation3 (prettyPrint := false) "prep" => jointPreparedFields (id := id) (gen := gen) G args live L fixed hw size base fit width U ib hb sb
  pinWidth code valid routed

/-- Inverse decoding restores the entire physical exterior supplied by the
routing inverse, including every relay bit and every unused packet position. -/
theorem jointPreparedFields_symm_wire (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) :
    ((prep).symm ⟨i,q,v,c,a⟩).1.val = ((routed i q c).symm ⟨v,a⟩).2.1.val := rfl

/-- The receiver sees this same published profile, cube declaration and
subtotal bank on each participating link of a restored shared history. -/
theorem jointPreparedFields_symm_header (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (block : Block (R+1)) :
    observed L ((prep).symm ⟨i,q,v,c,a⟩).1.val block =
      ((⟨code q,((routed i q c).symm ⟨v,a⟩).1,c⟩ : Fields)).bits := by
  rw [jointPreparedFields_symm_wire]
  exact ((routed i q c).symm ⟨v,a⟩).2.1.property block

/-- The restored preparation uses precisely this raw substituted index at
the lead team; all other teams use the unique empty guess. -/
theorem jointPreparedFields_symm_pin (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (prep).symm ⟨i,q,v,c,a⟩
    (z.2 u).1 = (Equiv.arrowCongr (finCongr (pinWidth z.1 u).symm) (Equiv.refl Bool))
      ((G.jointGuess ib hb sb).symm i u) := rfl

/-- The returned trace, registers and RAM are those reconstructed by the
routing inverse. In particular this reindexing adds no private decisions. -/
theorem jointPreparedFields_symm_return (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (prep).symm ⟨i,q,v,c,a⟩
    (z.2 u).2.val = (((routed i q c).symm ⟨v,a⟩).2.2 u).val := rfl

variable {support : (Exterior R r link → Bool) → Prop}
    (prepared : ∀ x : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext},
      support x.val ↔ PinStart.jointSupport id (U x))
    (T : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext ∧ support ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)

/-- The joint pre-call histories used by the actual clocked bodies, including
the physical-support restriction in the positive sum. The inverse supplies a
genuine reaching preparation for each team at its actual substituted pin. -/
noncomputable def supportedPreparedFields :
    JointBeforeCells T ≃ PreparedFields (Fin d → Bool) Hist Claim Route Report :=
  (PinStart.positivePrefixes U prepared T same).trans prep

local notation3 (prettyPrint := false) "decoded" => supportedPreparedFields G args live L fixed hw size base fit width
  U ib hb sb pinWidth code valid routed prepared T same

/-- On supported physical teams, inverse decoding gives the exact original
complete exterior, including all the unobserved routing and padding positions. -/
theorem supportedPreparedFields_symm_wire (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) :
    ((decoded).symm ⟨i,q,v,c,a⟩).1.val = ((routed i q c).symm ⟨v,a⟩).2.1.val := rfl

/-- The real supported team path has the very trace, register file and memory
reconstructed by the routed return for this pin, history and proposed subtotal. -/
theorem supportedPreparedFields_symm_return (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    (z.2 u).2.val = (((routed i q c).symm ⟨v,a⟩).2.2 u).val :=
  PinStart.positivePrefixes_symm_return U prepared T same ((prep).symm ⟨i,q,v,c,a⟩) u

private theorem ofFn_digits_cast {d e : ℕ} (h : d=e) (f : Fin d → Bool) :
    List.ofFn ((Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) f) = List.ofFn f := by
  subst e
  rfl

/-- The exact pin guessed on the supported team in the inverse image of a
substituted row, with the authentic empty pin stream away from team zero. -/
theorem supportedPreparedFields_symm_digits (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    List.ofFn (z.2 u).1 = List.ofFn ((G.jointGuess ib hb sb).symm i u) := by
  exact (PinStart.positivePrefixes_symm_digits U prepared T same ((prep).symm ⟨i,q,v,c,a⟩) u).trans
    (ofFn_digits_cast (pinWidth _ u).symm _)

/-- Reading the decoder in the forward direction identifies all physical
exterior bits and the exact original preparation on every supported team,
including histories whose later contraction weight vanishes. -/
theorem supportedPreparedFields_read (z : JointBeforeCells T) :
    let out := decoded z
    let seen := (routed out.1 out.2.1 out.2.2.2.1).symm ⟨out.2.2.1,out.2.2.2.2⟩
    z.1.val=seen.2.1.val ∧ ∀ u : Fin (R+1),
      (z.2 u).2.val=(seen.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm out.1 u) := by
  obtain ⟨⟨i,q,v,c,a⟩,rfl⟩ := (decoded).symm.surjective z
  dsimp only
  rw [(decoded).apply_symm_apply ⟨i,q,v,c,a⟩]
  exact ⟨supportedPreparedFields_symm_wire G args live L fixed hw size base fit width U ib hb sb pinWidth code
    valid routed prepared T same i q v c a,fun u => ⟨supportedPreparedFields_symm_return G args live L fixed hw size
    base fit width U ib hb sb pinWidth code valid routed prepared T same i q v c a u,
    supportedPreparedFields_symm_digits G args live L fixed hw size base fit width U ib hb sb pinWidth code
      valid routed prepared T same i q v c a u⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedRouteDecoding.lean
section

/-! # The pre-call decoder on the physical signed bodies of all supported teams -/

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

/-- The pre-call decoder fixes the entire joint native start before the
post-call clocks, generated cells and paid reader have been chosen. -/
structure PreparedHistoryDecoder where
  /-- Decode and restore the physical exterior and each bare prefix. -/
  bare :
    ∀ (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v),
    {decode : ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id)) ≃
      PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report //
      ∀ i q v claim report,
        let z := decode.symm ⟨i,q,v,claim,report⟩
        let recovered := (routed i q claim).symm ⟨v,report⟩
        z.1.val=recovered.2.1.val ∧ ∀ u : Fin (R+1),
          (z.2 u).2.val=(recovered.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm i u)}

section Support

variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

/-- Retain precisely the same joint decoder when the returning teams have
been certified. Its physical-support reindexing only forgets the now witnessed
fact that each team can return. -/
noncomputable def PreparedHistoryDecoder.supported
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B) :
  ∀ (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v),
    {decode : JointBeforeCells (supportedTeam id B limit burst room next) ≃
      PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report //
      ∀ i q v claim report,
        let z := decode.symm ⟨i,q,v,claim,report⟩
        let recovered := (routed i q claim).symm ⟨v,report⟩
        z.1.val=recovered.2.1.val ∧ ∀ u : Fin (R+1),
          (z.2 u).2.val=(recovered.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm i u)}

 := by
  intro limit burst room next Route Report routed
  let team := supportedTeam id B limit burst room next
  have membership (y : {ext // PositiveExterior G args pin w ext}) :=
    PinStart.preCallSupport_iff (id := id) U y.val y.property
  let start := supportedTeam_start id B limit burst room next
  let before := PinStart.positivePrefixes U membership team start
  let bare := decoder.bare Route Report routed
  refine ⟨before.trans bare.val,?_⟩
  intro i q v claim r
  let issued := bare.val.symm ⟨i,q,v,claim,r⟩
  have fields := bare.property i q v claim r
  exact ⟨(PinStart.positivePrefixes_symm_wire U membership team start issued).trans fields.1,
    fun u => ⟨(PinStart.positivePrefixes_symm_return U membership team start issued u).trans ((fields.2 u).1),
      (PinStart.positivePrefixes_symm_digits U membership team start issued u).trans ((fields.2 u).2)⟩⟩

/-- Reading a supported tuple first forgets the certificate that all teams
can return, then invokes the original pre-call decoder. -/
theorem PreparedHistoryDecoder.supported_apply
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    (decoder.supported limit burst room next Route Report routed).val z =
      (decoder.bare Route Report routed).val
        (PinStart.positivePrefixes U (fun y => PinStart.preCallSupport_iff (id := id) U y.val y.property)
          (supportedTeam id B limit burst room next) (supportedTeam_start id B limit burst room next) z) := rfl

end Support

/-- Recognition on one actual booted team's native preparation decides the
whole published history. The remaining routing inversion works independently
at every valid decoded history, raw pin and proposed subtotal. -/
noncomputable def decodePreparedHistory
    (recognize : ∀ (p : Fields) (z : HeaderExterior L p.bits) (u : Fin (R+1))
      (node : BootedPinStart gen G pub reg args pin z.val u), node.start.Prefix id → ∃ q, code q=p.profile) :
    PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B := by
  constructor
  intro Route Report routed
  have accepted (raw : Fin d → Bool) (p : Fields) (run : ParsedPreCall G args pin L fixed hw size base fit
      headerWidth U ib hb sb guess id raw p) : ∃ q, code q=p.profile := by
    let headers := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let y := headers.symm ⟨p,run.1⟩
    let node := B y 0
    exact recognize p run.1 0 node ⟨(G.jointGuess ib hb sb).symm raw 0,run.2 0⟩
  refine ⟨jointPreparedFields G args pin L fixed hw size base fit headerWidth U ib hb sb guess code accepted routed,?_⟩
  intro i q v claim report
  let prep := jointPreparedFields G args pin L fixed hw size base fit headerWidth U ib hb sb guess code accepted routed
  let z := prep.symm ⟨i,q,v,claim,report⟩
  have row := jointPreparedFields_symm_wire G args pin L fixed hw size base fit headerWidth U ib hb sb guess
    code accepted routed i q v claim report
  refine ⟨row,fun u => ⟨jointPreparedFields_symm_return G args pin L fixed hw size base fit headerWidth U ib hb sb
    guess code accepted routed i q v claim report u,?_⟩⟩
  have digits := jointPreparedFields_symm_pin G args pin L fixed hw size base fit headerWidth U ib hb sb guess
    code accepted routed i q v claim report u
  exact congrArg List.ofFn digits

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCalibratedTable.lean
section

/-! # Physical table widths and link capacity from the native group-prefix return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig : ℕ → ℕ}
variable {a blocks b K h w : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
variable {m mt : Memory w} {events : List (TeamRAM.Event w)}

/-- The actual group guard in the native prefix bounds the total width of the physical records
and both directions of every routed link. No second execution of the guard is required. -/
theorem groupPrefix_table_room {α ξ : ℝ} {scale bits : ℕ} (calibrated : FitsLinksAt α ξ scale)
    (f : BroadcastFrame) (base : (pub 0).val = l.frame)
    (setup : GroupWeights.CheckedFrame l teams orig w (TeamScales.exterior ξ f.processors scale))
    (prefixRun : Runs pub mac (LocalRow.groupPrefix a bits) r m events t mt)
    (sched : GroupWeights.ScheduleResult l teams orig (readings mt))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ i : Fin (dir.directory pp lp).length, (dir.directory pp lp)[i.val].width = width (order i))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ i : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[i.val].cell = group (label (recv (order i)) decl.1))
    (owners : ∀ x : Fin l.groups, readings mt (teams.owners+x.val) = (group x).val)
    (tab : TableLayout) (total : tab.count = (dir.directory pp lp).length+l.groups.choose 2)
    (teamCount : teams.r+1 = tab.teams) (hR : 2 < tab.teams) (senders : dir.teams = teams.r+1)
    (storage : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (fields_le : dir.fields ≤ 2) (block : 0 < dir.block)
    (procEq : dir.processors = f.processors) (literal : dir.literal ≤ TeamScales.literal α scale)
    (teamRoom : (tab.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (f.header : ℝ) ≤ f.processors*(scale:ℝ)^(24/25:ℝ))
    (link : f.link = TeamScales.link ξ tab.teams scale) :
    let rows := combinedRow (dir.directory pp lp) owner blocks K h decl group
    tab.RowsFit w rows ∧ ∀ u v, f.header+Routing.legLoad hR (tab.widthMatrix rows) u v+
      Routing.legLoad hR (tab.widthMatrix rows) v u ≤ f.capacity := by
  intro rows
  obtain ⟨_,_,reg,_,guard⟩ := groupPrefix_budget_return prefixRun
  obtain ⟨inputs,fits⟩ := scheduled_budget_frame setup sched base
  let budget : TeamBudget.Layout := ⟨teams.r+1,TeamScales.exterior ξ f.processors scale,teams.totals⟩
  have passed := ((TeamBudget.check_test pub mac budget reg mt inputs fits).sound guard).1
  have volume : (∑ i : Fin (dir.directory pp lp).length, (dir.directory pp lp)[i.val].width) = ∑ x, width x := by
    simp_rw [sizes]
    exact order.sum_comp width
  have good := rowsFit_of_schedule dir pp lp procs fields storage owner group image sched passed (budgetLimit_fit fits)
    volume tab total teamCount senders
  exact ⟨good,capacity_of_budget_return calibrated pub mac reg mt sched image dir pp lp order sizes owner group cells owners
    tab total teamCount hR f procs fields fields_le block procEq literal teamRoom headerRoom link good inputs fits guard⟩

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

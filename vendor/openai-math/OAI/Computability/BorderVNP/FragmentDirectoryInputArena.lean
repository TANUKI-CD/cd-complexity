-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.RoutingISATableProof
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.CellSparseExteriorUnique
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch

-- OAI/Computability/BorderVNP/RoutingISASignedPrepCoupling.lean
section

/-! # Chronological choices of the signed pre-cell evaluation

Expose the actual states at the route, owned-group and bottom-report boundaries.
The geometry circuit's interpreter admits a free-input opcode in its static code.
On the physical table with zero free inputs its successful trace draws no bits.
A single such trace suffices to recover the public prefix of every joint return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally
open private groups_native from OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows

variable {dim b h K sym w : ℕ}
variable (id : TableEntry dim b h K sym → ℕ)
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

private abbrev ownerProgram := TeamRows.ownedGroups dim b h K sym
private abbrev groupProgram := scheduleGroups dim (selectorWidth dim K h)

/-- Native profile, geometric placements, row checks and physical routing directory. -/
def schedule (dim K h : ℕ) : Code := beforeRoute epochPlacement (scheduleGroups dim (selectorWidth dim K h))

/-- Post-scatter banks and report control records prepared from actual incoming bits. -/
def controls : Code := .block [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]

/-- Assemble the actual compact cell tasks from the published report and host-cell banks. -/
def arguments : Code := .block [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare,TypedBatch.entry]

/-- Task-record construction and the supplemental writes before typed serialization. -/
def beforeTyped : Code := .block [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare]

/-- The producer and serializer touch exactly the same event sequence as the compact
argument stage in the actual signed evaluator. -/
theorem arguments_split {s m es t mt} :
    Runs pub mac arguments s m es t mt ↔ Runs pub mac (.seq beforeTyped TypedBatch.entry) s m es t mt :=
  Runs.block_append_iff (a := [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare])
    (b := [TypedBatch.entry]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private noncomputable abbrev prepared := prepareExpansion epochPlacement (groupProgram (dim := dim) (K := K) (h := h))
  (signedInputs id (ownerProgram (dim := dim) (b := b) (h := h) (K := K) (sym := sym)))

private abbrev following {c : Code} {s : Bank w} {m : Memory w}
    (p : Returns c pub mac s m) (d : Code) := Returns d pub mac p.val.2.1 p.val.2.2

/-- One real return at each cut of the evaluation before the private calls. Each
later stage begins in the exact register bank and memory produced by its predecessor. -/
structure Visits (s : Bank w) (m : Memory w) where
  /-- Fitted profile and concrete emitted public tables. -/
  profile : Returns (schedule dim K h) pub mac s m
  /-- Complete four-pass routing return. -/
  routing : following pub mac profile route
  /-- Installed constant words and cube recipe tables. -/
  constants : following pub mac routing (CubeConstants.install id)
  /-- Owned packet and singleton scans. -/
  owned : following pub mac constants (TeamRows.ownedGroups dim b h K sym)
  /-- Zero tail checks, host copies and emitted cell controls. -/
  controls : following pub mac owned SignedPrep.controls
  /-- Actual bottom report choices. -/
  reports : following pub mac controls DiagonalTallyCellReports.prepareCellReports
  /-- Serialized arguments to the private cell dispatcher. -/
  arguments : following pub mac reports SignedPrep.arguments

private theorem input_iff (owned : Code) {s m es t mt} :
    Runs pub mac (signedInputs id owned) s m es t mt ↔
      Runs pub mac (.seq (CubeConstants.install id) (.seq owned (.seq controls
        (.seq DiagonalTallyCellReports.prepareCellReports arguments)))) s m es t mt := by
  let a := [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]
  let l := [DiagonalTallyCellReports.prepareCellReports,FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,
    CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]
  change Runs pub mac (.seq _ (.seq owned (.block (a++l)))) _ _ _ _ _ ↔
    Runs pub mac (.seq _ (.seq owned (.seq (.block a) (.block l)))) _ _ _ _ _
  simp only [Runs.seq_iff, Runs.block_append_iff (a := a) (b := l) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]

private theorem cut {c : Code} {s m} (p q : Returns c pub mac s m) {l l' : List (TeamRAM.Event w)}
    (e : p.val.1 ++ l = q.val.1 ++ l') : p=q ∧ l=l' := by
  obtain ⟨ev,st,mm⟩ := p.property.eq_of_shared_events q.property e
  exact ⟨Subtype.ext (Prod.ext ev (Prod.ext st mm)),List.append_cancel_left (ev ▸ e)⟩

/-- The five physical phases after routing, up to the completed private call arguments. -/
noncomputable def inputVisitsEquiv (owned : Code) (s : Bank w) (m : Memory w) :
    (Σ c : Returns (CubeConstants.install id) pub mac s m,
      Σ o : following pub mac c owned, Σ d : following pub mac o controls,
      Σ f : following pub mac d DiagonalTallyCellReports.prepareCellReports, following pub mac f arguments) ≃
      Returns (signedInputs id owned) pub mac s m := by
  let go (v : Σ c : Returns (CubeConstants.install id) pub mac s m,
      Σ o : following pub mac c owned, Σ d : following pub mac o controls,
      Σ f : following pub mac d DiagonalTallyCellReports.prepareCellReports, following pub mac f arguments) :
      Returns (signedInputs id owned) pub mac s m :=
    ⟨(v.1.val.1 ++ (v.2.1.val.1 ++ (v.2.2.1.val.1 ++ (v.2.2.2.1.val.1 ++ v.2.2.2.2.val.1))),v.2.2.2.2.val.2),
      (input_iff id pub mac owned).mpr (v.1.property.seq (v.2.1.property.seq
        (v.2.2.1.property.seq (v.2.2.2.1.property.seq v.2.2.2.2.property))))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨c,o,d,f,a⟩ ⟨c',o',d',f',a'⟩ eq
    have vals := congrArg Subtype.val eq
    change (c.val.1 ++ (o.val.1 ++ (d.val.1 ++ (f.val.1 ++ a.val.1))),a.val.2) =
      (c'.val.1 ++ (o'.val.1 ++ (d'.val.1 ++ (f'.val.1 ++ a'.val.1))),a'.val.2) at vals
    obtain ⟨head,last⟩ := Prod.mk.inj vals
    obtain ⟨rfl,head⟩ := cut pub mac c c' head
    obtain ⟨rfl,head⟩ := cut pub mac o o' head
    obtain ⟨rfl,head⟩ := cut pub mac d d' head
    obtain ⟨rfl,head⟩ := cut pub mac f f' head
    obtain rfl : a=a' := Subtype.ext (Prod.ext head last)
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨_,_,_,_,rfl,rc,rest⟩ := Runs.seq_iff.mp ((input_iff id pub mac owned).mp run)
    obtain ⟨_,_,_,_,rfl,ro,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rd,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rf,ra⟩ := Runs.seq_iff.mp rest
    exact ⟨⟨⟨(_,_,_),rc⟩,⟨(_,_,_),ro⟩,⟨(_,_,_),rd⟩,⟨(_,_,_),rf⟩,⟨(_,_,_),ra⟩⟩,rfl⟩

/-- The input constructor appends the five concrete traces in visitation order. -/
theorem inputVisitsEquiv_val (owned : Code) {s m}
    (c : Returns (CubeConstants.install id) pub mac s m)
    (o : following pub mac c owned) (d : following pub mac o controls)
    (f : following pub mac d DiagonalTallyCellReports.prepareCellReports) (a : following pub mac f arguments) :
    (inputVisitsEquiv id pub mac owned s m ⟨c,o,d,f,a⟩).val =
      (c.val.1 ++ (o.val.1 ++ (d.val.1 ++ (f.val.1 ++ a.val.1))),a.val.2) := rfl

private theorem preparation_iff {s m es t mt} : Runs pub mac (prepared id) s m es t mt ↔
    Runs pub mac (.seq (schedule dim K h) (.seq route (signedInputs id (TeamRows.ownedGroups dim b h K sym)))) s m es t mt :=
  Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program,scheduleGroups dim (selectorWidth dim K h)])
    (b := [route,signedInputs id (TeamRows.ownedGroups dim b h K sym)]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- Every successful native preparation gives one chronological sequence of physical
stage returns, including its exact final bank and memory. This also covers early
rejection in any individual stage. -/
noncomputable def visitsEquiv (s : Bank w) (m : Memory w) :
    Visits id pub mac s m ≃ Returns (prepared id) pub mac s m := by
  let go (v : Visits id pub mac s m) : Returns (prepared id) pub mac s m :=
    ⟨(v.profile.val.1 ++ (v.routing.val.1 ++ (v.constants.val.1 ++ (v.owned.val.1 ++
      (v.controls.val.1 ++ (v.reports.val.1 ++ v.arguments.val.1))))),v.arguments.val.2),
      (preparation_iff id pub mac).mpr (v.profile.property.seq (v.routing.property.seq
        ((input_iff id pub mac _).mpr (v.constants.property.seq (v.owned.property.seq
          (v.controls.property.seq (v.reports.property.seq v.arguments.property)))))))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨p,r,c,o,d,f,a⟩ ⟨p',r',c',o',d',f',a'⟩ eq
    have vals := congrArg Subtype.val eq
    change (p.val.1++(r.val.1++(c.val.1++(o.val.1++(d.val.1++(f.val.1++a.val.1))))),a.val.2) =
      (p'.val.1++(r'.val.1++(c'.val.1++(o'.val.1++(d'.val.1++(f'.val.1++a'.val.1))))),a'.val.2) at vals
    obtain ⟨head,last⟩ := Prod.mk.inj vals
    obtain ⟨rfl,head⟩ := cut pub mac p p' head
    obtain ⟨rfl,head⟩ := cut pub mac r r' head
    obtain ⟨rfl,head⟩ := cut pub mac c c' head
    obtain ⟨rfl,head⟩ := cut pub mac o o' head
    obtain ⟨rfl,head⟩ := cut pub mac d d' head
    obtain ⟨rfl,head⟩ := cut pub mac f f' head
    obtain rfl : a=a' := Subtype.ext (Prod.ext head last)
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨_,_,_,_,rfl,rp,rest⟩ := Runs.seq_iff.mp ((preparation_iff id pub mac).mp run)
    obtain ⟨_,_,_,_,rfl,rr,inputs⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rc,rest⟩ := Runs.seq_iff.mp ((input_iff id pub mac _).mp inputs)
    obtain ⟨_,_,_,_,rfl,ro,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rd,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rf,ra⟩ := Runs.seq_iff.mp rest
    exact ⟨⟨⟨(_,_,_),rp⟩,⟨(_,_,_),rr⟩,⟨(_,_,_),rc⟩,⟨(_,_,_),ro⟩,
      ⟨(_,_,_),rd⟩,⟨(_,_,_),rf⟩,⟨(_,_,_),ra⟩⟩,rfl⟩

/-- Concatenation of the seven real event streams and exact final state. -/
theorem visitsEquiv_val {s m} (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val =
    (v.profile.val.1 ++ (v.routing.val.1 ++ (v.constants.val.1 ++ (v.owned.val.1 ++
      (v.controls.val.1 ++ (v.reports.val.1 ++ v.arguments.val.1))))),v.arguments.val.2) := rfl

/-- The joint cut exposes the real register bank and complete RAM passed to the private cells. -/
theorem visitsEquiv_outState {s m} (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val.2 = v.arguments.val.2 := rfl

/-- Each of the seven native stages is charged on its own true event stream. -/
theorem cost {s m} (v : Visits id pub mac s m) :
    traceCost (visitsEquiv id pub mac s m v).val.1 =
      traceCost v.profile.val.1 + (traceCost v.routing.val.1 + (traceCost v.constants.val.1 +
        (traceCost v.owned.val.1 + (traceCost v.controls.val.1 +
          (traceCost v.reports.val.1 + traceCost v.arguments.val.1))))) := by
  simp only [visitsEquiv_val,Transmission.cost_append]

/-- The three disjoint choice streams following the public profile. -/
structure Tapes where
  /-- Choice bits read by the co-located transfers during routing. -/
  transfer : List Bool
  /-- Choice bits read while scanning the team’s owned packets and singleton slots. -/
  owned : List Bool
  /-- Choice bits read by the bottom report producer. -/
  report : List Bool
  deriving DecidableEq

/-- Bits read by co-located transfers, private packet/singleton slots, and bottom reports. -/
def tapes {s m} (v : Visits id pub mac s m) : Tapes :=
  ⟨v.routing.val.1.flatMap TeamRAM.Event.choices,v.owned.val.1.flatMap TeamRAM.Event.choices,
    v.reports.val.1.flatMap TeamRAM.Event.choices⟩

/-- An actual ordinary return on an empty private tape is the unique return
from that state, even when the interpreter contains dormant choice opcodes. -/
theorem return_eq_of_empty {c : Code} {s m} (native : c.nativeOnly=true) (p r : Returns c pub mac s m)
    (noBits : p.val.1.flatMap TeamRAM.Event.choices=[]) : p=r := by
  have same := DiagonalResidueRAM.unique_returns (c.program_tag_native native) p.property r.property
    (tail := r.val.1.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [noBits])
  exact Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))

private theorem schedule_native (n K h : ℕ) : (schedule n K h).nativeOnly=true := by
  simp only [schedule,beforeRoute,Code.block,Code.nativeOnly,groups_native,
      show epochPlacement.nativeOnly=true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,Bool.and_self]

/-- The complete private stream of the returned preparation, after stripping its
unique public prefix and all deterministic state construction. -/
theorem choices {s m} (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val.1.flatMap TeamRAM.Event.choices =
    (tapes id pub mac v).transfer ++ ((tapes id pub mac v).owned ++ (tapes id pub mac v).report) := by
  have peq := return_eq_of_empty pub mac (schedule_native ..) p v.profile empty
  have const : v.constants.val.1.flatMap TeamRAM.Event.choices=[] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (v.constants.property.unsigned_events (CubeConstants.install_unsigned id).1 e he).1
  have first : v.profile.val.1.flatMap TeamRAM.Event.choices=[] := peq ▸ empty
  simp only [visitsEquiv_val,List.flatMap_append,first,const,Pins.noChoices v.controls.property (by decide),
    Pins.noChoices v.arguments.property (by decide),List.append_nil,List.nil_append,tapes]

/-- At fixed physical inputs and substituted pins, two passing triples of stage
choices give distinct complete native preparations. -/
theorem tapes_injective {s m} (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) :
    Function.Injective (tapes id pub mac (s := s) (m := m)) := by
  intro a b eq
  let e := visitsEquiv id pub mac s m
  have same : (e a).val.1.flatMap TeamRAM.Event.choices = (e b).val.1.flatMap TeamRAM.Event.choices := by
    let flat (x : Tapes) := x.transfer ++ (x.owned ++ x.report)
    exact (choices id pub mac p empty a).trans ((congrArg flat eq).trans (choices id pub mac p empty b).symm)
  have ends := DiagonalResidueRAM.unique_returns ((prepared id).program_tag_native (signedPrepare_nativeOnly id))
    (e a).property (e b).property (tail := []) (tail' := []) (congrArg (· ++ []) same)
  exact e.injective (Subtype.ext (Prod.ext ends.1 (Prod.ext ends.2.1 ends.2.2)))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepReportTail.lean
section

/-! # Physically prepared report assignments before private cell dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports BorderVNP.Cube

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- All real local continuations from the just-returned owned-group state. -/
abbrev LocalTail (s : Bank w) (m : Memory w) :=
  Σ d : Returns controls pub mac s m,
    Σ r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2, Returns arguments pub mac r.val.2.1 r.val.2.2

private theorem deterministic_eq {c : Code} {s m} (det : c.deterministic=true)
    (x y : Returns c pub mac s m) : x=y := by
  obtain ⟨ev,reg,mem⟩ := x.property.unique_of_deterministic det y.property
  exact Subtype.ext (Prod.ext ev (Prod.ext reg mem))

/-- Reindex the real continuation by the per-cell physical report assignments. A
report is retained precisely when the actual compact task serializer returns at
its own post-report state. Every such state and every chronological bit is kept. -/
noncomputable def checkedReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description) :
    let report := assignedReportReturnEquiv seed mac d.val.2.1
    LocalTail pub mac s m ≃ {rows : ReportAssignments cs //
      Nonempty (Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2)} := by
  intro report
  let localAt (y : Returns controls pub mac s m) :=
    Σ r : Returns prepareCellReports pub mac y.val.2.1 y.val.2.2, Returns arguments pub mac r.val.2.1 r.val.2.2
  let once : localAt d ≃ LocalTail pub mac s m := Equiv.ofBijective (Sigma.mk d) ⟨
    fun _ _ e => eq_of_heq (Sigma.mk.inj e).2,
    fun ⟨d',t⟩ => by
      obtain rfl := deterministic_eq pub mac (by decide) d d'
      exact ⟨t,rfl⟩⟩
  let chooseArgs : (Σ rows : ReportAssignments cs, Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2) ≃
      {rows : ReportAssignments cs // Nonempty (Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2)} :=
    { toFun x := ⟨x.1,⟨x.2⟩⟩
      invFun x := ⟨x.val,x.property.some⟩
      left_inv := fun ⟨r,a⟩ => congrArg (Sigma.mk r) (deterministic_eq pub mac (by decide) _ a)
      right_inv _ := rfl }
  exact once.symm.trans ((Equiv.sigmaCongrLeft' report.symm).trans chooseArgs)

/-- If the concrete post-report task buffers fit for every assignment, its physical
argument run closes the acceptance condition. This map retains every report once. -/
noncomputable def allReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description)
    (fitted : ∀ rows : ReportAssignments cs, let r := assignedReportReturnEquiv seed mac d.val.2.1 rows
      Nonempty (Returns arguments pub mac r.val.2.1 r.val.2.2)) :
    LocalTail pub mac s m ≃ ReportAssignments cs :=
  (checkedReportTailEquiv pub mac d seed).trans (Equiv.subtypeUnivEquiv fitted)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepPublic.lean
section

/-! # Recovering the public profile from every native signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally GeometryFrameEncoding

variable {w dim K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

private theorem groups_deterministic (n bits : ℕ) : (scheduleGroups n bits).deterministic=true := by
  simp only [scheduleGroups,Code.block,Code.deterministic,CubeHeaderInstall.install_deterministic,
    show LabelIndex.directoryProgram.deterministic=true by decide,show NativeIntervals.prepare.deterministic=true by decide,
    show CubePowers.install.deterministic=true by decide,show HeaderDecode.program.deterministic=true by decide,
    show CubeLengths.minimum.deterministic=true by decide,show GroupWeights.checkedSchedule.deterministic=true by decide,
    show CellBanks.install.deterministic=true by decide,show PairDirectory.directory.deterministic=true by decide,
    show Transmission.DataWriter.program.deterministic=true by decide,show SharedRows.program.deterministic=true by decide,
    Bool.and_self]

/-- The concrete geometry evaluator runs before any routing operation. The rest
of the public schedule introduces no choices, including all its validation branches. -/
theorem schedule_geometry (p : Returns (schedule dim K h) pub mac s m) :
    ∃ e : Returns GeometryAdvice.reconstruct pub mac s m,
      p.val.1.flatMap TeamRAM.Event.choices=e.val.1.flatMap TeamRAM.Event.choices := by
  have first : Runs pub mac (.seq (.seq GeometryAdvice.reconstruct PrivatePlacement.program)
    (.seq Packing.Directory.ISA.program (scheduleGroups dim (selectorWidth dim K h)))) s m
    p.val.1 p.val.2.1 p.val.2.2 := p.property
  obtain ⟨_,_,es,fs,eq,epoch,rest⟩ := Runs.seq_iff.mp first
  obtain ⟨_,_,a,d,ea,geom,place⟩ := Runs.seq_iff.mp epoch
  have no := Pins.noChoices rest (by
    simp only [Code.deterministic,show Packing.Directory.ISA.program.deterministic=true by decide,
      groups_deterministic,Bool.and_self])
  exact ⟨⟨(_,_,_),geom⟩,by simp only [eq,ea,List.flatMap_append,no,Pins.noChoices place (by decide),List.append_nil]⟩

variable {u o b : ℕ} (f : BroadcastFrame) (a : GeometryAdvice.Stripe) (L : Pins.Layout)
    (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (physical : GeometryAdvice.PhysicalInput pub m f a L P l base start src t x)

include fit space layout physical in
/-- A returned native public schedule forces its *actual* selected profile to be valid
and consumes zero private bits. The interpreter's free-input instruction is dormant
because the actual physical table has `Fin 0` free inputs. -/
theorem schedule_profile (p : Returns (schedule dim K h) pub mac s m) :
    GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true ∧ p.val.1.flatMap TeamRAM.Event.choices=[] := by
  obtain ⟨g,ge⟩ := schedule_geometry p
  have valid : GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true := by
    cases v : GeometryOutput.validBit t (Sum.elim x Fin.elim0) with
    | false => exact (GeometryAdvice.reconstruct_invalid pub mac s m f a L P l base start src t x
        fit space layout physical v g.property).elim
    | true => rfl
  obtain ⟨es,z,mz,r,_cost,bits,_image⟩ := GeometryAdvice.reconstruct_runs pub mac s m f a L P l base start src t x
    fit space layout physical valid
  let e : Returns GeometryAdvice.reconstruct pub mac s m := ⟨(es,z,mz),r⟩
  have eq := return_eq_of_empty pub mac (by decide) e g bits
  exact ⟨valid,ge.trans ((congrArg (fun p : Returns GeometryAdvice.reconstruct pub mac s m =>
    p.val.1.flatMap TeamRAM.Event.choices) eq).symm.trans bits)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepJoint.lean
section

/-! # The actual joint route inside the signed preparations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally


variable {dim b h K sym w : ℕ} (id : TableEntry dim b h K sym → ℕ)

private noncomputable abbrev inputs := signedInputs id (TeamRows.ownedGroups dim b h K sym)

variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- At a valid fitted profile, erase its sole public return and separate the real
route from every subsequent local packet, report and private argument preparation. -/
noncomputable def fixedScheduleEquiv (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) :
    (Σ r : Returns route pub mac p.val.2.1 p.val.2.2, Returns (inputs id) pub mac r.val.2.1 r.val.2.2) ≃
      Returns (prepared id) pub mac s m := by
  let go (v : Σ r : Returns route pub mac p.val.2.1 p.val.2.2, Returns (inputs id) pub mac r.val.2.1 r.val.2.2) :
      Returns (prepared id) pub mac s m :=
    ⟨(p.val.1++(v.1.val.1++v.2.val.1),v.2.val.2),
      (preparation_iff id pub mac).mpr (p.property.seq (v.1.property.seq v.2.property))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨r,z⟩ ⟨r',z'⟩ eq
    have same : (p.val.1++(r.val.1++z.val.1),z.val.2) = (p.val.1++(r'.val.1++z'.val.1),z'.val.2) :=
      congrArg Subtype.val eq
    obtain ⟨head,last⟩ := Prod.mk.inj same
    obtain ⟨rfl,h⟩ := cut pub mac r r' (List.append_cancel_left head)
    exact congrArg (Sigma.mk r) (Subtype.ext (Prod.ext h last))
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨t,mt,a,rest,rfl,start,later⟩ := Runs.seq_iff.mp ((preparation_iff id pub mac).mp run)
    have same := congrArg Subtype.val (return_eq_of_empty pub mac (schedule_native ..) p ⟨(a,t,mt),start⟩ empty)
    change p.val = (a,t,mt) at same
    obtain ⟨u,mu,b,c,rfl,rt,localRun⟩ := Runs.seq_iff.mp later
    let routeReturn : Returns route pub mac p.val.2.1 p.val.2.2 :=
      ⟨(b,u,mu),by rw [same]; exact rt⟩
    let suffix : Returns (inputs id) pub mac routeReturn.val.2.1 routeReturn.val.2.2 := ⟨(c,z,mz),localRun⟩
    exact ⟨⟨routeReturn,suffix⟩,Subtype.ext (by change (p.val.1++(b++c),z,mz) = _; rw [same])⟩

/-- Reindex pointwise chosen routes and their continuations by one all-team
route family and one local continuation on each team's own post-route state. -/
private def simultaneous {U : Type*} {Route : U → Type*} {Local : ∀ u, Route u → Type*} :
    ((u : U) → Σ r : Route u, Local u r) ≃ Σ r : (u : U) → Route u, (u : U) → Local u (r u) where
  toFun p := ⟨fun u => (p u).1,fun u => (p u).2⟩
  invFun p u := ⟨p.1 u,p.2 u⟩
  left_inv p := by funext u; rfl
  right_inv _ := rfl

variable {U : Type*} {pubs : U → Arg → Word w} {macs : U → TeamOpcode.Macros w 8}
    {banks : U → Bank w} {mems : U → Memory w}

/-- For each actually routed assignment, the remaining fibers contain exactly
the local owned-group and report paths on its physically realized memory. -/
noncomputable def jointRouteCut (publicRun : ∀ u, Returns (schedule dim K h) (pubs u) (macs u) (banks u) (mems u))
    (empty : ∀ u, (publicRun u).val.1.flatMap TeamRAM.Event.choices=[]) :
    ((u : U) → Returns (prepared id) (pubs u) (macs u) (banks u) (mems u)) ≃
      (Σ z : (u : U) → Returns route (pubs u) (macs u) (publicRun u).val.2.1 (publicRun u).val.2.2,
        (u : U) → Returns (inputs id) (pubs u) (macs u) (z u).val.2.1 (z u).val.2.2) :=
  (Equiv.piCongrRight fun u => (fixedScheduleEquiv id (publicRun u) (empty u)).symm).trans simultaneous

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveExteriorPrepare.lean
section

/-! # The exterior and route cut on the original signed preparation program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout)
variable {axes groups blocks K h b symbols : ℕ} (decl : LengthDeclaration axes groups)
variable (fixed : Block (R+1)) (header : List Bool) (len : header.length = L.header)
variable (id : TableEntry axes b h K symbols → ℕ)

local notation "Input" => signedInputs id (TeamRows.ownedGroups axes b h K symbols)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups axes (selectorWidth axes K h)) Input
local notation "Domain" => HeaderExterior L header
set_option quotPrecheck false in
local notation "Raw" => {z : Symbols groups → List Bool // ∀ p, (z p).length = SharedRows.reserved blocks K h decl p}

/-- At a fixed source header, the complete joint signed preparation on every
physical exterior is equivalent to its shared row words and the remaining native
input builders on the unique routed exterior. All chronological branch and
post-route memory dependencies of the original signed program are retained. -/
noncomputable def exteriorPreparedEquiv {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin groups → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : Domain → Fin (R+1) → Arg → Word w) (mac : Domain → Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Domain → Fin (R+1) → Bank w) (mem : Domain → Fin (R+1) → Memory w)
    (schedule : ∀ x u, Returns (SignedPrep.schedule axes K h) (pub x u) (mac x u) (bank x u) (mem x u))
    (empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices = [])
    (initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x)
      (fun u => (schedule x u).val.2.2) dst ib hb sb guess)
    (copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w)
    (emitted : ∀ x u, g.Emitted (src x u) (readings (schedule x u).val.2.2)) (fitted : ∀ x u, g.Fits w (src x u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : ∀ x, SymbolFrame g (src x anchor) blocks K h decl group) :
    let E := exteriorNativeRoutesEquiv G L tab row D pp lp guess g decl fixed header len pub mac
      (fun x u => (schedule x u).val.2.1) (fun x u => (schedule x u).val.2.2) initialized copies
      emitted fitted records count dataCount room frame
    (Σ x : Domain, ∀ u, Returns Prepared (pub x u) (mac x u) (bank x u) (mem x u)) ≃
      Σ z : Raw, let replay := E.symm z
        ∀ u, Returns Input (pub replay.1 u) (mac replay.1 u) (replay.2 u).val.2.1 (replay.2 u).val.2.2 := by
  intro E
  let routes (x : Domain) := ∀ u, Returns route (pub x u) (mac x u) (schedule x u).val.2.1 (schedule x u).val.2.2
  let rest (x : Domain) (z : routes x) := ∀ u, Returns Input (pub x u) (mac x u) (z u).val.2.1 (z u).val.2.2
  let cut := Equiv.sigmaCongrRight fun x : Domain => SignedPrep.jointRouteCut id (schedule x) (empty x)
  exact cut.trans ((Equiv.sigmaAssoc rest).symm.trans (Equiv.sigmaCongrLeft' E))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorOwnedControlReturns.lean
section

/-! # Native control returns and the two physical padding pins

At the return of the owned packet scans the signed evaluator runs the same
four instructions as the finite evaluator. Across all teams, this part of a
preparation has a unique returning chronology exactly when both ends of every
unused physical slot are zero. Its output is the memory on which the private
bottom-report stage actually starts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator BorderVNP.Cube DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {start : Bank w} {mem : Memory w}

/-- The trace consumes no private choices, carries only positive signs, fits the
physical cost bound, and returns the actual host, bundle and control writes. -/
def Inputs.ReturnImage (H : Inputs) (ret : Returns SignedPrep.controls pub mac start mem) : Prop :=
  TraceOK ret.val.1 [] ret.val.1.length ∧ traceCost ret.val.1 ≤ H.cost (pub 0).val (readings mem) ∧
    readings ret.val.2.2 = H.image (pub 0).val (readings mem)

/-- Equality of the event stream, final register bank and complete RAM of two
returning executions of the four native control stages. -/
theorem control_return_unique (p q : Returns SignedPrep.controls pub mac start mem) : p=q := by
  have eqn := p.property.unique_of_deterministic (by decide) q.property
  exact Subtype.ext (Prod.ext eqn.1 (Prod.ext eqn.2.1 eqn.2.2))

variable (H : Inputs) (ready : Ready H (pub 0).val (readings mem) w)

include ready in
/-- The native four-stage return exists and is unique exactly when the padding
test on its starting word memory passes. -/
theorem unique_return_iff_valid :
    (∃! ret : Returns SignedPrep.controls pub mac start mem, H.ReturnImage ret) ↔
      (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem) := by
  constructor
  · rintro ⟨ret,_,_⟩
    exact ((run H ready).sound ret.property).1
  · intro valid
    obtain ⟨es,r,m,path,clean,cost,words⟩ := Owned.traceRun_unsigned
      ((run (s := start) H ready).complete valid) (by decide)
    exact ⟨⟨(es,r,m),path⟩,⟨clean,cost,words⟩,fun other _ => control_return_unique other _⟩

include ready in
/-- Any actual return, including one extracted from a longer preparation, passes
the local guard and has the indicated trace, cost and complete post-control memory. -/
theorem control_return_facts (ret : Returns SignedPrep.controls pub mac start mem) :
    (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem) ∧ H.ReturnImage ret := by
  have valid := ((run H ready).sound ret.property).1
  obtain ⟨p,hp,_⟩ := (unique_return_iff_valid (start := start) H ready).2 valid
  exact ⟨valid,control_return_unique p ret ▸ hp⟩

section ControlFamily

variable {Team : Type*}

/-- Simultaneous returns from the real post-ownership banks, including every
team's complete event stream, final registers and word memory. -/
abbrev TeamControls (pub : Team → Arg → Word w) (mac : Team → TeamOpcode.Macros w 8)
    (reg : Team → Bank w) (mem : Team → Memory w) :=
  ∀ u, Returns SignedPrep.controls (pub u) (mac u) (reg u) (mem u)

/-- The exact relation of the native controls to a given physical condition.
Every returning family satisfies the image description, including families
extracted from longer preparations with arbitrary subsequent report choices. -/
structure ControlFamily (program : Team → Inputs) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (reg : Team → Bank w) (mem : Team → Memory w)
    (pins : Prop) : Prop where
  /-- Unique successful family including its physical trace and output conditions. -/
  unique : (∃! ret : TeamControls pub mac reg mem, ∀ u, (program u).ReturnImage (ret u)) ↔ pins
  /-- A simultaneous return exists exactly on the admitted physical assignments. -/
  returns : Nonempty (TeamControls pub mac reg mem) ↔ pins
  /-- Every returning family computes the specified outputs at all report inputs. -/
  images : ∀ ret : TeamControls pub mac reg mem, ∀ u, (program u).ReturnImage (ret u)

/-- On the actual four-stage entry operands, any returning family is the one
physical family singled out by the success condition. -/
theorem ControlFamily.of_ready {program : Team → Inputs} {publicWord : Team → Arg → Word w}
    {macros : Team → TeamOpcode.Macros w 8} {reg : Team → Bank w} {ram : Team → Memory w}
    {pins : Prop} (readyTeam : ∀ u, Ready (program u) (publicWord u 0).val (readings (ram u)) w)
    (unique : (∃! ret : TeamControls publicWord macros reg ram, ∀ u, (program u).ReturnImage (ret u)) ↔ pins) :
    ControlFamily program publicWord macros reg ram pins := by
  have images (ret : TeamControls publicWord macros reg ram) (u : Team) :=
    (control_return_facts (program u) (readyTeam u) (ret u)).2
  refine ⟨unique,⟨?_,?_⟩,images⟩
  · rintro ⟨ret⟩
    exact unique.mp ⟨ret,images ret,fun other _ => funext fun u => control_return_unique (other u) (ret u)⟩
  · intro passed
    exact ⟨(unique.mpr passed).exists.choose⟩

end ControlFamily

open VPVNP.MotifBase HostAddress Crossing Physical NativeIntervals

variable {Team : Type*} {n d blocks b h K s D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
variable {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
variable (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
variable (image : interval.Image before interval.count dir)
variable (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b))
variable {i : Fin (n+1)} {group : Fin d → Team} {number : Team ↪ ℕ}
variable {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}

section Teams

variable (program : Team → Inputs) (publicWord : Team → Arg → Word w)
variable (macros : Team → TeamOpcode.Macros w 8) (reg : Team → Bank w) (ram : Team → Memory w)

variable (readyTeam : ∀ t, Ready (program t) (publicWord t 0).val (readings (ram t)) w)
variable (banks : EndBanks i group (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))).packets)
  (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))).singles)
  (fun t => readings (ram t)) single ends K s)
variable (headers : ∀ t, Padding.TailHeader i group number t
  (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))) (readings (ram t))
  (fun k => dir (interval.widths+k)) blocks b h K s)

include rows image readyTeam banks headers in
/-- A simultaneous returning control path exists precisely when the two physical
pins vanish on every unused slot. This path is unique as a dependent family
of actual traces, final register banks and word memories. -/
theorem team_returns_iff_pins :
    (∃! ret : ∀ t, Returns SignedPrep.controls (publicWord t) (macros t) (reg t) (ram t),
      ∀ t, (program t).ReturnImage (ret t)) ↔
    ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
      readEnd single ends false q = false ∧ readEnd single ends true q = false := by
  have physical := Padding.valid_iff_pins (layout := fun t => Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t)))
    rows image cap banks headers
  constructor
  · rintro ⟨ret,_,_⟩
    exact physical.mp fun t => (control_return_facts (program t) (readyTeam t) (ret t)).1
  · intro pins
    have valid := physical.mpr pins
    choose ret result using fun t => ((unique_return_iff_valid (start := reg t) (mac := macros t)
      (program t) (readyTeam t)).mpr (valid t)).exists
    exact ⟨ret,result,fun other _ => funext fun t => control_return_unique (other t) (ret t)⟩

end Teams

section Visits

variable (id : TableEntry n b h K s → ℕ) (program : Team → Inputs)
variable (publicWord : Team → Arg → Word w) (macros : Team → TeamOpcode.Macros w 8)
variable {initial : Team → Bank w} {input : Team → Memory w}
variable (v : ∀ t, SignedPrep.Visits id (publicWord t) (macros t) (initial t) (input t))

variable (readyTeam : ∀ t, Ready (program t) (publicWord t 0).val (readings (v t).owned.val.2.2) w)
variable (banks : EndBanks i group (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)).packets)
  (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)).singles)
  (fun t => readings (v t).owned.val.2.2) single ends K s)
variable (headers : ∀ t, Padding.TailHeader i group number t
  (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)) (readings (v t).owned.val.2.2)
  (fun k => dir (interval.widths+k)) blocks b h K s)

include rows image readyTeam banks headers in
/-- Extract both zero pins from arbitrary returning signed preparations and identify
the precise memory, empty tape and positive trace at every actual report input. -/
theorem visits_control_pins :
    (∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
      readEnd single ends false q = false ∧ readEnd single ends true q = false) ∧
    ∀ t, (program t).ReturnImage (v t).controls := by
  have fact (t : Team) := control_return_facts (program t) (readyTeam t) (v t).controls
  have physical := Padding.valid_iff_pins
    (layout := fun t => Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2))
    rows image cap banks headers
  exact ⟨physical.mp (fun t => (fact t).1),fun t => (fact t).2⟩

end Visits
end FiniteEvaluator.OpenSuffix

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockArgumentVisits.lean
section

/-! # Chronological clock of the arguments stage after report emission

The sparse public directory, owned task producer, and three consecutive
argument writers run on successive physical memories. Their combined
charge also includes the word lengths published for the following private
calls, whether or not those calls eventually succeed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellSparse CompactMachine
open private bounded_cost from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

variable {w : ℕ}

/-- The two consecutive public array layouts read by the fragment emitter
and stable bucket after the reports have been placed. -/
structure FragmentDirectoryInput (pub : Arg → Word w) (m : Memory w) where
  /-- The three input scans and their common output bank. -/
  layout : FragmentRows.Layout
  /-- The stable per-cell bucketing arrays. -/
  bucket : FragmentBucket.Layout
  /-- Address of the indirect scalar control table. -/
  control : ℕ
  /-- Actual frame words consumed by the emitter. -/
  loaded : layout=FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
  /-- All source intervals and quadruple destinations fit. -/
  fit : layout.Fits w (readings m)
  /-- The stable sort reads the emitter's output base. -/
  base : bucket.quads=layout.quads
  /-- Its row count is precisely the number of emitted quadruples. -/
  rows : bucket.rows=(layout.stream (readings m)).length
  /-- Both programs use the same number of cell bins. -/
  cells : bucket.cells=layout.cells
  /-- The occupied sort inputs and output bins are disjoint. -/
  room : bucket.Fits w
  /-- The stable sort's inputs are loaded from the post-emission memory. -/
  header : bucket.Header (readings pub 0) control (layout.image (readings m))
  /-- The frame operand for the indirect control address fits. -/
  frame : readings pub 0+92 < 2^w
  /-- Every scalar input to the bucket pass fits. -/
  controlRoom : control+33 < 2^w

/-- Source rows and physical reservations for the supplemental, exterior
and typed passes. The compressed word memory is their intermediate native
image, before the last initializer. -/
structure SparseCallInput (pub : Arg → Word w) (m : Memory w) where
  /-- Seven-word task table. -/
  table : ℕ
  /-- Four-word supplemental controls. -/
  controls : ℕ
  /-- Number of tasks owned by this processor. -/
  count : ℕ
  /-- Input length determining the private burst cap. -/
  n : ℕ
  /-- The supplemental section of each compact row. -/
  merge : ℕ → CellPacket.Supplement.Batch.Cell
  /-- Addressable root frame and indirect supplemental pointer. -/
  frame : (pub 0).val+92 < 2^w
  /-- Indirect control row pointer fits. -/
  pointer : readings m ((pub 0).val+92)+11 < 2^w
  /-- The compact task count comes from the published owner scan. -/
  length : readings m ((pub 0).val+90)=count
  /-- The root frame addresses the original task table. -/
  base : readings m ((pub 0).val+89)=table
  /-- The indirect control table addresses the supplemental rows. -/
  indirect : readings m (readings m ((pub 0).val+92)+11)=controls
  /-- Seven words per owned task. -/
  taskRoom : table+7*count ≤ 2^w
  /-- Four control words per owned task. -/
  controlRoom : controls+4*count ≤ 2^w
  /-- The initial supplemental descriptor, sidecar counts and live sources. -/
  source : ∀ i < count, CellPacket.Supplement.Batch.Stored (merge i) table controls i m ∧
    CellPacket.Supplement.Batch.Room (merge i) w
  /-- Earlier supplemental writes preserve every later supplemental source. -/
  apart : ∀ i < count, ∀ j < i, ∀ a ∈ (merge i).sources table controls i, (merge j).Outside a
  /-- Address and length of the occupied sparse tables. -/
  layout : SparseExterior.Layout
  /-- Actual occupied spans and report tails. -/
  owned : ℕ → SparseExterior.Owned
  /-- The sparse writer shares the processor's root frame. -/
  root : (pub 0).val=layout.frame
  /-- Its last indirect scalar operand fits. -/
  header : layout.control+36 < 2^w
  /-- The real task and bucket pointers survive the preceding descriptor pass. -/
  loaded : layout.Loaded (readings (CellPacket.Supplement.Batch.written m merge count))
  /-- The addressed live bits, report tail and destinations satisfy the sparse writer. -/
  initial : ∀ i < layout.count, (owned i).Initial layout i (CellPacket.Supplement.Batch.written m merge count)
  /-- Earlier sparse writes preserve every later sparse source. -/
  independent : ∀ i < layout.count, ∀ j < i, ∀ a, (owned i).Source layout i a → (owned j).Outside layout j a
  /-- Real word memory after writing the encoded exterior and updating the pointers. -/
  compressed : Memory w
  /-- Exact native postimage of the two preceding passes. -/
  image : readings compressed=SparseExterior.written layout owned (readings (CellPacket.Supplement.Batch.written m merge count))
    layout.count
  /-- Typed task contents in the resulting physical memory. -/
  tasks : ℕ → TypedBatch.Task
  /-- Compact physical arguments named by the published call directory. -/
  cells : ℕ → CellInput
  /-- The final initializer reads these compacted sources and publishes their bursts. -/
  typed : TypedDirectoryInput pub compressed table count n tasks cells

private abbrev fragmentProgram : Code := .seq FragmentRows.program FragmentBucket.program
private abbrev sparseProgram : Code := .block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]

/-- The three successive native returns that comprise the actual arguments stage. -/
abbrev ArgumentVisits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  Σ first : Returns fragmentProgram pub mac s m,
  Σ second : Returns TypedTaskBuilder.program pub mac first.val.2.1 first.val.2.2,
    Returns sparseProgram pub mac second.val.2.1 second.val.2.2

/-- Every actual return splits at the emitter/bucket and typed task producer boundaries. -/
noncomputable def argumentVisitsEquiv (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    ArgumentVisits pub mac s m ≃ Returns SignedPrep.arguments pub mac s m := by
  let a := [FragmentRows.program,FragmentBucket.program]
  let b := [TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]
  exact (Equiv.sigmaCongrRight fun f : Returns fragmentProgram pub mac s m =>
    seqReturnEquiv TypedTaskBuilder.program sparseProgram pub mac f.val.2.1 f.val.2.2).trans
    ((seqReturnEquiv (.block a) (.block b) pub mac s m).trans
      (Equiv.subtypeEquivRight fun _ => (Runs.block_append_iff (a:=a) (b:=b) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).symm))

/-- Concatenation of the native events and the actual final bank and memory. -/
theorem argumentVisitsEquiv_val (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (v : ArgumentVisits pub mac s m) : (argumentVisitsEquiv pub mac s m v).val=
      (v.1.val.1++(v.2.1.val.1++v.2.2.val.1),v.2.2.val.2) := rfl

/-- The complete native argument return fits its three real loop allowances
and already pays for the private probes in its resulting call directory. -/
theorem arguments_source_charge {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (x : Returns SignedPrep.arguments pub mac s m) (fr : FragmentDirectoryInput pub m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ (b : TypedTaskBuilder.Layout), (pub 0).val=b.frame → b.Fields (readings parts.1.val.2.2) →
      b.Room (readings parts.1.val.2.2) w → ∀ src : SparseCallInput pub parts.2.1.val.2.2,
      traceCost x.val.1+privateDirectoryTicks pub x.val.2.2 ≤ fragmentDirectoryTicks fr.layout (readings m)+
        (TypedTaskBuilder.setup.slots+b.cells*(TypedTaskBuilder.body.slots+1)+2)+
        sparseCallTicks src.layout src.owned src.tasks (Frame.ofMemory pub src.compressed) x.val.2.2 src.count := by
  intro parts b fp fields room src
  have fragment := fragmentDirectory_return (fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom) parts.1.property
  have builder := bounded_cost parts.2.1.property (by decide) (TypedTaskBuilder.program_run pub mac parts.1.val.2.1
    parts.1.val.2.2 b fp fields room)
  have tail := sparse_preparedDirectory_charge src.merge src.frame src.pointer src.length src.base src.indirect src.taskRoom
    src.controlRoom src.source src.apart src.layout src.owned src.tasks src.cells src.root src.header src.loaded src.initial
    src.independent src.compressed src.image src.typed parts.2.2.property
  have same := argumentVisitsEquiv_val pub mac s m parts
  rw [show argumentVisitsEquiv pub mac s m parts=x from Equiv.apply_symm_apply ..] at same
  rw [same]
  simp only [Transmission.cost_append]
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepArguments.lean
section

/-! # Realization of the complete sparse argument builder on physical data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock CellDispatch CompactMachine DiagonalTallyCellReports

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The supplemental splice, sparse exterior construction and typed serialization
all return on their actual chronological memory images. -/
theorem sparseCall_returns {s : Bank w} {m : Memory w} (src : SparseCallInput pub m) :
    Nonempty (Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) := by
  let patched := CellPacket.Supplement.Batch.written m src.merge src.count
  obtain ⟨xs,u,first,_,_,_⟩ := CellPacket.Supplement.Batch.entry_run (pub := pub) (mac := mac) s m src.merge
    src.frame src.pointer src.length src.base src.indirect src.taskRoom src.controlRoom src.source src.apart
  obtain ⟨ys,v,mv,second,_,updated,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) u patched
    src.layout src.owned src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have equal : mv=src.compressed := funext fun i => Fin.ext (congrFun (updated.trans src.image.symm) i)
  subst mv
  obtain ⟨zs,z,last,_,_⟩ := TypedBatch.entry_run pub mac v src.compressed src.tasks src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
  exact ⟨⟨(_,_,_),first.seq (second.seq last)⟩⟩

/-- Actual fitted public inputs of the argument writers, at the post-report memory.
The first phase publishes the bucket directory. The task builder reads from its
return and writes the pure published memory used by the three final stages. -/
structure ArgumentInput (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- The real sparse rows and stable bucket on the post-report memory. -/
  fragments : FragmentDirectoryInput pub m
  /-- The native seven-word task directory and arena addresses. -/
  tasks : TypedTaskBuilder.Layout
  frame : (pub 0).val=tasks.frame
  fields : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, tasks.Fields (readings x.val.2.2)
  room : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, tasks.Room (readings x.val.2.2) w
  /-- Supplemental and compressed task inputs on the published builder memory. -/
  sparse : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, ∀ result : Memory w,
    readings result=tasks.published (readings x.val.2.2) → SparseCallInput pub result

/-- The native code, including the six sparse fragments, supplies the entire
serializer return from its actual numeric and memory conditions. -/
theorem arguments_returns {s : Bank w} {m : Memory w} (src : ArgumentInput pub mac s m) :
    Nonempty (Returns arguments pub mac s m) := by
  let fr := src.fragments
  obtain ⟨a,v,mv,ra,_,_⟩ := fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom
  let first : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m := ⟨(a,v,mv),ra⟩
  obtain ⟨b,z,mz,rb,_,im⟩ := TypedTaskBuilder.program_run pub mac v mv src.tasks src.frame (src.fields first) (src.room first)
  let second : Returns TypedTaskBuilder.program pub mac v mv := ⟨(b,z,mz),rb⟩
  obtain ⟨endRun⟩ := sparseCall_returns (s := z) (mac := mac) (src.sparse first mz im)
  exact ⟨argumentVisitsEquiv pub mac s m ⟨first,second,endRun⟩⟩

/-- On these physical allocations every report contributes exactly one preparation
return. The checked per-cell report fiber therefore needs no accepted-tail predicate. -/
noncomputable def fittedReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description)
    (fitted : ∀ rows : ReportAssignments cs, let r := assignedReportReturnEquiv seed mac d.val.2.1 rows
      ArgumentInput pub mac r.val.2.1 r.val.2.2) :
    LocalTail pub mac s m ≃ ReportAssignments cs :=
  allReportTailEquiv pub mac d seed fun rows => arguments_returns (fitted rows)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeArgumentRoster.lean
section

/-! # Dispatch owner readback on the complete native signed argument stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket.Supplement.Batch

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- All genuine returns from the three argument writers have the published packed
pointers and words at the exact memory produced by their consecutive execution. -/
theorem SparseCallInput.return_memory (src : SparseCallInput pub m)
    (r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) :
    r.val.2.2=TypedBatch.written src.compressed src.tasks src.count := by
  obtain ⟨es,t,first,_,_,_⟩ := entry_run (pub:=pub) (mac:=mac) s m src.merge src.frame src.pointer src.length src.base
    src.indirect src.taskRoom src.controlRoom src.source src.apart
  let patched := written m src.merge src.count
  obtain ⟨bs,u,mu,second,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) t patched src.layout src.owned
    src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have same : mu=src.compressed := funext fun a => Fin.ext (congrFun (effect.trans src.image.symm) a)
  subst mu
  obtain ⟨xs,v,last,_,_⟩ := TypedBatch.entry_run pub mac u src.compressed src.tasks src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
  exact (r.property.unique_of_deterministic (by decide) (first.seq (second.seq last))).2.2

/-- From the true sparse source and its actual encoded writes, the final native
typed return reads the same complete roster as the preceding patched memory. -/
theorem SparseCallInput.return_roster (src : SparseCallInput pub m) (f : Frame) (owner : ℕ → ℕ)
    (old : OwnerTable pub (written m src.merge src.count) f owner)
    (registers : ∀ i < src.layout.count, ∀ k ∈ [0,14,15], (src.owned i).Outside src.layout i (src.layout.frame+k))
    (owners : ∀ i < src.layout.count, ∀ j < f.count, (src.owned i).Outside src.layout i (f.address j))
    (r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) :
    OwnerTable pub r.val.2.2 f owner := by
  let patched := written m src.merge src.count
  have keep (a : ℕ) (clear : ∀ i < src.layout.count, (src.owned i).Outside src.layout i a) :
      src.compressed a=patched a := by
    apply Fin.ext
    change readings src.compressed a = readings patched a
    rw [src.image]
    exact SparseExterior.written_preserve src.layout src.owned (readings patched) (i:=0) (Nat.zero_le _) a
      fun i _ hi => clear i hi
  have compact : OwnerTable pub src.compressed f owner := old.kept
    (fun k hk => keep _ (src.root ▸ fun i hi => registers i hi k hk))
    (fun j hj => keep _ fun i hi => owners i hi j hj)
  rw [src.return_memory r]
  obtain ⟨frame,column⟩ := src.typed.control.survives
  rw [compact.frame] at column
  refine ⟨frame.trans compact.frame,fun i hi => ?_⟩
  change (TypedBatch.written src.compressed src.tasks src.count (f.address i)).val=_
  rw [column i hi]; exact compact.atRow i hi

/-- On an actual return of the six signed argument stages, the full native row
count, order and ownership are precisely the ones read by the real typed-task
builder. The allocator's three disjoint windows prove preservation of both the
owner and frame columns through the subsequent sparse writes. -/
theorem ownerTable_on_arguments {Site : Type} (r : Returns SignedPrep.arguments pub mac s m)
    (rows : CellControlRows.Layout) (arena : SignedTaskArena.Layout) (ctl : ℕ)
    (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac s m).symm r
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2,
    (pub 0).val=rows.frame → rows.toLayout.Fields old → rows.toLayout.Room old w →
    (∀ c < rows.cells, old (rows.sorted+rows.padded+(rows.stops+c))-old (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3)) →
    rows.frame+16 ≤ rows.sorted → rows.frame+16 ≤ rows.merged →
    rows.sorted+rows.padded ≤ rows.calls → rows.merged+rows.cells ≤ rows.calls →
    src.merge=(fun i => (produced rows old p geom extra i).cell) → src.count=rows.before old rows.cells →
    src.layout=SparseExterior.batchLayout arena rows.frame ctl src.count →
    (∀ i < src.count, (src.owned i).global < arena.fragments.cells) →
    (∀ i < src.count, (src.owned i).field.bytes.length ≤ arena.fragments.stride) →
    rows.frame+112 ≤ arena.fragments.external → rows.calls=arena.before.limit → rows.cells ≤ arena.cube.cells →
    OwnerTable pub r.val.2.2 ⟨rows.team,rows.calls,rows.cells⟩ (rows.owner old) := by
  intro parts old src fp fields room span low low' high high' merge count layout global width early calls cells
  obtain ⟨es,t,mt,builder,_,image⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2 rows.toLayout
    fp fields room
  have actual : readings parts.2.1.val.2.2=rows.toLayout.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) builder).2.2]
    exact image
  let f := Frame.mk rows.team rows.calls rows.cells
  have patched : OwnerTable pub (written parts.2.1.val.2.2 src.merge src.count) f (rows.owner old) := by
    rw [merge,count]
    exact ownerTable_supplemented rows old p geom extra fp fields room actual span ⟨low,low'⟩ ⟨high,high'⟩
  have guards := SparseExterior.frame_owners_outside arena rows.frame ctl src.count src.owned f global width early calls cells
  have result := src.return_roster f (rows.owner old) patched (by
    rw [layout]
    intro i hi k hk
    have small : k < 112 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    exact guards.1 i hi k small) (by rw [layout]; exact guards.2) parts.2.2
  have endState := congrArg (fun r : Returns SignedPrep.arguments pub mac s m => r.val.2.2)
    ((argumentVisitsEquiv pub mac s m).apply_symm_apply r)
  change parts.2.2.val.2.2=r.val.2.2 at endState
  rw [←endState]; exact result

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockNativeInput.lean
section

/-! # Registering physical source rows for the three native argument writers

The typed memory is obtained by executing the genuine sparse writer after
the supplemental stores. Its directory, span bits, and report tail therefore
have the same physical origin as the subsequent packed private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket CellPacketEncode
open CellPacket.Supplement.Batch

/-- Construct the complete private preparation input using the native word
image at the end of compression. The old geometric descriptors and original
chunks are the source fields that survive the sparse publications. -/
noncomputable def SparseCallInput.ofNative {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (controls : ℕ) (merge : ℕ → Cell) (l : SparseExterior.Layout)
    (owned : ℕ → SparseExterior.Owned) (original : ℕ → TypedBatch.Task) (D : ℕ → Directory) (priv : ℕ → ℕ)
    (external : ℕ → SparseExterior.Field) (fp : (pub 0).val=l.frame) (frame : l.frame+92 < 2^w)
    (pointer : readings m (l.frame+92)+11 < 2^w) (len : readings m (l.frame+90)=l.count)
    (base : readings m (l.frame+89)=l.tasks) (ctrl : readings m (readings m (l.frame+92)+11)=controls)
    (space : l.tasks+7*l.count ≤ 2^w) (controlSpace : controls+4*l.count ≤ 2^w)
    (source : ∀ i < l.count, Stored (merge i) l.tasks controls i m ∧ Room (merge i) w)
    (apart : ∀ i < l.count, ∀ j < i, ∀ a ∈ (merge i).sources l.tasks controls i, (merge j).Outside a)
    (header : l.control+36 < 2^w) :
    let patched := written m merge l.count
    let tasks := fun i => (owned i).typed l (original i)
    let f := Frame.ofMemory pub patched
    l.Loaded (readings patched) → (∀ i < l.count, (owned i).Initial l i patched) →
    (∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) →
    SparseExterior.Protected l owned original → readings patched (l.frame+30)=w →
    (∀ i < l.count, (original i).Stored patched l.tasks i ∧
      WordsAt (readings patched) (original i).cell.descriptorBase (descriptors (original i).cell.chunks) ∧
      ∀ c ∈ (original i).cell.chunks, c.Stored (readings patched)) →
    (∀ i < l.count, ∀ k ∈ [0,14,15,30,89,90], (owned i).Outside l i (l.frame+k)) →
    (∀ i < l.count, ∀ j < f.count, (owned i).Outside l i (f.address j)) →
    TypedBatch.Allocated w l.tasks l.count tasks →
    (∀ j < l.count, (tasks j).callRow+2 < 2^w ∧ (tasks j).cell.Room w) → TypedBatch.ControlLayout pub patched tasks l.count →
    (∀ i < f.count, readings patched (f.address i)=f.team → ∃ j < l.count, (original j).callRow=f.address i ∧
      (original j).cell.packet=Packet.bits (D i) (priv i) ∧ (owned j).field=external i) →
    (∀ j < l.count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) → SparseCallInput pub m := by
  intro patched tasks f loaded initial independent protect width prior registers owners allocation room control ordinals cap
  have produced : ∃ mt : Memory w, readings mt=SparseExterior.written l owned (readings patched) l.count := by
    obtain ⟨_,_,mt,_,_,post,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s patched l owned fp loaded frame
      header initial independent
    exact ⟨mt,post⟩
  let compressed := produced.choose
  have image : readings compressed=SparseExterior.written l owned (readings patched) l.count := produced.choose_spec
  have typed := (typedDirectory_of_sparseImage pub patched compressed l owned original D priv external fp loaded frame
    image protect width prior registers owners space allocation room control ordinals cap).1
  exact ⟨l.tasks,controls,l.count,n,merge,fp ▸ frame,fp ▸ pointer,fp ▸ len,fp ▸ base,fp ▸ ctrl,space,controlSpace,
    source,apart,l,owned,fp,header,loaded,initial,independent,compressed,image,tasks,_,typed⟩

private theorem codeWord_injective : Function.Injective RationalHitting.StackLanguage.codeWord := by
  intro a b
  induction a generalizing b with
  | nil => cases b <;> simp [RationalHitting.StackLanguage.codeWord]
  | cons x xs ih =>
    cases b with
    | nil => simp [RationalHitting.StackLanguage.codeWord]
    | cons y ys =>
      simp only [RationalHitting.StackLanguage.codeWord,List.cons.injEq,true_and]
      rintro ⟨rfl,h⟩
      exact ⟨rfl,ih h⟩

/-- The geometric and private sidecar fields determine the original packet
prefix, independently of the representation used for the exterior suffix. -/
theorem supplemented_packet {Site : Type} (l : CellPacket.Supplement.Layout) (p : Placed Site) (base : ℕ)
    (extra : List Record) :
    (CellPacket.Supplement.task l p base extra).packet =
      Packet.bits {p.directory with records:=p.rows++extra} p.privateWires := by
  have both := CellPacket.Supplement.payload_eq l p base extra
  apply codeWord_injective
  exact List.append_cancel_right both

/-- Each actual owned call word selects its unique compact task ordinal,
whose geometric prefix and sparse field correspond to that original cell. -/
theorem produced_ordinals {w : ℕ} {Site : Type} (pub : Arg → Word w) (patched : Memory w)
    (l : CellControlRows.Layout) (raw : ℕ → ℕ) (cells : ℕ → SparseExterior.Owned)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (roster : OwnerTable pub patched ⟨l.team,l.calls,l.cells⟩ (l.owner raw)) :
    let original := fun i => (produced l raw p geom extra i).typed
    let owned := fun i => cells (TypedTaskBuilder.globalCell l.toLayout raw i)
    let f := Frame.ofMemory pub patched
    ∀ i < f.count, readings patched (f.address i)=f.team →
      ∃ j < l.before raw l.cells, (original j).callRow=f.address i ∧
        (original j).cell.packet=Packet.bits (TypedTaskBuilder.augmentedInput l.toLayout raw p extra i).directory
          (TypedTaskBuilder.augmentedInput l.toLayout raw p extra i).privateWires ∧ (owned j).field=(cells i).field := by
  intro original owned f i hi assigned
  have hf : f=⟨l.team,l.calls,l.cells⟩ := roster.frame
  rw [hf] at hi assigned ⊢
  have own : l.owner raw i=l.team := (roster.atRow i hi).symm.trans assigned
  refine ⟨l.before raw i,l.before_strict raw hi own,?_⟩
  have ordinal := TypedTaskBuilder.global_at l.toLayout raw hi own
  simp only [original,owned,produced,ordinal,Owned.typed,TypedTaskBuilder.augmentedInput]
  exact ⟨by simp [TypedTaskBuilder.Layout.call,Frame.address,Nat.add_comm,Nat.mul_comm],supplemented_packet ..,True.intro⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockProducedHeader.lean
section

/-! # Control and width words retained by the actual supplemental writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellPacket.Supplement.Batch TypedTaskBuilder

variable {w : ℕ} {Site : Type} (l : CellControlRows.Layout) (raw : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (m : Memory w) (room : l.toLayout.Room raw w)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))

include room span

set_option quotPrecheck false

local notation "count" => l.before raw l.cells
local notation "owned" => produced l raw p geom extra
local notation "patched" => written m (fun j => (owned j).cell) count

/-- The native prepass and exterior encoder both load their actual public
controls and the published owned count. The occupied-count word written by
the earlier fragment emitter is outside this list of scalar inputs. -/
theorem produced_headers (a : SignedTaskArena.Layout) (fields : l.toLayout.Fields raw)
    (image : readings m=l.toLayout.published raw) (width : raw (l.frame+30)=w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (frameLow : l.frame+112 ≤ l.sorted ∧ l.frame+112 ≤ l.merged)
    (controlLo : l.frame+112 ≤ l.control) (controlHi : l.control+37 ≤ l.calls ∧ l.control+37 ≤ l.tasks)
    (ctrlSorted : l.control+37 ≤ l.sorted ∨ l.sorted+l.padded ≤ l.control)
    (ctrlMerged : l.control+37 ≤ l.merged ∨ l.merged+l.cells ≤ l.control) :
    let sl := SparseExterior.batchLayout a l.frame l.control count
    readings m (l.frame+92)=l.control ∧ readings m (l.frame+89)=sl.tasks ∧ readings m (l.frame+90)=count ∧
    readings m (l.control+11)=l.four ∧ sl.Loaded (readings patched) ∧ readings patched (l.frame+30)=w := by
  intro sl
  let patch : SignedTaskArena.SparsePatch (w:=w) Site l raw := ⟨m,p,geom,extra,room,image,span⟩
  have frameRead (j : ℕ) (hj : j<112) (ne : j≠90) : readings m (l.frame+j)=raw (l.frame+j) := by
    rw [image]; exact l.toLayout.published_field raw room ne hj
  have frameSame (j : ℕ) (hj : j<112) : readings patched (l.frame+j)=readings m (l.frame+j) :=
    patch.preserved (l.frame+j) (.inl (by omega)) (.inl (by omega))
  have ctrlRead (j : ℕ) (hj : j<37) : readings m (l.control+j)=raw (l.control+j) := by
    rw [image,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : l.control+j≠l.frame+90)]
    apply l.toLayout.image_outside raw _ le_rfl
    rintro (ha|⟨c,_,ha⟩|ha)
    · change l.tasks ≤ l.control+j ∧ _ at ha; omega
    · change l.control+j=l.calls+3*c at ha; omega
    · change l.control+j=l.frame+90 at ha; omega
  have ctrlSame (j : ℕ) (hj : j<37) : readings patched (l.control+j)=readings m (l.control+j) :=
    patch.preserved (l.control+j)
      (ctrlSorted.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
      (ctrlMerged.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
  have get (j : ℕ) (hj : j ∈ [11,17,31,32,34,35,36]) : readings patched (l.control+j)=a.controls j := by
    have lt : j<37 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
    exact (ctrlSame j lt).trans ((ctrlRead j lt).trans (controller j hj))
  obtain ⟨_,_,_,_,_,_,taskBase,pointer⟩ := fields.outer
  have ptr := (frameRead 92 (by decide) (by decide)).trans pointer
  have tab : readings m (l.frame+89)=sl.tasks := (frameRead 89 (by decide) (by decide)).trans (taskBase.trans table)
  have num : readings m (l.frame+90)=count := by rw [image]; exact Function.update_self ..
  refine ⟨ptr,tab,num,(ctrlRead 11 (by decide)).trans ((controller 11 (by decide)).trans four.symm),?_,
    (frameSame 30 (by decide)).trans ((frameRead 30 (by decide) (by decide)).trans width)⟩
  exact ⟨(frameSame 90 (by decide)).trans num,(frameSame 89 (by decide)).trans tab,(frameSame 92 (by decide)).trans ptr,
    get 17 (by decide),get 31 (by decide),get 32 (by decide),get 34 (by decide),get 35 (by decide),get 36 (by decide)⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockProducedInput.lean
section

/-! # The private preparation source of the native owned-row producer

Each compact row indexes the original host cell chosen by the native owner
scan. The real report and sidecar sections give the supplemental input,
the occupied span and tail arrays give the encoder input, and the actual
fixed arenas give the later typed and call allocations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

set_option quotPrecheck false
local notation "count" => l.before raw l.cells
local notation "src" => produced l raw p geom extra
local notation "merge" => (fun i => (src i).cell)
local notation "patched" => written m merge count
local notation "old" => (fun i => (src i).typed)
local notation "os" => (fun i => cells (globalCell l.toLayout raw i))
local notation "sl" => SparseExterior.batchLayout a l.frame l.control count
local notation "tasks" => (fun i => (os i).typed sl (old i))

/-- Register the actual native builder output on the owning team as the source for the three
argument passes. The packed extent and word inequalities concern real arrays
and live intervals. The sparse memory itself is obtained by execution. -/
noncomputable def SparseCallInput.ofOwned (fp : (pub 0).val=l.frame) (fields : l.toLayout.Fields raw)
    (room : l.toLayout.Room raw w) (image : readings m=l.toLayout.published raw)
    (word : raw (l.frame+30)=w) (header : l.control+36<2^w) (fourRoom : l.four+4*l.cells≤2^w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (callBase : l.calls=a.before.limit) (cellCount : l.cells=a.cube.cells) (reportCount : l.cells≤a.p.report.cells)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))
    (frameLow : l.frame+112≤l.sorted ∧ l.frame+112≤l.merged)
    (callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls)
    (controlLo : l.frame+112≤l.control) (controlHi : l.control+37≤l.calls ∧ l.control+37≤l.tasks)
    (ctrlSorted : l.control+37≤l.sorted ∨ l.sorted+l.padded≤l.control)
    (ctrlMerged : l.control+37≤l.merged ∨ l.merged+l.cells≤l.control)
    (early : l.frame+112≤a.fragments.external)
    (mergeFields : ∀ i < count, MergeFields (src i) l.tasks l.four i m)
    (ranges : MergeRanges src count l.tasks l.four)
    (global : ∀ c < l.cells, l.owner raw c=l.team → (cells c).global=c)
    (extent : ∀ c < l.cells, l.owner raw c=l.team → (cells c).field.bytes.length ≤ a.fragments.stride)
    (spans : ∀ c < l.cells, l.owner raw c=l.team → (cells c).first+(cells c).field.spans.length≤a.fragments.capacity)
    (tails : ∀ c < l.cells, l.owner raw c=l.team → (cells c).dense+(cells c).field.width+(cells c).field.tail.length≤a.fragments.start)
    (inputs : ∀ c < l.cells, l.owner raw c=l.team → ∀ r ∈ (cells c).field.spans, r.source+r.bits.length≤a.fragments.start)
    (intervals : ∀ i < count, (os i).Initial sl i patched)
    (chunkRegion : ∀ i < count, ∀ x, SparseExterior.TypedSources (old i) x → SparseExterior.inputRegion a count x)
    (arenas : l.toLayout.Arenas raw w tasks)
    (cap : ∀ i < count, ((tasks i).cell.burst w).length≤TeamScales.width n (1/2)) : SparseCallInput pub m := by
  have loaded := produced_headers l raw p geom extra m room span a fields image word table four controller frameLow
    controlLo controlHi ctrlSorted ctrlMerged
  have ptr := loaded.1
  have base := loaded.2.1
  have len := loaded.2.2.1
  have control := loaded.2.2.2.1
  have load := loaded.2.2.2.2.1
  have width := loaded.2.2.2.2.2
  have tableEq : (sl).tasks=l.tasks := table.symm
  have countFit : count≤l.cells := l.before_le raw l.cells
  have bounds := room.frame
  change l.frame+112 < 2^w at bounds
  have tbl := room.tasks
  change l.tasks+7*l.cells < 2^w at tbl
  have taskRoom : (sl).tasks+7*(sl).count ≤ 2^w := by change _+7*count≤_; rw [tableEq]; omega
  have selected (i : ℕ) (hi : i<count) : globalCell l.toLayout raw i<l.cells := (global_spec l.toLayout raw hi).1
  have mine (i : ℕ) (hi : i<count) : l.owner raw (globalCell l.toLayout raw i)=l.team := (global_spec l.toLayout raw hi).2.1
  have numbers (i : ℕ) (hi : i<count) : (os i).global=globalCell l.toLayout raw i := global _ (selected i hi) (mine i hi)
  have ids (i : ℕ) (hi : i<count) : (os i).global<a.fragments.cells := by
    rw [numbers i hi]; change _<a.cube.cells; exact cellCount ▸ selected i hi
  have lengths (i : ℕ) (hi : i<count) := extent _ (selected i hi) (mine i hi)
  have independent := SparseExterior.batch_independent a l.frame l.control count os (countFit.trans reportCount) ids
    (fun i hi => spans _ (selected i hi) (mine i hi)) lengths (fun i hi => tails _ (selected i hi) (mine i hi)) (fun i hi => inputs _ (selected i hi) (mine i hi))
  have distinct : Function.Injective (fun i : Fin count => (os i.val).global) := by
    apply StrictMono.injective
    intro i j lt
    change (os i.val).global<(os j.val).global
    rw [numbers _ i.isLt,numbers _ j.isLt]
    exact global_strict l.toLayout raw lt j.isLt
  have protect := SparseExterior.protected_from_arena a l.frame l.control count os old ids lengths distinct chunkRegion
  have roster := ownerTable_supplemented l raw p geom extra fp fields room image span
    (show l.frame+16≤l.sorted ∧ l.frame+16≤l.merged by omega) callsHigh
  have callPtr : (Frame.ofMemory pub patched).base=a.before.limit := (congrArg Frame.base roster.frame).trans callBase
  have total : (Frame.ofMemory pub patched).count≤a.cube.cells := (congrArg Frame.count roster.frame).le.trans cellCount.le
  have held := SparseExterior.frame_owners_outside a l.frame l.control count os
    (Frame.ofMemory pub patched) ids lengths early callPtr total
  have frameKept := held.1
  have ownerKept := held.2
  have allocation := TypedTaskBuilder.allocated l.toLayout raw room arenas
  have fits (i : ℕ) (hi : i<count) : (tasks i).callRow+2<2^w ∧ (tasks i).cell.Room w := by
    have addr := (arenas.starts i hi).1
    have hc := selected i hi
    have high := room.calls
    change l.calls+3*l.cells<2^w at high
    exact ⟨by rw [addr]; change l.calls+3*(globalCell l.toLayout raw i)+2<_; omega,
      TypedTaskBuilder.task_room l.toLayout raw room arenas hi⟩
  have controls := TypedTaskBuilder.control l.toLayout raw room arenas fp roster.frame
  let logical := TypedTaskBuilder.augmentedInput l.toLayout raw p extra
  apply SparseCallInput.ofNative (n:=n) pub mac s m l.four merge sl os old (fun i => (logical i).directory)
    (fun i => (logical i).privateWires) (fun i => (cells i).field) fp (by change l.frame+92<_; omega)
    (by change readings m (l.frame+92)+11<_; rw [ptr]; omega) len base
    (by change readings m (readings m (l.frame+92)+11)=_; rw [ptr]; exact control) taskRoom
    (by change l.four+4*count≤_; omega)
  · rw [tableEq]; exact fun i hi => ⟨(mergeFields i hi).scalar,(mergeFields i hi).room⟩
  · rw [tableEq]; exact ranges.scanReads
  · exact header
  · exact load
  · exact intervals
  · exact independent
  · exact protect
  · exact width
  · rw [tableEq]; exact ranges.sources m mergeFields
  · intro i hi k hk
    have small : k<112 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    exact frameKept i hi k small
  · exact ownerKept
  · rw [tableEq]; exact allocation
  · exact fits
  · exact controls
  · exact produced_ordinals pub patched l raw cells p geom extra roster
  · exact cap

/-- A full array of bounded sparse sources can also be used by the owned scan. -/
noncomputable def SparseCallInput.ofProduced (fp : (pub 0).val=l.frame) (fields : l.toLayout.Fields raw)
    (room : l.toLayout.Room raw w) (image : readings m=l.toLayout.published raw)
    (word : raw (l.frame+30)=w) (header : l.control+36<2^w) (fourRoom : l.four+4*l.cells≤2^w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (callBase : l.calls=a.before.limit) (cellCount : l.cells=a.cube.cells) (reportCount : l.cells≤a.p.report.cells)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))
    (frameLow : l.frame+112≤l.sorted ∧ l.frame+112≤l.merged)
    (callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls)
    (controlLo : l.frame+112≤l.control) (controlHi : l.control+37≤l.calls ∧ l.control+37≤l.tasks)
    (ctrlSorted : l.control+37≤l.sorted ∨ l.sorted+l.padded≤l.control)
    (ctrlMerged : l.control+37≤l.merged ∨ l.merged+l.cells≤l.control)
    (early : l.frame+112≤a.fragments.external)
    (mergeFields : ∀ i < count, MergeFields (src i) l.tasks l.four i m)
    (ranges : MergeRanges src count l.tasks l.four)
    (global : ∀ c < l.cells, (cells c).global=c)
    (extent : ∀ c < l.cells, (cells c).field.bytes.length ≤ a.fragments.stride)
    (spans : ∀ c < l.cells, (cells c).first+(cells c).field.spans.length≤a.fragments.capacity)
    (tails : ∀ c < l.cells, (cells c).dense+(cells c).field.width+(cells c).field.tail.length≤a.fragments.start)
    (inputs : ∀ c < l.cells, ∀ r ∈ (cells c).field.spans, r.source+r.bits.length≤a.fragments.start)
    (intervals : ∀ i < count, (os i).Initial sl i patched)
    (chunkRegion : ∀ i < count, ∀ x, SparseExterior.TypedSources (old i) x → SparseExterior.inputRegion a count x)
    (arenas : l.toLayout.Arenas raw w tasks)
    (cap : ∀ i < count, ((tasks i).cell.burst w).length≤TeamScales.width n (1/2)) : SparseCallInput pub m :=
  SparseCallInput.ofOwned pub mac s m a l raw p geom extra cells fp fields room image word header fourRoom table four
    callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted ctrlMerged early
    mergeFields ranges (fun c hc _ => global c hc) (fun c hc _ => extent c hc) (fun c hc _ => spans c hc)
    (fun c hc _ => tails c hc) (fun c hc _ => inputs c hc) intervals chunkRegion arenas cap

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentDirectoryInputArena.lean
section

/-! # The schedule clock's fragment inputs at the actual signed-arena addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

variable {w u v k ctl : ℕ} (pub : Arg → Word w) (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem

/-- Construct the argument stage's real fragment input from its post-report RAM.
The emitter's three scans determine the occupied row count. Its count store and
the signed arena's preserved scalar controls supply the bucketer's header. -/
noncomputable def FragmentDirectoryInput.ofArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (low : head+112 ≤ ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count = a.cube.cables) (raw : mem (head+9) ≤ a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w) :
    FragmentDirectoryInput pub m := by
  let info := FragmentArena.bucket_after_emitter a mem ptr words low below cables raw high
  refine ⟨f,a.fragments.bucket ((f).stream mem).length,ctl,rfl,fit,?_,rfl,cellCount.symm,
    info.1,info.2.1,info.2.2.1,info.2.2.2⟩
  change a.fragments.quads = mem (mem (head+92)+28)
  rw [ptr]
  exact (words ⟨28,by decide⟩).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

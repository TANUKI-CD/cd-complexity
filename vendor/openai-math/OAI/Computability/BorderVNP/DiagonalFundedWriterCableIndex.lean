-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory
import OAI.Computability.BorderVNP.PackedHistoryChosenProjectedReserved
import OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.FragmentRows
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalReportOrder
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport

-- OAI/Computability/BorderVNP/PackedHistoryProfileWithin.lean
section

/-! # Ordinary events and field weight of the native history prefix

The pin chooser consumes one private bit at a branch. Its two arms and the public
history interpreter use ordinary memory accesses. This controls individual events
as well as the accumulated time and applies to every return of the prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem ordinary_choices {S : Type*} (i : Instr w S) {p bs vs z sign}
    (action : i.action = some (.ordinary p)) (step : i.advance bs vs = some (z,sign)) :
    bs.length ≤ 1 := by
  rcases bs with _ | ⟨b,_ | ⟨b',bs⟩⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · cases i <;> first | contradiction | simp_all [Instr.action]

private theorem positive_events {c : Code} {s m es z mz} (r : Runs pub mac c s m es z mz)
    (positive : c.positive = true) :
    ∀ e ∈ es, (∃ probe, e.action = .ordinary probe) ∧ e.choices.length ≤ 1 := by
  induction r with
  | @atom c s m a t sign bits hc ha hs =>
    have det : c.deterministic = true := by
      cases c <;> first | rfl | contradiction
    let atom := Runs.atom hc ha hs
    intro e he
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨probe,hp⟩ := FiniteDiagonal.ordinary_of_deterministic atom det _ (List.mem_singleton_self _)
    change a = .ordinary probe at hp
    exact ⟨⟨probe,hp⟩,ordinary_choices _ (ha.trans (congrArg some hp)) hs⟩
  | seq _ _ ih ih' =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp positive
    exact fun e he => (List.mem_append.mp he).elim (ih ha e) (ih' hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp positive
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨none,rfl⟩,by first | exact Nat.zero_le _ | exact le_rfl⟩
    · exact ih (by split <;> assumption) e he
  | whileDone =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨none,rfl⟩,Nat.zero_le _⟩
  | whileStep _ _ _ ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨none,rfl⟩,Nat.zero_le _⟩
    · exact (List.mem_append.mp he).elim (ih positive e) (ih' positive e)

set_option maxRecDepth 4000 in
/-- Every returning pin and profile trace has ordinary one-tick positive events
and at most one private choice at each event. -/
theorem pinGeometry_trace {s m es z mz} (r : Runs pub mac pinGeometry s m es z mz) :
    traceCost es = es.length ∧ ∀ e ∈ es, (∃ probe, e.action = .ordinary probe) ∧
      e.action.extra = 0 ∧ e.choices.length ≤ 1 ∧ e.sign = .plus := by
  have good : pinGeometry.positive = true := by decide
  refine ⟨(DiagonalResidueRAM.plain_return pinGeometry (by decide) r).1,?_⟩
  intro e he
  obtain ⟨⟨pr,hp⟩,bit⟩ := positive_events r good e he
  exact ⟨⟨pr,hp⟩,by simp [hp,TeamTranscript.Action.extra],bit,r.positive good e he⟩

/-- The measured trace charge suffices for the native path's tick, burst and private
clock guards. -/
theorem pinGeometry_within {s m es z mz t} (r : Runs pub mac pinGeometry s m es z mz)
    (cost : traceCost es ≤ t) : Within t 0 1 es :=
  ⟨cost,fun e he => ((pinGeometry_trace r).2 e he).2.1.le,
    fun e he => ((pinGeometry_trace r).2 e he).2.2.1⟩

/-- At the actual processor entry the profile prefix has field weight one, for every
field and every library of private return functions. -/
theorem pinGeometry_pathProduct {Q Γ : Type} {F : Type*} [Field F] {m g : ℕ}
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    {s mem es z mz} (r : Runs pub (TeamSiteEvents.macros lib fuel) pinGeometry s mem es z mz) :
    FieldProcessor.pathProduct pinGeometry.program pub lib ret fuel ⟨0,s⟩ es = 1 :=
  FiniteDiagonal.pathProduct_ordinary_positive _ _ _ _ _ _ _ (execute_spec r.execute).1
    (fun e he => ((pinGeometry_trace r).2 e he).1)
    (fun e he => ((pinGeometry_trace r).2 e he).2.2.2)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfileContinuation.lean
section

/-! # Field-valued continuations after the accepted physical profile

The finite positive branch first prepares pins and reconstructs geometry, then executes
private placement and the rest of the actual program. Every charged native path has one
such chronological decomposition. Its field weight is the continuation's field product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction PackedHistoryCircuit GeometryAdvice
open FiniteEvaluator (weight weight_seq positive_weightedBodyEquiv)
open private seq_assoc from OAI.Computability.BorderVNP.GeometryAdvicePrepare

/-- The first two commands of the finite positive body in the order actually assembled. -/
def placedBody (placement rest : Code) : Code := .seq preparePins (.seq (.seq reconstruct placement) rest)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

theorem placedBody_split (placement rest : Code) {s m es z mz} :
    Runs pub mac (placedBody placement rest) s m es z mz ↔
      Runs pub mac (.seq pinGeometry (.seq placement rest)) s m es z mz := by
  have shift {t mt fs} : Runs pub mac (.seq (.seq reconstruct placement) rest) t mt fs z mz ↔
      Runs pub mac (.seq reconstruct (.seq placement rest)) t mt fs z mz := seq_assoc.symm
  change Runs _ _ (.seq preparePins (.seq (.seq reconstruct placement) rest)) _ _ _ _ _ ↔
    Runs _ _ (.seq (.seq preparePins reconstruct) (.seq placement rest)) _ _ _ _ _
  rw [← seq_assoc]
  simp only [Runs.seq_iff (a := preparePins),shift]

variable {Q Γ : Type} {F : Type*} [Field F] {m g : ℕ}
variable (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
local notation "macros" => TeamSiteEvents.macros lib fuel

/-- The physical fresh guess and all gates have field weight one. Reassociation of the
opcode fragments preserves every private return identifier of the remaining computation. -/
theorem placedBody_weight (placement rest : Code) {s mem gs t mt fs z mz}
    (front : Runs pub macros pinGeometry s mem gs t mt) (tail : Runs pub macros (.seq placement rest) t mt fs z mz) :
    weight pub lib ret fuel (placedBody placement rest) s (gs++fs) = weight pub lib ret fuel (.seq placement rest) t fs := by
  obtain ⟨a,ma,p,h,hg,pins,geometry⟩ := Runs.seq_iff.mp front
  obtain ⟨b,mb,c,r,hf,place,remaining⟩ := Runs.seq_iff.mp tail
  have neutral := pinGeometry_pathProduct lib ret fuel front
  change weight pub lib ret fuel (.seq preparePins reconstruct) s gs = 1 at neutral
  rw [hg,weight_seq pub lib ret fuel pins geometry] at neutral
  rw [hg,hf,show (p++h)++(c++r) = p++((h++c)++r) by simp [List.append_assoc],placedBody,
    weight_seq pub lib ret fuel pins ((geometry.seq place).seq remaining),weight_seq pub lib ret fuel (geometry.seq place) remaining,
    weight_seq pub lib ret fuel geometry place,weight_seq pub lib ret fuel place remaining]
  rw [mul_assoc,← mul_assoc,neutral,one_mul]

variable {k o : ℕ} {bank : Bank w} {orig : Memory w}

/-- Dependent local histories after one actual substituted pin choice. -/
abbrev TailChoices (body tail : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (E : (Fin k → Bool) ≃ Returns body pub mac bank mem) :=
  Σ q : Fin k → Bool, Returns tail pub mac (E q).val.2.1 (E q).val.2.2

/-- After the true wide boot and positive broadcast copy, accepted physical paths are
indexed by the checked profile's exact fresh choices and by genuine remaining field
histories on its returned memory. A malformed profile has no such path. All cutoffs
refer to the chronological events, including every private callback's actual tape. -/
theorem positive_profile_fibers {L : RoutingISA.Pins.Layout} (fields : RoutingISA.Pins.ProcessorFields L)
    (f : BroadcastFrame) (placement rest : Code) {start post after hs ready saved} (bank : Bank w)
    (boot : Runs pub macros wideStartup bank (processorMemory fields w) start post after)
    (copy : Runs pub macros readBroadcast post after hs ready saved) (stable : f.Stable (readings ready))
    (mode : (saved f.dst).val ≠ 0) (falls : (placedBody placement rest).withoutAccept = true)
    (ticks burst clock : ℕ) (fits : start.length+hs.length+2 ≤ ticks)
    (ok : Prop) (pinTicks dest : ℕ) (words : Fin o → ℕ) {resident : (Fin k → Bool) → Memory w → Prop}
    (checked : ProfilePaths pinGeometry k pub macros (Function.update ready 10 (saved f.dst)) saved ok pinTicks dest words resident) :
    let whole := placedBody placement rest
    let tail := Code.seq placement rest
    let inBank := Function.update ready 10 (saved f.dst)
    let M := processorMachine (dispatchTable wideStartup whole) pub macros bank fields
    let remaining := ticks-(start.length+hs.length+2)
    (Nonempty (NativePath M ticks burst clock) → ok) ∧
    (ok → ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub macros inBank saved,
      (∀ q, (E q).val.1.flatMap TeamRAM.Event.choices = List.ofFn q ∧ Within pinTicks 0 1 (E q).val.1 ∧
        resident q (E q).val.2.2 ∧ ∀ i, readings (E q).val.2.2 (dest+i.val) = words i) ∧
      ∃ R : {z : TailChoices pinGeometry tail pub macros inBank saved E //
          Within remaining burst clock ((E z.1).val.1++z.2.val.1)} ≃ NativePath M ticks burst clock,
      ∀ z, (R z).val = dispatchPrefix f saved start hs ++ ((E z.val.1).val.1++z.val.2.val.1) ∧
        weight pub lib ret fuel (dispatchTable wideStartup whole) bank (R z).val =
          weight pub lib ret fuel tail (E z.val.1).val.2.1 z.val.2.val.1) := by
  intro whole tail inBank M remaining
  obtain ⟨wrap,wrapped⟩ := positive_weightedBodyEquiv pub lib ret fuel whole fields f bank boot copy stable mode falls ticks burst clock fits
  let asBody : Returns (.seq pinGeometry tail) pub macros inBank saved ≃ Returns whole pub macros inBank saved :=
    Equiv.subtypeEquivRight (fun _ => (placedBody_split placement rest).symm)
  let join := seqReturnEquiv pinGeometry tail pub macros inBank saved
  constructor
  · rintro ⟨y⟩
    exact checked.passes.mp ⟨(join.symm (asBody.symm (wrap.symm y).val)).1⟩
  · intro valid
    obtain ⟨E,effects⟩ := checked.outputs valid
    let choice := Equiv.sigmaCongrLeft (β := fun v : Returns pinGeometry pub macros inBank saved =>
      Returns tail pub macros v.val.2.1 v.val.2.2) E
    let run := (choice.trans join).trans asBody
    let limited := run.subtypeEquiv (p := fun z => Within remaining burst clock ((E z.1).val.1++z.2.val.1))
      (q := fun z => Within remaining burst clock z.val.1) (fun _ => Iff.rfl)
    refine ⟨E,fun q => ⟨(effects q).1,pinGeometry_within (E q).property (effects q).2.1,
      checked.memory (E q) q (effects q).1,(effects q).2.2.2⟩,limited.trans wrap,fun z => ?_⟩
    have hw := wrapped (limited z)
    exact ⟨hw.1,hw.2.trans (placedBody_weight lib ret fuel placement rest (E z.val.1).property z.val.2.property)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorProgram.lean
section

/-! # The closed word-RAM evaluator for the finite-field diagonal

The positive branch reconstructs the packed field network and checks the
physical cube declaration, routed bits and host work. Its owned-cell calls
return the signed validator factors and finite-field count products. Each
owned cube vertex contributes the scalar encoded by its selected entry.
The unit branch and the finite 81-word initialization use the same program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- The real task builder and supplemental typed-geometry writer follow
the finite bit-major report guesser. Empty supplement rows carry the
original stored field-ID count operands. -/
def prepareTasks : Code := .block [
  prepareReports, TypedTaskBuilder.program, CellPacket.Supplement.Batch.entry]

/-- The chronological private field output phase at the supplied prepared memory. -/
def privateReturns : Code := .seq Cells.code CubePacket.code

/-- The continuation at the end of the decoded profile and private-site placement. -/
noncomputable def afterPlacement (table : TableEntry n b h K s → F) : Code := .seq
  (.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route])
  (.seq (openCells table) (.seq prepareTasks privateReturns))

/-- The positive field branch with its real pin, epoch, route, owned table
and cube calls. The true cube table is the only input to this fixed code. -/
noncomputable def positive (table : TableEntry n b h K s → F) : Code :=
  .seq preparePins (.seq Evaluator.epochPlacement (afterPlacement table))

/-- Install the finite literal and extended frame, check the copied
physical broadcast, then dispatch to the actual unit or field evaluator. -/
noncomputable def program (table : TableEntry n b h K s → F) : Code :=
  FiniteDiagonal.dispatchTable FiniteDiagonal.wideStartup (positive table)

/-- The wide-startup profile correspondence applies at the true assembled
positive branch, with exactly its physical suffix. -/
theorem positive_eq_placed (table : TableEntry n b h K s → F) :
    positive table = FiniteDiagonal.placedBody PrivatePlacement.program (afterPlacement table) := rfl

private theorem routing_returns (n K h : ℕ) :
    (Code.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route]).withoutAccept = true := by
  have ok := publicPhase_returns n K h
  simpa only [publicPhase,Code.block,Code.withoutAccept,show preparePins.withoutAccept=true by decide,
    show Evaluator.epochPlacement.withoutAccept=true by decide,Bool.true_and] using ok

/-- All positive instructions fall through to the unique final accept. -/
theorem positive_returns (table : TableEntry n b h K s → F) : (positive table).withoutAccept = true := by
  have rt := routing_returns n K h
  simp only [positive,afterPlacement,Code.withoutAccept,rt,openCells_returns,
    show preparePins.withoutAccept=true by decide,show Evaluator.epochPlacement.withoutAccept=true by decide,
    show prepareTasks.withoutAccept=true by decide,show privateReturns.withoutAccept=true by decide,Bool.and_self]

/-- At the fetched native table, acceptance is exactly a genuine execution
of the complete concrete evaluator with its precise consumed choice tape. -/
theorem program_execute_iff (table : TableEntry n b h K s → F) {w : ℕ}
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((program table).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (program table) bank m es t mt) ∧ es.map TeamRAM.Event.choices = bits :=
  Code.execute_iff_runs (FiniteDiagonal.dispatchTable_withoutAccept
    (by decide : FiniteDiagonal.wideStartup.withoutAccept = true) (positive_returns table))

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSparseProgram.lean
section

/-! # Closed finite-field evaluator with the real sparse exterior encoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- The finite count guesser writes the real uncompressed chronological
report tail. Fragment collection and bucketing preserve occupied intervals.
After the typed task and supplemental geometry are installed, the sparse
encoder appends those true report bits to the compressed prefix and writes
the physical byte address and length consumed by slot zero. -/
def prepareSparseTasks : Code := .block [prepareReports,FragmentRows.program,FragmentBucket.program,
  TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare]

/-- The public task preparation matching the physical private decoder.
The sparse driver and every public instruction are fixed independently
of the site-dependent interval list. -/
def prepareTasksFor : Cells.Codec → Code
  | .dense => prepareTasks
  | .sparse _ => prepareSparseTasks

/-- True continuation after publication of the seven-word demands. -/
noncomputable def afterPublicationFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code := .seq
  (.seq (Evaluator.scheduleGroups n (selectorWidth n K h)) Evaluator.route)
  (.seq (openCells table) (.seq (prepareTasksFor codec) privateReturns))

/-- True continuation after the private history programs are placed. -/
noncomputable def afterPlacementFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code := .seq
  (.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route])
  (.seq (openCells table) (.seq (prepareTasksFor codec) privateReturns))

/-- Positive branch on the physically matched exterior encoding. -/
noncomputable def positiveFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code :=
  .seq preparePins (.seq Evaluator.epochPlacement (afterPlacementFor table codec))

/-- Concrete finite program, including its actual wide startup, branch
dispatch, native fragment producer, sparse packet encoder and field calls. -/
noncomputable def programFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code :=
  FiniteDiagonal.dispatchTable FiniteDiagonal.wideStartup (positiveFor table codec)

/-- The one sparse physical evaluator for all authentic interval data. -/
noncomputable def sparseProgram (table : TableEntry n b h K s → F) : Code :=
  programFor table (.sparse fun _ => ⟨0,[],[]⟩)

/-- Sparse metadata are used by the word-correctness proof only; the
assembled native code is identical for every legal private payload. -/
theorem sparseProgram_eq (table : TableEntry n b h K s → F) (fields : ℕ → SparseExterior.Field) :
    programFor table (.sparse fields) = sparseProgram table := rfl

/-- Every positive instruction of the real sparse program returns to the
common dispatcher. -/
theorem positiveFor_returns (table : TableEntry n b h K s → F) (codec : Cells.Codec) :
    (positiveFor table codec).withoutAccept = true := by
  cases codec with
  | dense => exact positive_returns table
  | sparse fields =>
    have sparse : prepareSparseTasks.withoutAccept = true := by decide
    have dense : prepareTasks.withoutAccept = true := by decide
    simpa only [positiveFor,afterPlacementFor,prepareTasksFor,positive,afterPlacement,Code.withoutAccept,sparse,dense]
      using positive_returns table

/-- Actual chronological execution on this table uses exactly the events
and choice blocks of its corresponding positive or unit branch. -/
theorem programFor_execute_iff (table : TableEntry n b h K s → F) (codec : Cells.Codec) {w : ℕ}
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((programFor table codec).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (programFor table codec) bank m es t mt) ∧ es.map TeamRAM.Event.choices=bits :=
  Code.execute_iff_runs (FiniteDiagonal.dispatchTable_withoutAccept
    (by decide : FiniteDiagonal.wideStartup.withoutAccept=true) (positiveFor_returns table codec))

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorProgramNative.lean
section

/-! # Bounded native paths of the closed positive field evaluator

The preparatory paths run the actual pin, profile, layout, transmission, host
and report code. After each of those paths, the signed validator, scalar
readback and cube calls use the resulting shared memory and remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open BorderVNP.Cube BorderVNP.Cube.Tally
open scoped BigOperators Classical

variable {dim b h K d w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry dim b h K d → F)

/-- Source stages before the final typed task builder in the actual positive table. -/
noncomputable def preparationStages : List Code :=
  [preparePins, Evaluator.epochPlacement,
    .block [Packing.Directory.ISA.program,Evaluator.scheduleGroups dim (selectorWidth dim K h),Evaluator.route], openCells table]

/-- The exact preparatory source instructions up to the first cell call. -/
noncomputable def preparation : Code := (preparationStages table).foldr Code.seq prepareTasks

variable (pub : Arg → Word w) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
variable (N : ℕ) (bank : Bank w) {pre hs : List (TeamRAM.Event w)} {post loaded : Bank w} {after mb : Memory w}
local notation "cfuel" => CompactMachine.nativeClock N
local notation "clib" => Cells.library F
local notation "cret" => Cells.terminals F
local notation "mac" => TeamSiteEvents.macros (w := w) clib cfuel

variable (startup : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) wideStartup bank (Evaluator.processorMemory fields w) pre post after)
variable (header : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) readBroadcast post after hs loaded mb)
variable (stable : f.Stable (readings loaded)) (high : (mb f.dst).val ≠ 0)
variable (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks)
local notation "startBank" => Function.update loaded 10 (mb f.dst)
local notation "remaining" => ticks-(pre.length+hs.length+2)
local notation "M" => Evaluator.processorMachine (program table) pub mac bank fields
local notation "Prefix" => Evaluator.BoundedReturns (preparation table) pub mac startBank mb remaining burst clock

include startup header stable high fit

/-- Each genuine bounded path of the closed positive-tag program corresponds to
one original preparation path and one original return of its field routines.
The emitted path retains the exact chronological tape and the product of the
two real field weights, including signed and field zero. -/
theorem program_positiveEquiv :
    ∃ E : (Σ x : Prefix, Evaluator.BoundedReturns privateReturns pub mac x.val.val.2.1 x.val.val.2.2
        (remaining-traceCost x.val.val.1) burst clock) ≃ NativePath M ticks burst clock, ∀ p,
      (E p).val = Evaluator.dispatchPrefix f mb pre hs ++ (p.1.val.val.1++p.2.val.val.1) ∧
      weight pub clib cret cfuel (program table) bank (E p).val =
        weight pub clib cret cfuel (preparation table) startBank p.1.val.val.1 *
          weight pub clib cret cfuel privateReturns p.1.val.val.2.1 p.2.val.val.1 := by
  obtain ⟨whole,hw⟩ := positive_weightedBodyEquiv pub clib cret cfuel (positive table) fields f bank
    startup header stable high (positive_returns table) ticks burst clock fit
  let join := chargedSeqEquiv pub (preparation table) privateReturns startBank mb remaining burst clock mac
  let bracket := reassociateEquiv pub mac (preparationStages table) prepareTasks privateReturns startBank mb remaining burst clock
  let internal := join.trans bracket.symm
  refine ⟨internal.trans whole,?_⟩
  rintro ⟨x,y⟩
  let path := internal ⟨x,y⟩
  have both := hw path
  refine ⟨both.1,both.2.trans ?_⟩
  exact (reassociate_weight pub clib cret cfuel (preparationStages table) prepareTasks privateReturns path.val.property).trans
    (weight_seq pub clib cret cfuel x.val.property y.val.property)

/-- The actual closed program on its positive physical tag. For every original
preparation path the cube operands reside in protected ranges at its exit,
and the evaluator preserves them across the sparse validator and report calls.
The final factor uses the very same cube table embedded in the code. -/
theorem program_positive_prepared (wide : 2*Fintype.card F<w) (privateFit : 2*Fintype.card F<cfuel)
    (oneWord : 1≤TeamScales.width N (1/2)) (words : TeamScales.width N (1/2) ≤ burst) (choices : N^25 ≤ clock) :
    letI := Fintype.ofFinite Prefix
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    ∀ (X : Prefix → Cells.Inputs F) (Y : Prefix → CubePacket.Inputs dim b h K d F),
      (∀ x : Prefix, let mem := x.val.val.2.2
        Cells.Prepared (X x) pub mem N ∧ CubePacket.Prepared (Y x) pub mem ∧
          CubePacket.Sources (Y x) (X x).layout ∧ (Y x).entry = table ∧
          (X x).validatorCost pub mem+(X x).scalarCost+(Y x).cost ≤ remaining-traceCost x.val.val.1) →
      (∑ p : NativePath M ticks burst clock, weight pub clib cret cfuel (program table) bank p.val) =
        ∑ x : Prefix, let mem := x.val.val.2.2
          let localFrame := CellDispatch.Frame.ofMemory pub mem
          weight pub clib cret cfuel (preparation table) startBank x.val.val.1 *
            (((((localFrame.ownedRows mem 0 localFrame.count).map (fun i => ((X x).cells i).weight)).prod : ℤ) : F) *
              (X x).outputs.prod * ∏ i, table (((Y x).visits i).entry (Y x).demand)) := by
  intro X Y prepared
  apply (positive_native_sum pub clib cret cfuel (positive table) fields f bank startup header stable high
    (positive_returns table) ticks burst clock fit).trans
  apply (reassociate_boundedWeight pub clib cret cfuel (preparationStages table) prepareTasks privateReturns startBank mb remaining burst clock).trans
  apply (boundedWeight_seq pub clib (preparation table) privateReturns startBank mb remaining burst clock cret cfuel).trans
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨cells,cube,ranges,deck,time⟩ := prepared x
  have afterCalls := CubePacket.Prepared.post (X x) cells (Y x) cube ranges
  have suffix := CellsCube.bounded_prepared (X x) (Y x) pub x.val.val.2.1 x.val.val.2.2 N _ _ _ cells afterCalls
    wide privateFit oneWord time words choices
  apply congrArg (weight pub clib cret cfuel (preparation table) startBank x.val.val.1 * ·)
  simpa only [privateReturns,CellsCube.code,CubePacket.Inputs.scalar,deck] using suffix

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorTaskCubeRun.lean
section

/-! # Native task preparation retains the owned cube lookup

The finite report choices write their real bit banks. The ordinary task builder
reads that output, and the supplemental prepass uses the resulting descriptors.
Their joined trace consumes precisely the report choices and retains the field
cube data needed by the final private-return phase.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement DiagonalResidueRAM

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell)
variable (count controls : ℕ)

/-- Real pointers, typed descriptor words and patch separations at the last
stage of task preparation. -/
structure Launch (pub : Arg → Word w) (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell)
    (count controls : ℕ) (m : Memory w) : Prop where
  pointer : readings m ((pub 0).val+92)+11 < 2^w
  len : readings m ((pub 0).val+90)=count
  base : readings m ((pub 0).val+89)=tasks.tasks
  control : readings m (readings m ((pub 0).val+92)+11)=controls
  taskRoom : tasks.tasks+7*count ≤ 2^w
  controlRoom : controls+4*count ≤ 2^w
  stored : ∀ i<count, Batch.Stored (supp i) tasks.tasks controls i m ∧ Batch.Room (supp i) w
  apart : ∀ j<count, ∀ k<j, ∀ a ∈ (supp j).sources tasks.tasks controls j, (supp k).Outside a

/-- Starting with actual report headers and true sorted task operands, the three
stages have a unique run for the supplied guess string. Its actual splice
input contains the published tasks on the original report image. The final RAM retains
the full cube operands at the original addresses. -/
theorem run_image {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
    (bank : Bank w) (m : Memory w) (original : CubePacket.Prepared Y pub m)
    (ptr : (pub 0).val=reports.frame) (seed : reports.Seed rows.length (readings m))
    (frame : reports.frame+92 < 2^w) (control : reports.control+27 < 2^w) (headers : reports.headers+6*rows.length < 2^w)
    (inputs : Reports.Inputs reports w rows reports.headers (readings m))
    (fields : tasks.Fields (Reports.image reports rows (readings m)))
    (room : tasks.Room (Reports.image reports rows (readings m)) w)
    (launch : ∀ mt : Memory w, readings mt=tasks.published (Reports.image reports rows (readings m)) →
      Launch pub tasks supp count controls mt) :
    ∃ es t mt, Runs pub mac prepareTasks bank m es t mt ∧
      es.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits ∧
      traceCost es ≤ Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
        tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count ∧
      CubePacket.Prepared Y pub mt ∧
      (∃ two : Memory w, readings two=tasks.published (Reports.image reports rows (readings m)) ∧
        mt=Batch.written two supp count) ∧
      ∀ fs u mu, Runs pub mac prepareTasks bank m fs u mu → fs.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits →
        fs=es ∧ u=t ∧ mu=mt := by
  obtain ⟨as,z,one,first,trace,cost₁,writes⟩ := Reports.prepare_run pub mac bank m reports rows ptr seed frame control headers inputs
  obtain ⟨bs,v,two,second,published,cost₂,clean₂,_⟩ := TypedTaskBuilder.native_program pub mac z one tasks placed.frame.symm
    (writes ▸ fields) (writes ▸ room)
  obtain ⟨hp,hn,hb,hc,ht,hr,stored,apart⟩ := launch two (published.trans (congrArg tasks.published writes))
  obtain ⟨cs,t,third,cost₃,clean₃,_⟩ := Batch.entry_run (pub := pub) (mac := mac) v two supp (ptr ▸ frame)
    hp hn hb hc ht hr stored apart
  have native : Runs pub mac prepareTasks bank m (as++(bs++cs)) t (Batch.written two supp count) := first.seq (second.seq third)
  have choices : (as++(bs++cs)).flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits := by
    rw [List.flatMap_append,List.flatMap_append,trace.2.1,
      List.flatMap_eq_nil_iff.mpr (fun e h => (clean₂ e h).1),List.flatMap_eq_nil_iff.mpr (fun e h => (clean₃ e h).1)]
    simp
  refine ⟨_,_,_,native,choices,?_,prepared pub Y placed original writes published,⟨two,published.trans (congrArg tasks.published writes),rfl⟩,?_⟩
  · rw [show traceCost (as++(bs++cs))=traceCost as+traceCost (bs++cs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (bs++cs)=traceCost bs+traceCost cs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro fs u mu other same
    exact unique_returns (c:=prepareTasks) (prepareTasks.program_tag_native (by decide)) other native (tail:=[]) (tail':=[]) (by simpa using same.trans choices.symm)

/-- Starting with actual report headers and true sorted task operands, the three
stages have a unique run for the supplied guess string. The final RAM retains
the full cube operands at the original addresses. -/
theorem run {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
    (bank : Bank w) (m : Memory w) (original : CubePacket.Prepared Y pub m)
    (ptr : (pub 0).val=reports.frame) (seed : reports.Seed rows.length (readings m))
    (frame : reports.frame+92 < 2^w) (control : reports.control+27 < 2^w) (headers : reports.headers+6*rows.length < 2^w)
    (inputs : Reports.Inputs reports w rows reports.headers (readings m))
    (fields : tasks.Fields (Reports.image reports rows (readings m)))
    (room : tasks.Room (Reports.image reports rows (readings m)) w)
    (launch : ∀ mt : Memory w, readings mt=tasks.published (Reports.image reports rows (readings m)) →
      Launch pub tasks supp count controls mt) :
    ∃ es t mt, Runs pub mac prepareTasks bank m es t mt ∧
      es.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits ∧
      traceCost es ≤ Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
        tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count ∧
      CubePacket.Prepared Y pub mt ∧
      ∀ fs u mu, Runs pub mac prepareTasks bank m fs u mu → fs.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits →
        fs=es ∧ u=t ∧ mu=mt := by
  obtain ⟨es,t,mt,run,choices,cost,held,_,unique⟩ := run_image pub mac Y reports rows tasks supp count controls
    placed bank m original ptr seed frame control headers inputs fields room launch
  exact ⟨es,t,mt,run,choices,cost,held,unique⟩

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPreparationWeight.lean
section

/-! # Field weights of the real preparation paths

Each accepted sequence of public reads, routing choices, packet scatters and
report guesses contributes a unit before the private calls. The proof follows
the actual instruction counter and registers, including every binary choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor BorderVNP.Cube BorderVNP.Cube.Tally
open private groups_native owned_native from OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows

variable {F : Type*} {dim b h K d w p r m g a k : ℕ} {Q Γ : Type}

private theorem native_sign (action : CallAction w (PrivateRAM.LogConfig w p r))
    {bits old t sg} (step : (TeamOpcode.nativeAction action).advance bits old = some (t,sg)) :
    sg=.plus := by
  cases action with
  | finish v => cases v <;> contradiction
  | reject => contradiction
  | _ =>
    cases bits with
    | nil => cases old with
      | nil => simp_all [TeamOpcode.nativeAction,Instr.advance]
      | cons x xs => cases xs <;> simp_all [TeamOpcode.nativeAction,Instr.advance]
    | cons bit bs => cases bs <;> cases old <;> simp_all [TeamOpcode.nativeAction,Instr.advance]

private theorem path_native [Field F] (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m a) (fuel : ℕ)
    (tags : ∀ pc, P.tag pc=.native) (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (valid : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es) :
    pathProduct P pub lib ret fuel s es = 1 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨_,next,advance,rest⟩ := valid
    have hp : e.sign=.plus := by
      have step := advance
      simp only [TeamOpcode.Program.fetch,tags] at step
      split at step
      · exact native_sign _ step
      · cases step
    have factor : eventWeight lib ret fuel (TeamOpcode.prepare P pub s).1 e=1 := by
      simp only [TeamOpcode.prepare,tags]
      split <;> simp [eventWeight,hp,Sign.value]
    simpa only [pathProduct,foldEvents,advance,factor,one_mul] using ih next rest

/-- All physical paths in a program compiled entirely to ordinary native tags
have field weight one, with the complete original choice and probe chronology. -/
theorem weight_native [Field F] (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : Returns Q Γ F m 8) (fuel : ℕ) {c s mem es t mt}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es t mt) (native : c.nativeOnly=true) :
    weight pub lib ret fuel c s es=1 :=
  path_native _ _ _ _ _ (c.program_tag_native native) _ _ (execute_spec run.execute).1

/-- Every instruction in the assembled field evaluator preceding its validators
and field-return calls has an ordinary native opcode. -/
theorem preparation_nativeOnly [Fintype F] (table : TableEntry dim b h K d → F) :
    (preparation table).nativeOnly=true := by
  have constants := (CubeConstants.install (fun e => CubeWord.encode (table e))).nativeOnly_of_unsigned
    (CubeConstants.install_unsigned _).1
  simp only [preparation,preparationStages,List.foldr,openCells,Code.block,Code.nativeOnly,constants,groups_native,owned_native,
    show preparePins.nativeOnly=true by decide,show Evaluator.epochPlacement.nativeOnly=true by decide,
    show Packing.Directory.ISA.program.nativeOnly=true by decide,show Evaluator.route.nativeOnly=true by decide,
    show Padding.verify.nativeOnly=true by decide,show HostScatter.program.nativeOnly=true by decide,
    show Packing.BundleDirectory.program.nativeOnly=true by decide,show CellControlRows.program.nativeOnly=true by decide,
    show prepareTasks.nativeOnly=true by decide,Bool.and_self]

/-- The authentic positive-branch prefix contributes one and each of its events
costs at most one binary choice and zero extra word probes. -/
theorem preparation_weight [Field F] [Fintype F] (table : TableEntry dim b h K d → F)
    (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8) (fuel : ℕ)
    {s mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) (preparation table) s mem es t mt) :
    weight pub lib ret fuel (preparation table) s es=1 ∧ TeamContraction.Within (traceCost es) 0 1 es :=
  ⟨weight_native pub lib ret fuel run (preparation_nativeOnly table),run.nativeOnly_limits (preparation_nativeOnly table)⟩

open RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical

variable [Field F] [Fintype F] (table : TableEntry dim b h K d → F)
variable (pub : Arg → Word w) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
variable (N : ℕ) (bank : Bank w) {pre hs : List (TeamRAM.Event w)} {post loaded : Bank w} {after mb : Memory w}
local notation "cfuel" => CompactMachine.nativeClock N
local notation "clib" => Cells.library F
local notation "cret" => Cells.terminals F
local notation "mac" => TeamSiteEvents.macros (w := w) clib cfuel

variable (startup : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) wideStartup bank (Evaluator.processorMemory fields w) pre post after)
variable (header : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) readBroadcast post after hs loaded mb)
variable (stable : f.Stable (readings loaded)) (high : (mb f.dst).val ≠ 0)
variable (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks)
local notation "startBank" => Function.update loaded 10 (mb f.dst)
local notation "remaining" => ticks-(pre.length+hs.length+2)
local notation "M" => Evaluator.processorMachine (program table) pub mac bank fields
local notation "Prefix" => Evaluator.BoundedReturns (preparation table) pub mac startBank mb remaining burst clock

include startup header stable high fit

/-- Every true bounded preparation history contributes the field values of its
owned validators, its scalar count readback, and the table entries selected by
its actual cube visits. -/
theorem program_positive_factors (wide : 2*Fintype.card F<w) (privateFit : 2*Fintype.card F<cfuel)
    (oneWord : 1≤TeamScales.width N (1/2)) (words : TeamScales.width N (1/2) ≤ burst) (choices : N^25 ≤ clock) :
    letI := Fintype.ofFinite Prefix
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    ∀ (X : Prefix → Cells.Inputs F) (Y : Prefix → CubePacket.Inputs dim b h K d F),
      (∀ x : Prefix, let mem := x.val.val.2.2
        Cells.Prepared (X x) pub mem N ∧ CubePacket.Prepared (Y x) pub mem ∧
          CubePacket.Sources (Y x) (X x).layout ∧ (Y x).entry = table ∧
          (X x).validatorCost pub mem+(X x).scalarCost+(Y x).cost ≤ remaining-traceCost x.val.val.1) →
      (∑ p : NativePath M ticks burst clock, weight pub clib cret cfuel (program table) bank p.val) =
        ∑ x : Prefix, let mem := x.val.val.2.2
          let localFrame := CellDispatch.Frame.ofMemory pub mem
          ((((localFrame.ownedRows mem 0 localFrame.count).map (fun i => ((X x).cells i).weight)).prod : ℤ) : F) *
              (X x).outputs.prod * ∏ i, table (((Y x).visits i).entry (Y x).demand) := by
  intro X Y prepared
  apply (program_positive_prepared table pub fields f N bank startup header stable high ticks burst clock fit
    wide privateFit oneWord words choices X Y prepared).trans
  apply Finset.sum_congr rfl
  intro x _
  rw [(preparation_weight table pub clib cret cfuel x.val.property).1,one_mul]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSparseTaskReturns.lean
section

/-! # Native returns from the five public sparse task producers

The fragment emitter and stable sort determine every word of the task
builder's input. The builder publishes the compact task rows, the
supplemental pass patches their descriptors, and the sparse pass writes the
compressed exterior. All five runs use their predecessors' actual words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s : Bank w} {m : Memory w}

/-- After the finite scalar guesser, the sparse finite evaluator uses the same
five native producers as the signed preparation before typed serialization. -/
theorem prepare_split : prepareSparseTasks = .seq prepareReports SignedPrep.beforeTyped := rfl

/-- Lengths, tables and occupied fragment rows used by the physical task
preparation on the scalar report's returned memory. -/
structure Inputs (pub : Arg → Word w) (m : Memory w) where
  /-- The fragment directory decoded from the public arguments and the returning scalar report memory. -/
  fragments : ScheduleClock.FragmentDirectoryInput pub m
  /-- Layout in which the typed builder publishes the compact task rows. -/
  tasks : TypedTaskBuilder.Layout
  /-- Number of seven-word tasks visited by the supplemental patch pass. -/
  count : ℕ
  /-- Base address of the four-word control records for supplemental descriptor patching. -/
  controls : ℕ
  /-- Supplemental cell descriptor indexed by task ordinal. -/
  merge : ℕ → Batch.Cell
  /-- Layout for the compressed exterior words written after task patching. -/
  exterior : SparseExterior.Layout
  /-- Owned exterior row used to write each task’s sparse input. -/
  owned : ℕ → SparseExterior.Owned

variable (X : Inputs pub m)

/-- Complete output of the fragment producer and its stable per-cell bucket. -/
noncomputable def Inputs.bucketImage : ℕ → ℕ :=
  let f := X.fragments
  let tags := f.layout.bucketTag f.fit f.bucket f.rows f.cells
  let fields := fun i => FragmentRows.fieldValue (f.layout.bucketRow (readings m) f.bucket f.rows i)
  f.bucket.wordImage tags fields (f.layout.image (readings m))

/-- Word RAM of the typed task builder, computed from the preceding bucket output. -/
noncomputable def Inputs.built : Memory w :=
  fun a => word w (X.tasks.published X.bucketImage a)

/-- Physical patched task descriptors immediately before sparse encoding. -/
noncomputable def Inputs.patched : Memory w := Batch.written X.built X.merge X.count

/-- Final word values, including the compressed exterior bits and their two
replacement operands in each seven-word task record. -/
noncomputable def Inputs.image : ℕ → ℕ :=
  SparseExterior.written X.exterior X.owned (readings X.patched) X.exterior.count

/-- Sum of the actual component allowances at the public loop bounds of the
fragment, task, supplemental and exterior writers. -/
noncomputable def Inputs.cost : ℕ :=
  ScheduleClock.fragmentDirectoryTicks X.fragments.layout (readings m) +
    (TypedTaskBuilder.setup.slots+X.tasks.cells*(TypedTaskBuilder.body.slots+1)+2) +
    (17+62*X.count) + (SparseExterior.setup.slots+
      (∑ i ∈ Finset.range X.exterior.count, (X.owned i).charge w)+1)

/-- Physical operands at the three successive computed memories. -/
structure Inputs.Ready : Prop where
  taskFrame : (pub 0).val=X.tasks.frame
  taskFields : X.tasks.Fields X.bucketImage
  taskRoom : X.tasks.Room X.bucketImage w
  supplement : TaskReadback.Launch pub X.tasks X.merge X.count X.controls X.built
  sparseFrame : (pub 0).val=X.exterior.frame
  sparseHeader : X.exterior.control+36<2^w
  sparseLoaded : X.exterior.Loaded (readings X.patched)
  sparseRows : ∀ i < X.exterior.count, (X.owned i).Initial X.exterior i X.patched
  independent : ∀ i < X.exterior.count, ∀ j < i, ∀ a,
    (X.owned i).Source X.exterior i a → (X.owned j).Outside X.exterior j a

/-- One normal execution at each boundary in the actual fixed native suffix. -/
structure Visits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- Return of the fragment emitter from the original register bank and memory. -/
  rows : Returns FragmentRows.program pub mac s m
  /-- Return of the stable bucket pass on the emitted fragment rows. -/
  bucket : Returns FragmentBucket.program pub mac rows.val.2.1 rows.val.2.2
  /-- Return of the typed task builder on the bucketed fragment directory. -/
  typed : Returns TypedTaskBuilder.program pub mac bucket.val.2.1 bucket.val.2.2
  /-- Return of the supplemental pass that patches the descriptors referenced by the typed tasks. -/
  supplement : Returns Batch.entry pub mac typed.val.2.1 typed.val.2.2
  /-- Return of the exterior writer after supplemental descriptor patching. -/
  exterior : Returns SparseExterior.prepare pub mac supplement.val.2.1 supplement.val.2.2

/-- Chronological concatenation, carrying the actual last registers and RAM. -/
def Visits.join (v : Visits pub mac s m) : Returns SignedPrep.beforeTyped pub mac s m :=
  ⟨(v.rows.val.1++(v.bucket.val.1++(v.typed.val.1++(v.supplement.val.1++v.exterior.val.1))),v.exterior.val.2),
    v.rows.property.seq (v.bucket.property.seq (v.typed.property.seq (v.supplement.property.seq v.exterior.property)))⟩

/-- Exact chronological cost on the five returned event streams. -/
theorem Visits.cost (v : Visits pub mac s m) : traceCost v.join.val.1 =
    traceCost v.rows.val.1+traceCost v.bucket.val.1+traceCost v.typed.val.1+
      traceCost v.supplement.val.1+traceCost v.exterior.val.1 := by
  simp only [Visits.join,Transmission.cost_append]
  omega

/-- The genuine output, chronological cost and empty positive private tape. -/
def Inputs.ReturnImage (r : Returns SignedPrep.beforeTyped pub mac s m) : Prop :=
  TraceOK r.val.1 [] r.val.1.length ∧ traceCost r.val.1 ≤ X.cost ∧ readings r.val.2.2 = X.image

/-- All five actual executions, including the exact stable-bucket memory,
seven-word compact task publication and the physically patched descriptors. -/
theorem run_visits (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ∃ v : Visits pub mac s m, readings v.rows.val.2.2=X.fragments.layout.image (readings m) ∧
      readings v.bucket.val.2.2=X.bucketImage ∧ v.typed.val.2.2=X.built ∧
      v.supplement.val.2.2=X.patched ∧ X.ReturnImage v.join := by
  let f := X.fragments
  let tag := f.layout.bucketTag f.fit f.bucket f.rows f.cells
  let field := fun i => FragmentRows.fieldValue (f.layout.bucketRow (readings m) f.bucket f.rows i)
  obtain ⟨e₁,s₁,m₁,run₁,time₁,out₁⟩ := FragmentRows.program_run pub mac s m f.layout f.loaded f.fit
  change readings m₁=f.layout.image (readings m) at out₁
  obtain ⟨e₂,s₂,m₂,run₂,time₂,result⟩ := FragmentBucket.program_runs pub mac s₁ m₁ f.bucket tag field
    (readings pub 0) f.control f.room (out₁ ▸ f.layout.bucket_input f.fit f.bucket f.base f.rows f.cells)
    rfl (out₁ ▸ f.header) f.frame f.controlRoom
  have out₂ : readings m₂=X.bucketImage := (result.memory f.bucket tag field).trans
    (congrArg (f.bucket.wordImage tag field) out₁)
  obtain ⟨e₃,s₃,m₃,run₃,time₃,out₃⟩ := TypedTaskBuilder.program_run pub mac s₂ m₂ X.tasks ready.taskFrame
    (out₂ ▸ ready.taskFields) (out₂ ▸ ready.taskRoom)
  have built : m₃=X.built := by
    funext a
    apply Fin.ext
    have actual := congrFun (out₃.trans (congrArg X.tasks.published out₂)) a
    change (m₃ a).val = _ at actual
    change (m₃ a).val = (word w (X.tasks.published X.bucketImage a)).val
    rw [←actual,word_val _ _ (m₃ a).isLt]
  subst m₃
  have launch := ready.supplement
  obtain ⟨e₄,s₄,run₄,time₄,_,_⟩ := Batch.entry_run (pub:=pub) (mac:=mac) s₃ X.built X.merge f.frame
    launch.pointer launch.len launch.base launch.control launch.taskRoom launch.controlRoom launch.stored launch.apart
  obtain ⟨e₅,s₅,m₅,run₅,time₅,out₅,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s₄ X.patched
    X.exterior X.owned ready.sparseFrame ready.sparseLoaded (ready.sparseFrame ▸ f.frame)
    ready.sparseHeader ready.sparseRows ready.independent
  let v : Visits pub mac s m := ⟨⟨(_,_,_),run₁⟩,⟨(_,_,_),run₂⟩,⟨(_,_,_),run₃⟩,⟨(_,_,_),run₄⟩,⟨(_,_,_),run₅⟩⟩
  have clean := v.join.property.unsigned_events (by decide)
  refine ⟨v,out₁,out₂,rfl,rfl,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,
    fun e he => (clean e he).2⟩,?_,out₅⟩
  rw [v.cost]
  change traceCost e₁+traceCost e₂+traceCost e₃+traceCost e₄+traceCost e₅ ≤ _
  change traceCost e₁ ≤ 256*(2*f.layout.host.count+f.layout.count+1) at time₁
  rw [f.cells,f.rows] at time₂
  unfold Inputs.cost ScheduleClock.fragmentDirectoryTicks
  change _ ≤ 256*(2*f.layout.host.count+f.layout.count+1)+(31+19*f.layout.cells+38*(f.layout.stream (readings m)).length)+_+_+_
  omega

/-- Determinism identifies the chronological trace, registers, and entire RAM
of any two normal returns of these five native stages. -/
theorem return_eq (a b : Returns SignedPrep.beforeTyped pub mac s m) : a=b := by
  obtain ⟨ev,reg,mem⟩ := a.property.unique_of_deterministic (by decide) b.property
  exact Subtype.ext (Prod.ext ev (Prod.ext reg mem))

/-- Exactly one physical suffix return from the genuine prepared report memory. -/
theorem return_unique (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ∃! r : Returns SignedPrep.beforeTyped pub mac s m, X.ReturnImage r := by
  obtain ⟨v,_,_,_,_,good⟩ := run_visits X ready mac s
  exact ⟨v.join,good,fun q _ => return_eq q v.join⟩

/-- Every returning sparse finite preparation has the actual computed word
memory and cost at this cut, independently of later private call choices. -/
theorem return_facts (ready : X.Ready) (r : Returns SignedPrep.beforeTyped pub mac s m) : X.ReturnImage r := by
  obtain ⟨q,hq,_⟩ := return_unique X ready mac s
  exact return_eq q r ▸ hq

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSparseTaskReadback.lean
section

/-! # The actual physical words across sparse finite task preparation

The emitter and bucket operands are constructed from the real arena and its
37 published control words. The following readbacks identify both encoded
task operands, the compressed bit bank, and the retained cube input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

/-- The earlier signed arena publication determines all stable-bucket bases,
the true number of occupied rows, and their word-address bounds. -/
noncomputable def FragmentDirectoryInput.ofPublishedSignedArena {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (a : SignedTaskArena.Layout) (ctl u v k : ℕ)
    (fit : (FragmentRows.Layout.fromFrame (readings pub 0) (readings m)).Fits w (readings m))
    (ptr : readings m (readings pub 0+92)=ctl) (words : ∀ j : Fin 37, readings m (ctl+j.val)=a.controls j.val)
    (low : readings pub 0+112≤ctl) (below : ctl+37≤a.fragments.quads)
    (cables : (FragmentRows.Layout.fromFrame (readings pub 0) (readings m)).host.count=a.cube.cables)
    (raw : readings m (readings pub 0+9)≤a.cube.maxRows) (cells : readings m (readings pub 0+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w) : FragmentDirectoryInput pub m := by
  let f := FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
  let b := a.fragments.bucket (f.stream (readings m)).length
  obtain ⟨room,header,frame,control⟩ := FragmentArena.bucket_after_emitter a (readings m) ptr words low below cables raw high
  refine ⟨f,b,ctl,rfl,fit,?_,rfl,cells.symm,room,header,frame,control⟩
  change a.fragments.quads=readings m (readings m (readings pub 0+92)+28)
  rw [ptr]
  exact (words (28 : Fin 37)).symm

end RoutingISA.Evaluator.ScheduleClock

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable (X : Inputs pub m)

/-- The three true task-builder operands suffice for the computed compact word
publication, prior to establishing the supplemental and sparse entry conditions. -/
theorem Inputs.built_of_bucket (mac : TeamOpcode.Macros w 8) (bank : Bank w) (sorted : Memory w)
    (output : readings sorted=X.bucketImage) (frame : (pub 0).val=X.tasks.frame)
    (fields : X.tasks.Fields X.bucketImage) (room : X.tasks.Room X.bucketImage w) :
    readings X.built=X.tasks.published X.bucketImage := by
  obtain ⟨_,_,built,_,_,words⟩ := TypedTaskBuilder.program_run pub mac bank sorted X.tasks frame
    (output ▸ fields) (output ▸ room)
  have actual : readings built=X.tasks.published X.bucketImage := words.trans (congrArg X.tasks.published output)
  funext a
  change (word w (X.tasks.published X.bucketImage a)).val=X.tasks.published X.bucketImage a
  exact word_val _ _ ((congrFun actual a) ▸ (built a).isLt)

/-- The actual typed word memory has exactly the seven-word task publication
computed on the stable bucket, including the global call owners and compact count. -/
theorem Inputs.built_words (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    readings X.built=X.tasks.published X.bucketImage := by
  obtain ⟨v,_,sorted,_,_,_⟩ := run_visits X ready mac s
  exact X.built_of_bucket mac v.bucket.val.2.1 v.bucket.val.2.2 sorted ready.taskFrame ready.taskFields ready.taskRoom

/-- All words below the fragment reservations except the one published count
are retained from the actual post-report RAM. -/
theorem Inputs.bucket_below (a : ℕ) (low : a<X.fragments.layout.quads)
    (clear : a≠X.fragments.layout.control+29)
    (pairs : a<X.fragments.bucket.pairs) (triples : a<X.fragments.bucket.triples)
    (cursors : a<X.fragments.bucket.cursors) : X.bucketImage a=readings m a := by
  unfold Inputs.bucketImage FragmentBucket.Layout.wordImage
  simp only [not_le_of_gt pairs,not_le_of_gt triples,not_le_of_gt cursors,false_and,dite_eq_right,not_false_eq_true]
  exact FragmentArena.image_below X.fragments.layout (readings m) a low clear

/-- Words below the fragment arena, outside the task, supplemental and sparse
output rows, survive all five stages in the true returned word RAM. -/
theorem Inputs.word_below (ready : X.Ready) (ret : Returns SignedPrep.beforeTyped pub mac s m)
    (a : ℕ) (low : a<X.fragments.layout.quads) (clear : a≠X.fragments.layout.control+29)
    (pairs : a<X.fragments.bucket.pairs) (triples : a<X.fragments.bucket.triples)
    (cursors : a<X.fragments.bucket.cursors) (tasks : ¬X.tasks.outputAt a)
    (supp : ∀ i < X.count, (X.merge i).Outside a)
    (sparse : ∀ i < X.exterior.count, (X.owned i).Outside X.exterior i a) : ret.val.2.2 a=m a := by
  apply Fin.ext
  change readings ret.val.2.2 a=readings m a
  rw [(return_facts X ready ret).2.2,Inputs.image,SparseExterior.written_preserve X.exterior X.owned
    (readings X.patched) (i:=0) (Nat.zero_le _) a (fun j _ hj => sparse j hj)]
  change readings (Batch.written X.built X.merge X.count) a=readings m a
  have kept := congrArg Fin.val (Batch.preserve X.built X.merge (i:=0) (Nat.zero_le X.count) a (fun i _ hi => supp i hi))
  exact kept.trans ((congrFun (X.built_words ready mac s) a).trans
    ((Batch.task_published_outside X.tasks X.bucketImage a tasks).trans (X.bucket_below a low clear pairs triples cursors)))

/-- Read both published exterior operands and every actual compressed bit from
any five-stage return, at the exact task record and destination stride. -/
theorem Inputs.exterior_words (ready : X.Ready) (ret : Returns SignedPrep.beforeTyped pub mac s m)
    {original : ℕ → TypedBatch.Task} (safe : SparseExterior.Protected X.exterior X.owned original)
    (i : ℕ) (hi : i<X.exterior.count) :
    let l := X.exterior
    let o := X.owned i
    readings ret.val.2.2 (l.tasks+7*i+2)=o.dest l ∧
      readings ret.val.2.2 (l.tasks+7*i+3)=o.field.bytes.length ∧
      ∀ j : Fin o.field.bytes.length, readings ret.val.2.2 (o.dest l+j.val)=o.field.bytes[j].toNat := by
  intro l o
  have post := (return_facts X ready ret).2.2
  have later (a : ℕ) (apart : ∀ j, i < j → j < l.count → (X.owned j).Outside l j a) :
      readings ret.val.2.2 a=o.image l i (SparseExterior.written l X.owned (readings X.patched) i) a := by
    rw [post]
    exact SparseExterior.written_preserve l X.owned (readings X.patched) (i:=i+1) hi a (fun j h h' => apart j h h')
  have task (k : ℕ) (hk : k ∈ [2,3]) := later (l.tasks+7*i+k) (fun j hj h => safe.row i hi j h hj.ne' k hk)
  have counter : l.counts+o.global ≠ l.tasks+7*i+2 ∧ l.counts+o.global ≠ l.tasks+7*i+3 := safe.counter i hi
  have distinct : l.tasks+7*i+2 ≠ l.tasks+7*i+3 := by omega
  constructor
  · rw [task 2 (by decide),SparseExterior.Owned.image,Function.update_of_ne counter.1.symm,
      Function.update_of_ne distinct,Function.update_self]
  constructor
  · rw [task 3 (by decide),SparseExterior.Owned.image,Function.update_of_ne counter.2.symm,Function.update_self]
  · intro j
    have separate := safe.self i hi j.val j.isLt
    rw [later _ (fun k h h' => safe.bytes i hi j.val j.isLt k h' h.ne'),SparseExterior.Owned.image,
      Function.update_of_ne separate.2.2,Function.update_of_ne separate.2.1,Function.update_of_ne separate.1]
    exact CellPacketEncode.putDigits_read _ _ _ j

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentDirectoryInputPublication.lean
section

/-! # The argument clock input of a genuine routing geometry publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open GeometryAdvice

variable {W w J A s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (pub : Arg → Word W) (m : Memory W)
    (a : SignedTaskArena.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width tail : ℕ)

local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "firstFree" => raw+7*dir.candidates
local notation "origin" => Allocation.dest firstFree profile gates words width
local notation "geoEnd" => Allocation.stop firstFree profile gates words width W
local notation "ctl" => controlsBase origin a.cube.cables a.cube.cells J A

include rep codes fits stride in
/-- The geometric representation, preserved native output columns and published
cell banks determine the entire argument-stage fragment input at the current
physical memory. Its dynamic row count comes from the compacted directory. -/
noncomputable def FragmentDirectoryInput.ofPublication {geo input scheduled written : ℕ → ℕ}
    {readerIn readerGuess readerGates teams : ℕ} (high : a.endAddress W readerIn readerGuess readerGates < 2^W)
    (cube : a.cube.header.header=geoEnd)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+tail))) ≤ words)
    (header : Header head origin a.cube.cables a.cube.cells J mem)
    (ctrl : mem (head+92)=ctl) (controls : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (base : head+112 ≤ raw) (rawAt : mem (head+8)=raw)
    (count : mem (head+9)=(dir.directory pp lp).length) (capacity : (dir.directory pp lp).length ≤ a.cube.maxRows)
    (host : mem (head+72)=a.cube.hostDirectory) (image : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z<origin+5*a.cube.cables+a.cube.cells → mem z=geo z)
    (axis : Fin (a.cube.n+1)) (assigned : CubeArena.DirectoryImage a.cube head ctl axis teams input scheduled written)
    (banks : ∀ c<a.cube.cells, mem (a.cube.hostDirectory+c*2+1) = written (a.cube.hostDirectory+c*2+1))
    (endpoints : LabelIndex.Endpoints (LabelIndex.layout head mem) mem) : FragmentDirectoryInput pub m := by
  have fitting := FragmentRows.fits_of_publication a N cell aux siteID edgeID portID F rep codes fits stride dir pp lp
    raw profile gates words width W tail high cube complete header ctrl (controls ⟨28,by decide⟩) base rawAt count
    capacity host image keep axis assigned banks endpoints
  have low : head+112 ≤ ctl := by
    dsimp only [controlsBase,bases,Allocation.dest,Allocation.temp]
    omega
  have geom := FragmentRows.controls_before_header (fresh := firstFree) (u := profile) (k := gates) (b := width) (w := W) complete
  have within : ctl+37 ≤ a.cube.header.header := cube ▸ geom
  have before := within.trans (FragmentRows.arena_order a).1
  exact ofArena pub m a fitting ctrl controls low before header.edges (count ▸ capacity) header.cells high

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPrepareReportsParameters.lean
section

/-! # The seven finite task parameters from the sorted geometry and real report image

Report preparation changes tail lengths and supplies new bits. Original ownership,
descriptor markers, supplied-bank addresses and canonical widths survive. Thus the
task producer sees the same owned ordinal as the six-word producer and the correct
external length in the actual seven-word initializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement TeamRAM

variable {Site : Type}

/-- All local ownership ranks remain valid after the native field report pass. -/
theorem before_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (rows : List Row) (m : ℕ → ℕ)
    (owners : ∀ c < b.cells, ∀ z ∈ rows, z.Outside l (b.banks+2*c)) {c : ℕ} (hc : c ≤ b.cells) :
    b.before (image l rows m) c=b.before m c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have own : b.owner (image l rows m) c=b.owner m c := image_outside l rows m (owners c (by omega))
    simp only [TypedTaskBuilder.Layout.before,own,ih (by omega)]

/-- The local six-word header and the subsequently produced seven-word task
refer to the same global cell, using the actual unchanged owner column. -/
theorem global_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (rows : List Row) (m : ℕ → ℕ)
    (owners : ∀ c < b.cells, ∀ z ∈ rows, z.Outside l (b.banks+2*c)) {i : ℕ} (rank : i < b.before m b.cells) :
    TypedTaskBuilder.globalCell b (image l rows m) i=TypedTaskBuilder.globalCell b m i := by
  let c := TypedTaskBuilder.globalCell b m i
  obtain ⟨size,own,position⟩ := TypedTaskBuilder.global_spec b m rank
  have same : b.owner (image l rows m) c=b.owner m c := image_outside l rows m (owners c size)
  have pos : b.before (image l rows m) c=i := (before_after_reports l b rows m owners size.le).trans position
  have result := TypedTaskBuilder.global_at b (image l rows m) size (same.trans own)
  change TypedTaskBuilder.globalCell b (image l rows m) (b.before (image l rows m) c)=c at result
  rwa [pos] at result

/-- The physical layout of one ordinary finite task before report preparation.
The sorted geometry reserves four descriptors for the supplemental splice. -/
structure TaskGeometry (b : TypedTaskBuilder.Layout) (r : Row) (o : Batch.Owned Site) (m : ℕ → ℕ) : Prop where
  /-- The descriptor range begins after its true sorted start marker. -/
  first : b.sorted+m (b.sorted+b.padded+r.number)+1=o.placed.descriptorBase
  /-- The exclusive stop marker includes the immutable prefix and four tail descriptors. -/
  past : b.sorted+m (b.sorted+b.padded+(b.stops+r.number))=o.placed.descriptorBase+3*((prefixChunks o.placed).length+4)
  /-- The physical delivered bank starts at the address emitted by the bank producer. -/
  bank : m (b.banks+2*r.number+1)=r.base
  /-- The external width emitted by the edge-offset scan counts the preexisting supplied bits. -/
  canonical : m (b.offsets+2*b.cables+r.number)=r.canonical
  /-- The placed task starts in that physical supplied bank. -/
  start : r.base=o.placed.externalBase
  /-- The reserved scratch arena of this global cell. -/
  scratch : b.scratch+b.scratchStride*r.number=o.placed.scratchBase
  /-- The retained private-burst arena of this global cell. -/
  burst : b.bursts+b.burstStride*r.number=o.placed.burstBase
  /-- Actual global three-word private-call row selected by the owned initializer. -/
  call : b.call r.number=o.callRow

/-- All seven words emitted after the real scalar report pass match the
argument of the supplemental initializer. The fourth word includes both
the canonical width and the true appended tail read from its updated bank. -/
theorem parameters_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (o : Batch.Owned Site) (supplied : List Bool) (m : ℕ → ℕ) {i : ℕ}
    (rank : i < b.before m b.cells) (number : TypedTaskBuilder.globalCell b m i=r.number)
    (owners : ∀ c < b.cells, ∀ z ∈ early++r::late, z.Outside l (b.banks+2*c))
    (geom : TaskGeometry b r o m) (tails : b.tails=l.tails) (width : r.canonical=supplied.length)
    (external : o.placed.external=supplied++r.bits) (sep : r.Separated l)
    (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (stable : ∀ a ∈ [b.sorted+b.padded+r.number,b.sorted+b.padded+(b.stops+r.number),
        b.banks+2*r.number+1,b.offsets+2*b.cables+r.number], ∀ z ∈ early++r::late, z.Outside l a) :
    let mt := image l (early++r::late) m
    b.row mt (TypedTaskBuilder.globalCell b mt i)=TypedTaskBuilder.parameters o.typed := by
  intro mt
  rw [global_after_reports l b (early++r::late) m owners rank,number]
  have keep (a : ℕ) (h : a ∈ [b.sorted+b.padded+r.number,b.sorted+b.padded+(b.stops+r.number),
      b.banks+2*r.number+1,b.offsets+2*b.cables+r.number]) : mt a=m a := image_outside _ _ _ (stable _ h)
  have tail : mt (b.tails+r.number)=r.bits.length := tails ▸ (final_readback l early late r m sep apart).1
  have length : (o.typed.cell.chunks).length=(prefixChunks o.placed).length+4 := by
    simp [Batch.Owned.typed,Supplement.task,tailChunks]
  change [b.sorted+mt (b.sorted+b.padded+r.number)+1,b.sorted+mt (b.sorted+b.padded+(b.stops+r.number)),
    mt (b.banks+2*r.number+1),mt (b.offsets+2*b.cables+r.number)+mt (b.tails+r.number),
    b.scratch+b.scratchStride*r.number,b.bursts+b.burstStride*r.number,b.call r.number]=
    [o.placed.descriptorBase,o.placed.descriptorBase+3*o.typed.cell.chunks.length,o.placed.externalBase,
    o.placed.external.length,o.placed.scratchBase,o.placed.burstBase,o.callRow]
  rw [keep _ (by simp),keep _ (by simp),keep _ (by simp),keep _ (by simp),tail,length,geom.first,geom.past,
    geom.bank,geom.start,geom.canonical,width,external,List.length_append,geom.scratch,geom.burst,geom.call]

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPrepareReportsAllocation.lean
section

/-! # Disjoint physical regions of the finite report preparer

Each owned global cell has one fixed-stride receiving bank, one tail width
and two supplement counters. These same allocated intervals supply all
chronological header reads, including when the field-report width is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open RoutingISA DiagonalTallyAllocation

/-- Actual frame pointers of the finite preparer in the public pre-task allocation. -/
def allocatedLayout (pre : BeforeTasks) (frame control scalars digits : ℕ) : Layout :=
  ⟨frame,control,pre.six,pre.counters,pre.tailWidths,scalars,digits⟩

/-- This row lies in the receive-bank reservation for its true global cell. -/
def Row.InBank (r : Row) (banks : CellBanks.Layout) : Prop :=
  r.number < banks.cells ∧ r.base=banks.bank r.number ∧ r.canonical+r.bits.length ≤ banks.stride

variable {pre : BeforeTasks} {banks : CellBanks.Layout} {frame control scalars digits : ℕ}
local notation "alloc" => allocatedLayout pre frame control scalars digits

private theorem prefixBounds (pre : BeforeTasks) :
    pre.tailWidths=pre.start ∧ pre.tailWidths+pre.bound.cells ≤ pre.counters ∧
    pre.counters+2*pre.bound.cells ≤ pre.four ∧ pre.four+4*pre.bound.cells=pre.six ∧
    pre.six+6*pre.bound.cells ≤ pre.limit := by
  simp only [BeforeTasks.tailWidths,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.four,
    BeforeTasks.merged,BeforeTasks.six,BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]
  exact ⟨trivial,by omega,by omega,trivial,by omega⟩

private theorem bankEnd {r : Row} (hr : r.InBank banks) :
    r.start+r.bits.length ≤ banks.bankStart+banks.cells*banks.stride := by
  obtain ⟨num,base,len⟩ := hr
  have endBank := Nat.mul_le_mul_right banks.stride (show r.number+1 ≤ banks.cells by omega)
  simp only [Nat.add_mul,Nat.one_mul] at endBank
  simp only [Row.start,base,CellBanks.Layout.bank]
  omega

/-- The counter pair, width, and guessed bits of an actual row are separated
using the single receive-bank and pre-task partition endpoints. -/
theorem row_separated_le {r : Row} (hr : r.InBank banks) (cells : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) : r.Separated alloc := by
  have hb := bankEnd hr
  have num := hr.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  unfold Row.Separated
  simp only [allocatedLayout]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h <;> right <;> omega

private theorem bankApart {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (distinct : r.number ≠ z.number) : r.start+r.bits.length ≤ z.base ∨ z.start+z.bits.length ≤ r.base := by
  obtain ⟨_,rb,rf⟩ := hr
  obtain ⟨_,zb,zf⟩ := hz
  simp only [Row.start,rb,zb,CellBanks.Layout.bank]
  rcases lt_or_gt_of_ne distinct with h|h
  · have bound := Nat.mul_le_mul_right banks.stride (show r.number+1 ≤ z.number by omega)
    simp only [Nat.add_mul,Nat.one_mul] at bound
    left; omega
  · have bound := Nat.mul_le_mul_right banks.stride (show z.number+1 ≤ r.number by omega)
    simp only [Nat.add_mul,Nat.one_mul] at bound
    right; omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem row_separated {r : Row} (hr : r.InBank banks) (cells : banks.cells=pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) : r.Separated alloc :=
  row_separated_le hr cells.le bankBefore

/-- Distinct genuine global row numbers ensure that every write of one row
lies outside every write of the other, even for adjacent counter pairs. -/
theorem row_apart_le {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (distinct : r.number ≠ z.number) (a : ℕ) (ha : ¬ r.Outside alloc a) : z.Outside alloc a := by
  have rEnd := bankEnd hr
  have zEnd := bankEnd hz
  have rn := hr.1
  have zn := hz.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  have adj := bankApart hr hz distinct
  unfold Row.Outside at ha ⊢
  simp only [allocatedLayout] at ha ⊢
  have rstart : r.base ≤ r.start := Nat.le_add_right ..
  have zstart : z.base ≤ z.start := Nat.le_add_right ..
  omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem row_apart {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (distinct : r.number ≠ z.number) (a : ℕ) (ha : ¬ r.Outside alloc a) : z.Outside alloc a :=
  row_apart_le hr hz cells.le bankBefore distinct a ha

/-- Previously delivered input bits survive all row stores, including the
new report bits for the same cell. -/
theorem supplied_outside_of_banks {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (same : r.number=z.number → r=z) {i : ℕ} (hi : i < r.canonical) : z.Outside alloc (r.base+i) := by
  have rend := bankEnd hr
  have zn := hz.1
  have ⟨ts,tc,_,_,_⟩ := prefixBounds pre
  by_cases eq : r.number=z.number
  · obtain rfl := same eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega
  · have adj := bankApart hr hz eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem supplied_outside {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (same : r.number=z.number → r=z) {i : ℕ} (hi : i < r.canonical) : z.Outside alloc (r.base+i) := by
  have rend := bankEnd hr
  have zn := hz.1
  have ⟨ts,tc,_,_,_⟩ := prefixBounds pre
  by_cases eq : r.number=z.number
  · obtain rfl := same eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega
  · have adj := bankApart hr hz eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega

/-- The entire report and counter region precedes every word in the public
four- and six-word tables and all subsequent memory. -/
theorem beyond_four_outside_le {r : Row} (hr : r.InBank banks) (cells : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) {a : ℕ} (after : pre.four ≤ a) :
    r.Outside alloc a := by
  have bound := bankEnd hr
  have num := hr.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  simp only [Row.Outside,allocatedLayout]
  omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem beyond_four_outside {r : Row} (hr : r.InBank banks) (cells : banks.cells=pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) {a : ℕ} (after : pre.four ≤ a) :
    r.Outside alloc a :=
  beyond_four_outside_le hr cells.le bankBefore after

/-- Each occupied header and its counter and receive-bank addresses fit even
when the physical cells are a strict subset of the reserved public capacity. -/
theorem row_fits_of_allocation {w : ℕ} {r : Row} {i : ℕ} (hr : r.InBank banks)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (rank : i < pre.bound.cells) (width : r.bits.length=scalars*digits) :
    r.Fits alloc w (pre.six+6*i) := by
  have rend := bankEnd hr
  have num := hr.1
  obtain ⟨ts,tc,cf,fs,stop⟩ := prefixBounds pre
  simp only [Row.Fits,allocatedLayout]
  exact ⟨by omega,by omega,by omega,by omega,width⟩

/-- Numeric row room and immutable actual headers suffice for the chronological
native inputs also when additional unused cells are reserved. -/
theorem inputs_allocated_le {w : ℕ} (rows : List Row) (m : ℕ → ℕ)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (count : rows.length ≤ pre.bound.cells)
    (incoming : ∀ i : Fin rows.length, rows[i].InBank banks)
    (width : ∀ i : Fin rows.length, rows[i].bits.length=scalars*digits)
    (stored : ∀ i : Fin rows.length, rows[i].Stored (pre.six+6*i.val) m) :
    Inputs alloc w rows pre.six m := by
  apply inputs_from_stored _ _ _ _ _ stored
  · intro i
    exact row_fits_of_allocation (incoming i) cells bankBefore fit (i.isLt.trans_le count) (width i)
  · intro i j _ k
    apply beyond_four_outside_le (incoming i) cells bankBefore
    have h := (prefixBounds pre).2.2.2.1
    omega

/-- Numeric row room and immutable actual headers suffice for the entire
chronological native report input predicate. No pairwise read/write
separation condition on headers is needed. -/
theorem inputs_allocated {w : ℕ} (rows : List Row) (m : ℕ → ℕ)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (count : rows.length ≤ pre.bound.cells)
    (incoming : ∀ i : Fin rows.length, rows[i].InBank banks)
    (width : ∀ i : Fin rows.length, rows[i].bits.length=scalars*digits)
    (stored : ∀ i : Fin rows.length, rows[i].Stored (pre.six+6*i.val) m) :
    Inputs alloc w rows pre.six m :=
  inputs_allocated_le rows m cells.le bankBefore fit count incoming width stored

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFundedWriterCableIndex.lean
section

/-! # Cable indices in the funded writer's native table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical

/-- Casting the entire cable-name table agrees with reindexing each named edge. -/
theorem fundedCableCast_eq {m m' : ℕ} {E : Type*} (same : m = m') (edges : E ↪ Fin m) :
    cast (congrArg (fun count => E ↪ Fin count) same) edges =
      edges.trans (finCongr same).toEmbedding := by
  subst m'
  rfl

/-- The edge in a reindexed cable rectangle has its original numerical name. -/
theorem fundedCableName_val {m m' : ℕ} {E : Type*} (same : m = m')
    (edges : E ↪ Fin m) (e : E) :
    ((edges.trans (finCongr same).toEmbedding) e).val = (edges e).val := rfl

/-- The native geometry, cell numbers, wire bound and routing image use the
same cells and ports when the planner reindexes the cable rows. -/
theorem fundedWriterCableIndex {D s m m' n C d k b J A : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C} {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s}
    {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n} {F : Fields s m n C d k b σ}
    {x : σ → Bool} {old : Fin J → Fin s} {live : Fin A → Fin n} {origin : ℕ} {ram : ℕ → ℕ}
    (same : m = m') (net : Represents N cell aux sites edges ports F x)
    (ids : ∀ c, (F.cells c).val = c.val)
    (width : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^b)
    (image : Image F old live x origin ram) :
    let fields := cast (congrArg (fun count => Fields s count n C d k b σ) same) F
    Represents N cell aux sites (edges.trans (finCongr same).toEmbedding) ports fields x ∧
      (∀ c, (fields.cells c).val = c.val) ∧
      (∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^b) ∧
      Image fields old live x origin ram := by
  subst m'
  exact ⟨net, ids, width, image⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.TransmissionImageReturns
import OAI.Computability.BorderVNP.RoutingISATableOrdinalEquiv
import OAI.Computability.BorderVNP.CellSparseExteriorNative
import OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex
import OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.CubeRouteCalibratedPinned
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/TransmissionHeaderPreserved.lean
section

/-! # Preserving the copied common header through the native evaluation stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA RoutingISA.Transmission

variable {w : ℕ} {dst : ℕ} {bits : List Bool} {m m' : Memory w}

/-- A physical operation preserves the common bits by leaving their addresses untouched. -/
theorem FlatAt.congr (h : FlatAt m dst bits)
    (eq : ∀ i : Fin bits.length, m' (dst+i.val) = m (dst+i.val)) : FlatAt m' dst bits :=
  fun i => (eq i).trans (h i)

/-- Pin preparation writes only the two pin arrays. -/
theorem FlatAt.prepare (h : FlatAt m dst bits) (L : Pins.Layout) (guess : ℕ → Bool) (k : ℕ)
    (index : DiagonalTallyRAM.separated dst bits.length L.ibase k)
    (pin : DiagonalTallyRAM.separated dst bits.length L.hbase L.width) :
    FlatAt (Pins.preparedMemory L guess m k) dst bits := by
  apply h.congr
  intro i
  have bound := i.isLt
  apply Pins.preparedMemory_other
  · intro j hj
    rcases index with left | right <;> omega
  · intro j _ active
    have small : j < L.width := active.2
    rcases pin with left | right <;> omega

/-- Building the actual routing schedule leaves the broadcast copy outside its four
writable arrays. -/
theorem FlatAt.schedule (h : FlatAt m dst bits) (l : TableLayout) (rows : ℕ → TableRow)
    (image : l.Image rows (readings m) (readings m'))
    (apart : ∀ i : Fin bits.length, ∀ a ∈ [TableArray.widths,.ordinals,.offsets,.used],
      ¬ l.contains a (dst+i.val)) : FlatAt m' dst bits := by
  apply h.congr
  intro i
  exact Fin.ext (image.outside _ (apart i _ (by simp)) (apart i _ (by simp))
    (apart i _ (by simp)) (apart i _ (by simp)))

/-- No selected transmission role writes a protected header address at any prefix. -/
theorem FlatAt.transmit (h : FlatAt m dst bits) (rows : ℕ → Range w) (self : Word w)
    (pub : Arg → Word w) (choices : ℕ → ℕ → Bool) (k : ℕ)
    (apart : ∀ j < k, ∀ i : Fin bits.length, (rows j).protectsCell self (dst+i.val)) :
    FlatAt (tableMemory rows self pub m choices k) dst bits :=
  h.congr fun i => tableMemory_protected rows self pub m choices k _ (fun j hj => apart j hj i)

/-- The cell argument preparer writes its scratch and output intervals and two call
fields for each task. All common-header words survive the actual chronology. -/
theorem FlatAt.cells (h : FlatAt m dst bits) (tasks : ℕ → TypedBatch.Task) (k : ℕ)
    (apart : ∀ j < k, ∀ i : Fin bits.length, (tasks j).Outside w (dst+i.val)) :
    FlatAt (TypedBatch.written m tasks k) dst bits :=
  h.congr fun i => TypedBatch.preserve m tasks (Nat.zero_le k) _ (fun j _ hj => apart j hj i)

/-- On the actual sparse table fold followed by the team's concrete cell-call batch,
the native tally decoder reads the same field words that were copied from the exterior. -/
theorem fields_after_ranges_cells {aux : List Bool} {xs : List (List Bool)} {extra : ℕ}
    (hw : 0 < w) (copy : FlatAt m dst (padded (spelling aux xs) extra))
    (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w) (choices : ℕ → ℕ → Bool)
    (ranges calls : ℕ) (tasks : ℕ → TypedBatch.Task)
    (away : ∀ j < ranges, ∀ i : Fin (padded (spelling aux xs) extra).length,
      (rows j).protectsCell self (dst+i.val))
    (cell : ∀ j < calls, ∀ i : Fin (padded (spelling aux xs) extra).length,
      (tasks j).Outside w (dst+i.val)) :
    DiagonalTallyBits.WordsAt (TypedBatch.written (tableMemory rows self pub m choices ranges) tasks calls)
      (dst+1+aux.length) xs :=
  fieldsAt_padded hw dst aux xs extra ((copy.transmit rows self pub choices ranges away).cells tasks calls cell)

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfileTeamFront.lean
section

/-! # The unique physical history prefix at a finite field team

The zero matrix-pin width in §3.4 leaves a single returning history for a valid
profile. Its exact register and memory pair carries the copied header, substituted
processor inputs, and emitted geometry words into the remaining field evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator PackedHistoryCircuit
open FiniteEvaluator (weight weight_seq)
open private enterBody bodyReturnsEquiv prefixBounds from OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory
open private weight_one selector_weight from OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
open private within_seq from OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
open private PinClear.read from OAI.Computability.BorderVNP.DiagonalPacketTallyBounds

/-- The actual wide startup, selector and positive geometry prefix, linked in that order. -/
abbrev profileFront := dispatchTable wideStartup pinGeometry

variable {R r lit link inner n w o tapes states : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
variable (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ tapes states) (ret : FieldProcessor.Returns Q Γ K tapes 8) (fuel : ℕ)
local_atom "mac" => TeamSiteEvents.macros lib fuel
local_atom "fields" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local_atom "loc" => Wiring.pinLayout G u ib hb sb
local_atom "transfer" => Wiring.transferFrame G u header dst
local_atom "orig" => processorMemory fields w
local_atom "Front" => Returns profileFront pub mac bank orig

/-- The finite pin chooser uses no fresh word on any team, including team zero. -/
theorem finite_guessWidth : (loc).guessWidth = 0 := by simp [Pins.Layout.guessWidth,Wiring.pinLayout]

/-- The only guess available at this physical field site. -/
def noPin : Fin (loc).guessWidth → Bool := fun i => False.elim (by have hi := i.isLt; have zero := finite_guessWidth G u ib hb sb; omega)

/-- A receipt for the actual returned prefix, with its native field scalar, paid time,
common copied header, complete low-memory semantics and physically written row words. -/
structure FrontReceipt (z : Front) (count : ℕ) (extension : Fin 81 → Word w) (bits : List Bool)
    (clock fresh origin : ℕ) (words : Fin o → ℕ) : Prop where
  unique (y : Front) : y = z
  bound : Within (wideStartupBudget w count+(transfer).readTicks+2+clock) 0 0 z.val.1
  weight : weight pub lib ret fuel profileFront bank z.val.1 = 1
  headerAt : JointHeader.FlatAt z.val.2.2 dst bits
  rows (i : Fin o) : readings z.val.2.2 (origin+i.val) = words i
  source : ∃ (snap : BootSnapshot G u Fin.elim0 ext ib hb sb header dst wideStartup pub mac bank)
      (hs : List (TeamRAM.Event w)) (ready : Bank w) (saved : Memory w)
      (step : Returns pinGeometry pub mac (Function.update ready 10 (saved dst)) saved),
    Runs pub mac readBroadcast snap.registers snap.mem hs ready saved ∧
    (transfer).Stable (readings ready) ∧ (saved dst).val = 1 ∧ JointHeader.FlatAt saved dst bits ∧
    (∀ i : Fin 31, saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, saved ((pub 0).val+31+i.val) = extension i) ∧
    z.val = (dispatchPrefix transfer saved snap.events hs ++ step.val.1,step.val.2) ∧
    (∀ i < fresh, z.val.2.2 i = Pins.preparedMemory loc (Pins.extendGuess (noPin G u ib hb sb)) saved (loc).count i)

set_option maxRecDepth 3500 in
/-- For a given canonical exterior, this real processor prefix returns exactly when
its guard passes. On acceptance it has one chronology, with zero private choices. -/
theorem checked_front (count : ℕ) (extension : Fin 81 → Word w) (bits : List Bool) (ok : Prop)
    (clock fresh origin : ℕ) (words : Fin o → ℕ)
    (installed : CheckedProfileBoot G u Fin.elim0 ext ib hb sb header dst pub mac bank count extension bits ok
      clock fresh origin words) (before : dst+bits.length ≤ fresh) (clear : PinClear loc dst bits.length) :
    (Nonempty Front ↔ ok) ∧ (ok → ∃ z : Front,
      FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension bits clock fresh origin words) := by
  obtain ⟨snap,hs,ready,saved,bootTime,read,readTime,stable,mode,core,extended,flat,paths⟩ := installed
  have positive : (saved (transfer).dst).val ≠ 0 := by change (saved dst).val ≠ 0; omega
  let wrap := bodyReturnsEquiv (eval := pinGeometry) transfer snap.run (by decide) read stable positive
  have wrap_val (x : Returns pinGeometry pub mac (Function.update ready 10 (saved dst)) saved) :
      (wrap x).val = (dispatchPrefix transfer saved snap.events hs ++ x.val.1,x.val.2) := by
    change (snap.events++(hs++dispatchEvents transfer saved x.val.1),x.val.2) = _
    simp [dispatchPrefix,dispatchEvents,List.append_assoc]
  refine ⟨wrap.nonempty_congr.symm.trans paths.passes,?_⟩
  intro pass
  obtain ⟨E,effects⟩ := paths.outputs pass
  let empty := noPin G u ib hb sb
  let step := E empty
  let z := wrap step
  have guess := (effects empty).1
  have emptyList : List.ofFn empty = [] := by apply List.eq_nil_of_length_eq_zero; simpa using finite_guessWidth G u ib hb sb
  have noChoices : step.val.1.flatMap TeamRAM.Event.choices = [] := guess.trans emptyList
  have oneGuess (v : Fin (loc).guessWidth → Bool) : v=empty := by
    funext i; have hi := i.isLt; have zero := finite_guessWidth G u ib hb sb; omega
  have paid := (effects empty).2.1
  have pin := pinGeometry_within step.property paid
  have geometry : Within clock 0 0 step.val.1 := ⟨pin.cost,pin.length,fun e he => by
    rw [(List.flatMap_eq_nil_iff.mp noChoices) e he]; decide⟩
  obtain ⟨bc,ct⟩ := prefixBounds transfer snap.run (by decide) (by decide) read
  have loaded : snap.events.length+hs.length+2 ≤ wideStartupBudget w count+(transfer).readTicks+2 := by
    rw [snap.run.deterministic_cost (by decide)] at bootTime
    rw [read.deterministic_cost (by decide)] at readTime
    omega
  have full : Within (wideStartupBudget w count+(transfer).readTicks+2+clock) 0 0 z.val.1 := by
    rw [wrap_val,within_seq]
    exact ⟨⟨bc.cost.trans (by omega),bc.length,bc.choices⟩,
      ⟨geometry.cost.trans (by rw [ct]; omega),geometry.length,geometry.choices⟩⟩
  have phase : Runs pub mac (select pinGeometry) ready saved (dispatchEvents transfer saved step.val.1) step.val.2.1 step.val.2.2 :=
    (select_iff transfer pinGeometry ready saved stable).mpr ⟨_,rfl,by simp only [positive,ite_false]; exact step.property⟩
  have value : weight pub lib ret fuel profileFront bank z.val.1 = 1 := by
    change weight pub lib ret fuel (dispatchTable wideStartup pinGeometry) bank (snap.events++(hs++dispatchEvents transfer saved step.val.1)) = 1
    rw [dispatchTable,weight_seq pub lib ret fuel snap.run (read.seq phase),weight_seq pub lib ret fuel read phase,
      weight_one pub lib ret fuel snap.run (by decide) (by decide),weight_one pub lib ret fuel read (by decide) (by decide),
      one_mul,one_mul,selector_weight pub lib ret fuel transfer stable positive step.property]
    exact pinGeometry_pathProduct lib ret fuel step.property
  have low := paths.memory step empty guess
  refine ⟨z,fun y => ?_,full,value,?_,(effects empty).2.2.2,?_⟩
  · let chosen := E.trans wrap
    exact (chosen.apply_symm_apply y).symm.trans (congrArg chosen (oneGuess (chosen.symm y)))
  · apply flat.congr
    intro i
    exact (low _ (by have := i.isLt; omega)).trans (PinClear.read clear (Pins.extendGuess empty) saved i.val i.isLt)
  · exact ⟨snap,hs,ready,saved,step,read,stable,mode,flat,core,extended,wrap_val step,low⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfileRouteSources.lean
section

/-! # Routing sources at the end of the finite processor's actual profile prefix

The copied positive header and the public geometry do not alter the original processor
inputs or broadcast fields. The finite pin initializer writes the prescribed substituted
bank. All 112 ordinary and extended frame fields are read back on this same return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction PackedHistoryCircuit
open private PinClear.read from OAI.Computability.BorderVNP.DiagonalPacketTallyBounds

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
variable (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)
local_atom "mac" => TeamSiteEvents.macros lib fuel
local_atom "loc" => Wiring.pinLayout G u ib hb sb
local_atom "f" => Wiring.transferFrame G u header dst
local_atom "fields" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local_atom "guess" => Pins.extendGuess (noPin G u ib hb sb)

set_option maxRecDepth 4000 in
/-- Obtain the public input tape, actual substitution, broadcast pointer tuple and all
112 scalar fields from the real wide-copy execution and its returning geometry memory. -/
theorem FrontReceipt.route_sources {count pinClock fresh origin : ℕ} {extension : Fin 81 → Word w}
    {bits : List Bool} {words : Fin o → ℕ} {z : Returns profileFront pub mac bank (processorMemory fields w)}
    (receipt : FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension bits pinClock fresh origin words)
    (frameEnd : (pub 0).val+112 ≤ dst) (indexStart : dst ≤ ib) (liveStart : dst ≤ hb)
    (endBank : ib+(loc).count ≤ fresh) :
    ProfileRouteInputs fields f pub guess z.val.2.2 ∧
    (∀ i : Fin 31, z.val.2.2 ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, z.val.2.2 ((pub 0).val+31+i.val) = extension i) := by
  obtain ⟨snap,hs,ready,saved,step,read,_,_,_,core,extended,_,low⟩ := receipt.source
  have binary := (G.broadcast_input u Fin.elim0 ext ib hb sb header dst snap.mem snap.input snap.fit).1
  have copy := ((readBroadcast_test f pub mac _ _ snap.frame snap.fit binary).sound read).2.2
  change readings saved = (f).copied (readings snap.mem) (f).header at copy
  have start : (fields).header.length ≤ (pub 0).val := by
    rw [Pins.ProcessorFields.header_length]
    have stride : (loc).stride = (f).stride := by
      dsimp [Pins.Layout.stride,Pins.Layout.offset,BroadcastFrame.stride,Wiring.pinLayout,Wiring.transferFrame]; omega
    rw [stride]; exact snap.fit.input
  have physical : (fields).ContainsInput saved := by
    intro i hi
    have before : i < (f).dst := by change i < dst; omega
    exact (Fin.ext ((congrFun copy i).trans ((f).copied_before _ _ i before))).trans (snap.input i hi)
  have frame : (f).At (readings pub) (readings saved) := copy.symm ▸ (f).copied_image snap.fit snap.frame _
  have separated : Pins.Separated loc := by
    constructor <;> intro x hx y hy <;> simp_all [Pins.Layout.active,Wiring.pinLayout]
  have inClear : PinClear loc 0 (fields).header.length := ⟨Or.inl (by change 0+_ ≤ ib; omega),Or.inl (by change 0+_ ≤ hb; omega)⟩
  have clear : PinClear loc (pub 0).val 112 := ⟨Or.inl (frameEnd.trans indexStart),Or.inl (frameEnd.trans liveStart)⟩
  have endAddr : (pub 0).val+112 ≤ fresh := frameEnd.trans (indexStart.trans ((Nat.le_add_right ..).trans endBank))
  have input := profileRouteInputs_of_prepared physical frame separated inClear clear
    (start.trans ((Nat.le_add_right ..).trans endAddr)) endAddr endBank low
  have keep (i : ℕ) (hi : i<112) : z.val.2.2 ((pub 0).val+i) = saved ((pub 0).val+i) :=
    (low _ ((Nat.add_lt_add_left hi _).trans_le endAddr)).trans (PinClear.read clear guess saved i hi)
  exact ⟨input,fun i => (keep i.val (by have := i.isLt; omega)).trans (core i),fun i => by
    simpa only [Nat.add_assoc] using (keep (31+i.val) (by have := i.isLt; omega)).trans
      (by simpa only [Nat.add_assoc] using extended i)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfilePublication.lean
section

/-! # Publishing the real finite candidate's delivery rows after its unique prefix

The finite bootstrap installs its ordinary demand pointer and all routing extension words.
Its guarded geometry outputs the actual network arrays and secondary controls. Two native
passes then place the immutable private data and publish the occupied seven-word requests.
The next scheduler reads the original processor rows and the same broadcast declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Crossing Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport PackedHistoryCircuit GeometryAdvice
open GeometryFrameEncoding DiagonalResidueRAM

variable {R r lit link inner n W nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank W) (lib : Fin 8 → TeamSite.Macro Q Γ nt ng)
variable (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)
variable {dim s m p C d k b o : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- On an actual accepted finite profile, run the private placement and demand scanner
in one RAM, retaining the routed inputs and cube header at their real addresses. -/
theorem FrontReceipt.publish_image (o v : ℕ) (gapIndex : 8<v) (D : Directory.Layout) (N : Network dim P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (F : CellAddressCircuit.Fields s m p C d k b Z) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F input)
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin v → Fin (2^b))
    (other : Arg → Word W) (old : Fin 81 → Word W) (start reserve gates off ell extent pinClock : ℕ)
    (headerBits : List Bool) (length : headerBits.length=L.header) :
    let a := ProfileArena.arena G L ([] : List (Word W))
    let liveCount := D.teams*D.sites
    let outputs := m*3+(RoutingOutputs.count m C D.entries liveCount+((C+(D.entries+C))+(v+o)))
    let fresh := a.next+7*D.candidates
    let origin := Allocation.dest fresh reserve gates outputs b
    let extra := Allocation.fields (controlsExtension (directoryFields old D) origin m C D.entries liveCount)
      fresh reserve gates outputs b off ell
    let ops := ProfileArena.operands G L ([] : List (Word W)) extra Fin.elim0 start u
    let pub := ops.bank (core (withDemandBase other a.next) origin m C)
    let f := G.transferFrame u L.header a.broadcastBase
    let fields := G.processorFields u Fin.elim0 ext a.ibase a.hbase a.dense
    let native := TeamSiteEvents.macros lib fuel
    let t := bases origin m C D.entries
    let pl := privateLayout a.frame origin m C D.entries D.description (controls ⟨8,gapIndex⟩).val
    ops.Fits W → D.teams = ops.layout.teams ∧ D.processors = ops.layout.processors ∧
      D.literal = ops.layout.literal ∧ D.link = ops.layout.link →
    D.DestinationBounds → 0<D.teams → 0<D.fields → D.processors≤D.sites → D.entries≤liveCount →
    D.fields-1<2^W → controlsBase origin m C D.entries liveCount+8<2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls ⟨8,gapIndex⟩).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ words : Fin outputs → ℕ, ∀ z : Returns profileFront pub native bank (processorMemory fields W),
      FrontReceipt G u ext a.ibase a.hbase a.dense L.header a.broadcastBase pub bank lib ret fuel z a.copied extra
        headerBits pinClock fresh origin words →
      Image F (siteID ∘ original) (portID ∘ live) input origin (readings z.val.2.2) →
      readings z.val.2.2 (controlsBase origin m C D.entries liveCount+8) = (controls ⟨8,gapIndex⟩).val → ∃ (es fs : List (TeamRAM.Event W)) (midReg finalReg : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs) (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid a.frame a.next rows
      Runs pub native PrivatePlacement.program z.val.2.1 z.val.2.2 es midReg mid ∧ pl.Image (readings z.val.2.2) D.entries (readings mid) ∧
      Runs pub native Directory.ISA.program midReg mid fs finalReg result ∧
      Runs pub native (.seq PrivatePlacement.program Directory.ISA.program) z.val.2.1 z.val.2.2 (es++fs) finalReg result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧ (∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u a.ibase a.hbase a.dense)) result ∧
      LocalRow.BootPins pub f extra headerBits result := by
  intro a liveCount outputs fresh origin extra ops pub f fields native t pl fit dims bounds teams positive sites originalCap fieldFit
    controlRoom cap wordRoom words z receipt img reportGap
  have base : (pub 0).val = a.frame := ops.frameBase_word _ fit
  have fr : a.frame+112 ≤ a.broadcastBase := by change a.frame+112≤a.frame+112+a.copied; omega
  have index : a.broadcastBase+L.header = a.ibase := rfl
  have last : a.ibase+a.count = a.hbase := rfl
  have limit : a.hbase+a.count = a.next := rfl
  have count : (G.pinLayout u a.ibase a.hbase a.dense).count = a.count := rfl
  have prior : a.next+7*D.candidates ≤ origin := by dsimp only [origin,fresh,Allocation.dest,Allocation.temp]; omega
  have sourceData := receipt.route_sources G u ext a.ibase a.hbase a.dense L.header a.broadcastBase pub bank lib ret fuel
    (base ▸ fr) (by omega) (by omega) (by dsimp only [fresh]; rw [count]; omega)
  obtain ⟨inputs,ordinary,extension⟩ := sourceData
  have routing := routing_frame_of_words ops (withDemandBase other a.next) (directoryFields old D) origin m C D.entries liveCount
    fresh reserve gates outputs b off ell z.val.2.2 (by omega) ordinary extension
  let upper := Directory.ISA.placementBound D t.privatePairs t.livePairs extent
  have small : upper < 2^W := by
    have bound : 32*(upper+1)^4<2^W := wordRoom
    nlinarith only [bound,Nat.zero_le (upper^4),Nat.zero_le (upper^3),Nat.zero_le (upper^2)]
  have size : D.entries<2^W ∧ D.sites<2^W ∧ D.block<2^W ∧ D.description<2^W ∧ D.fields-1<2^W := by
    dsimp only [upper,Directory.ISA.placementBound,Directory.Layout.candidates] at small; omega
  obtain ⟨head,ptr,dh⟩ := routing_directory old D routing size
  have low : a.next < 2^W := by dsimp only [controlsBase,bases] at controlRoom; omega
  obtain ⟨shape,demandBase⟩ := decoded_demand_header D ops other a.next origin m C z.val.2.2 dims fit low positive ordinary dh
  have made := img.publish_directory D N cell aux siteID edgeID portID F rep ids wireFit original live origin a.next
    (controls ⟨8,gapIndex⟩).val extent pub native z.val.2.1 z.val.2.2 head shape demandBase (by rw [ptr]; exact reportGap)
    (by rw [ptr]; exact controlRoom) (by rw [base]; omega) prior bounds teams positive sites originalCap cap wordRoom
  rw [base] at made
  obtain ⟨es,fs,midReg,finalReg,mid,p1,place,p2,joined,paid,plain⟩ := made
  refine ⟨es,fs,midReg,finalReg,mid,p1,place,p2,joined,paid,plain,?_⟩
  let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs) (Directory.ISA.placement (readings mid) t.livePairs)
  have keep := directoryPublished_low rows place ((Nat.le_add_right ..).trans prior)
  have inputLength : fields.header.length = a.frame := by
    rw [Pins.ProcessorFields.header_length]
    change r*((G.program.length+lit)+(R+1-1)*link+(G.program.length+lit)) = r*(2*(G.program.length+lit)+(R+1-1)*link)
    ring
  have pinInput : ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u a.ibase a.hbase a.dense))
      (Directory.ISA.publish mid a.frame a.next rows) := by
    apply inputs.congr
    · intro i hi; rw [inputLength] at hi; exact keep i (by omega) (by omega)
    · intro i hi; change i<a.count at hi; exact keep _ (by change a.ibase+i<a.next; omega) (by change a.ibase+i ≠ a.frame+9; omega)
    · intro j hj; rw [base]; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; exact keep _ (by omega) (by omega)
  refine ⟨pinInput,⟨pinInput.broadcast.1,pinInput.broadcast.2.1,pinInput.broadcast.2.2.2.2.2.2,fun j => ?_,fun j => ?_⟩⟩
  · have hj := j.isLt
    rw [base] at extension ⊢
    exact (keep _ (by omega) (by omega)).trans (extension j)
  · have hj := j.isLt
    have valid : j.val < L.header := hj.trans_eq length
    exact (keep _ (by change a.broadcastBase+j.val<a.next; omega) (by change a.broadcastBase+j.val ≠ a.frame+9; omega)).trans
      (receipt.headerAt j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- On an actual accepted finite profile, run the private placement and demand scanner
in one RAM, retaining the routed inputs and cube header at their real addresses. -/
theorem FrontReceipt.publish_demands (D : Directory.Layout) (N : Network dim P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (F : CellAddressCircuit.Fields s m p C d k b (S ⊕ Bool)) (source : Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin 28 → Fin (2^b)) (rest : Frame (S ⊕ Bool) (Outputs o b))
    (other : Arg → Word W) (old : Fin 81 → Word W) (start reserve gates off ell extent pinClock : ℕ)
    (headerBits : List Bool) (length : headerBits.length=L.header) :
    let a := ProfileArena.arena G L ([] : List (Word W))
    let liveCount := D.teams*D.sites
    let outputs := m*3+(RoutingOutputs.count m C D.entries liveCount+((C+(D.entries+C))+(28+o)))
    let fresh := a.next+7*D.candidates
    let origin := Allocation.dest fresh reserve gates outputs b
    let extra := Allocation.fields (controlsExtension (directoryFields old D) origin m C D.entries liveCount)
      fresh reserve gates outputs b off ell
    let ops := ProfileArena.operands G L ([] : List (Word W)) extra Fin.elim0 start u
    let pub := ops.bank (core (withDemandBase other a.next) origin m C)
    let f := G.transferFrame u L.header a.broadcastBase
    let fields := G.processorFields u Fin.elim0 ext a.ibase a.hbase a.dense
    let native := TeamSiteEvents.macros lib fuel
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let t := bases origin m C D.entries
    let pl := privateLayout a.frame origin m C D.entries D.description (controls 8).val
    ops.Fits W → D.teams = ops.layout.teams ∧ D.processors = ops.layout.processors ∧
      D.literal = ops.layout.literal ∧ D.link = ops.layout.link →
    D.DestinationBounds → 0<D.teams → 0<D.fields → D.processors≤D.sites → D.entries≤liveCount →
    D.fields-1<2^W → controlsBase origin m C D.entries liveCount+8<2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls 8).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ z : Returns profileFront pub native bank (processorMemory fields W),
      FrontReceipt G u ext a.ibase a.hbase a.dense L.header a.broadcastBase pub bank lib ret fuel z a.copied extra
        headerBits pinClock fresh origin words → ∃ (es fs : List (TeamRAM.Event W)) (midReg finalReg : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs) (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid a.frame a.next rows
      Runs pub native PrivatePlacement.program z.val.2.1 z.val.2.2 es midReg mid ∧ pl.Image (readings z.val.2.2) D.entries (readings mid) ∧
      Runs pub native Directory.ISA.program midReg mid fs finalReg result ∧
      Runs pub native (.seq PrivatePlacement.program Directory.ISA.program) z.val.2.1 z.val.2.2 (es++fs) finalReg result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧ (∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u a.ibase a.hbase a.dense)) result ∧
      LocalRow.BootPins pub f extra headerBits result := by
  intro a liveCount outputs fresh origin extra ops pub f fields native words t pl fit dims bounds teams positive sites originalCap fieldFit
    controlRoom cap wordRoom z receipt
  obtain ⟨img,_,control⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input origin z.val.2.2 width receipt.rows
  exact FrontReceipt.publish_image G L u ext bank lib ret fuel o 28 (by decide) D N cell aux siteID edgeID portID F
    ((withSewnFields source).eval input) rep ids wireFit original live controls other old start reserve gates off ell extent
    pinClock headerBits length fit dims bounds teams positive sites originalCap fieldFit controlRoom cap wordRoom words z receipt img (control 8)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfileSlottedFrame.lean
section

/-! # Slotted writer operands on the true finite-field processor's prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs

private theorem pin_frame_of_core {w : ℕ} (B : PacketOperands) (other : Arg → Word w)
    (m : Memory w) (fitted : B.Fits w)
    (read : ∀ j : Fin 31, m (((B.bank other) 0).val+j.val)=(B.bank other) (Fin.ofNat 32 (j.val+1))) :
    Pins.Frame B.layout (readings (B.bank other)) (readings m) := by
  let pub := B.bank other
  have atWord (j : ℕ) (hj : j<31) : frameField (readings pub) (readings m) j = frameField
      (fun _ => 0) (operand pub) j := by
    simpa only [frameField,readings,operand,Nat.zero_add,pub] using congrArg Fin.val (read ⟨j,hj⟩)
  have p := (B.packetFrame other fitted).pins
  exact ⟨(atWord 0 (by decide)).trans p.team,(atWord 1 (by decide)).trans p.teams,
    (atWord 2 (by decide)).trans p.processors,(atWord 3 (by decide)).trans p.literal,
    (atWord 4 (by decide)).trans p.link,(atWord 21 (by decide)).trans p.ibase,
    (atWord 22 (by decide)).trans p.hbase,(atWord 23 (by decide)).trans p.width,
    (atWord 24 (by decide)).trans p.starbase⟩

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 5000 in
/-- Read the actual pin frame, five native schedule pointers and three writer
pointers on the intermediate private-placement memory of any finite exterior.
Only the immutable scalar choices are common between different exteriors. -/
theorem FrontReceipt.slotted_frame (task : SignedTaskArena.Layout) (D : Directory.Layout)
    (other : Arg → Word w) (extra : Fin 81 → Word w) (start pinClock fresh origin gap : ℕ)
    (headerBits : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let params := core (withDemandBase (task.routeBank A.frame other) A.next) origin task.cube.cables task.cube.cells
    let pub := B.bank params
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let pl := privateLayout A.frame origin task.cube.cables task.cube.cells D.entries D.description gap
    B.Fits w → A.next ≤ fresh → A.next ≤ origin → A.next < 2^w → task.cube.stop < 2^w →
    (extra 41).val=task.cube.hostDirectory →
    ∀ (z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory fields w)),
      FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
        headerBits pinClock fresh origin words →
      ∀ placed : Memory w, pl.Image (readings z.val.2.2) D.entries (readings placed) →
      Pins.Frame B.layout (readings pub) (readings placed) ∧
      (∀ count, TablePointers (task.cube.table A.frame count) (readings placed)) ∧
      readings placed ((pub 0).val+8)=A.next ∧ readings placed ((pub 0).val+12)=task.cube.records ∧
      readings placed ((pub 0).val+72)=task.cube.hostDirectory := by
  intro A B params pub fields pl fitted freshLo originLo nextFit cubeFit host z receipt placed place
  have frame : (pub 0).val=A.frame := B.frameBase_word _ fitted
  have broadcast : A.frame+112 ≤ A.broadcastBase := by change A.frame+112 ≤ A.frame+112+A.copied; omega
  have lo : A.broadcastBase+L.header=A.ibase := rfl
  have endLo : A.ibase+A.count ≤ A.next := by change A.ibase+A.count ≤ A.ibase+A.count+A.count; omega
  have high : A.ibase ≤ A.hbase := Nat.le_add_right ..
  obtain ⟨_,hw,he⟩ := receipt.route_sources G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank
    lib ret fuel (frame ▸ broadcast) (by omega) (by omega) (endLo.trans freshLo)
  have low (j : ℕ) (hj : j<112) : placed ((pub 0).val+j) = z.val.2.2 ((pub 0).val+j) := by
    apply Fin.ext
    apply private_before_ends place
    dsimp only [bases]; omega
  have ordinary (j : Fin 31) := (low j.val (by have := j.isLt; omega)).trans (hw j)
  have pointers (c : ℕ) : TablePointers (task.cube.table A.frame c) (readings placed) := by
    apply pinnedTablePointers task B A.frame c other origin task.cube.cables task.cube.cells placed cubeFit
    intro i hi
    have lt : i<31 := by simp at hi; omega
    have raw := ordinary ⟨i,lt⟩
    rw [frame] at raw
    convert raw using 1
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  have raw : (pub 9).val=A.next := Nat.mod_eq_of_lt nextFit
  have rawAt := congrArg Fin.val (ordinary (8 : Fin 31))
  have hostAt := congrArg Fin.val (he (41 : Fin 81))
  change (z.val.2.2 ((pub 0).val+31+41)).val=(extra 41).val at hostAt
  refine ⟨pin_frame_of_core B params placed fitted ordinary,pointers,rawAt.trans raw,?_,?_⟩
  · rw [frame]; exact (pointers 0).records
  · exact (congrArg Fin.val (low 72 (by decide))).trans (by rw [←host]; exact hostAt)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfileSlottedNetwork.lean
section

/-! # Genuine seven-word receiving slots on a finite candidate's selected network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical

private theorem private_size_le {C E : ℕ} {A : Type*} [Fintype A] (sc : A → Fin C) (sw : A → ℕ)
    (old : Fin E → Fin C) (gap desc : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim (Sum.elim sc id) old)
      (Sum.elim (Sum.elim sw (fun _ : Fin C => gap)) (fun _ : Fin E => desc)) c ≤
        DataSlabs.size sc sw c+gap+E*desc := by
  let cell := Sum.elim sc (id : Fin C → Fin C)
  let width := Sum.elim sw (fun _ : Fin C => gap)
  change DataSlabs.size (Sum.elim cell old) (Sum.elim width (fun _ => desc)) c ≤ _
  rw [←reservedSize sc sw gap c]
  change (∑ i : (A ⊕ Fin C) ⊕ Fin E, if Sum.elim cell old i = c then Sum.elim width (fun _ => desc) i else 0) ≤ _
  rw [Fintype.sum_sum_type]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin E, desc := Finset.sum_le_sum fun i _ => by
      simp only [Sum.elim_inr]
      by_cases h : old i = c <;> simp [h]
    _ = E*desc := by simp

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
/-- At a reached finite profile, derive all writer operands from actual network
representation, geometry output and native private placement. The slot model includes
the report gap and every retained original private description. -/
noncomputable def FrontReceipt.slottedNetwork {D s p depth k b : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block)
    (other : Arg → Word w) (extra : Fin 81 → Word w) (start pinClock fresh origin gap : ℕ)
    (headerBits : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let pub := B.bank (core (withDemandBase (task.routeBank A.frame other) A.next) origin task.cube.cables task.cube.cells)
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let pl := privateLayout A.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → A.next ≤ fresh → A.next ≤ origin → A.next < 2^w → task.cube.stop < 2^w →
    (extra 41).val=task.cube.hostDirectory → A.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=R+1 → dir.processors=r → dir.literal=G.program.length+lit → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ task.cube.cellStride) →
    ∀ (z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory fields w)),
      FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
        headerBits pinClock fresh origin words →
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings z.val.2.2) →
      pl.Fits w (readings z.val.2.2) →
      ∀ mid : Memory w, pl.Image (readings z.val.2.2) dir.entries (readings mid) →
      SlottedWriter task.cube dir (ISA.placement (readings mid) pl.raw) (ISA.placement (readings mid) lo)
        B.layout pub mid A.next (Sum.elim sc (cell ∘ original)) (numbered si)
        (Sum.elim sw (fun _ => dir.description)) := by
  intro A B pub fields pl lo sc sw si fits freshLo originLo nextFit cubeFit host rawRoom dt dp dl active
    tail bound cap z receipt img fit mid place
  have pointers := receipt.slotted_frame G L u ext bank lib ret fuel task dir other extra start pinClock
    fresh origin gap headerBits words fits freshLo originLo nextFit cubeFit host z mid place
  have placed := img.networkPlacement N cell aux siteID edgeID portID F net ids wireFit dir original live liveWidth
    A.frame origin gap (readings z.val.2.2) (readings mid) place fit
  have sep := task.cube.separated
  have headLow : task.cube.header.header ≤ task.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase; omega
  have upto : A.next ≤ task.cube.pairBase := by omega
  have ht : B.layout.stride=A.stride := by
    dsimp only [B,ProfileArena.operands,operandsAtSite,Wiring.pinLayout,A,ProfileArena.arena,Pins.Layout.stride,
      Pins.Layout.offset,StartupArena.stride]
    omega
  have lower : A.frame+112 ≤ A.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  refine ⟨pointers.1,pointers.2.2,?_,?_,dt,active,tail,Nat.zero_lt_succ _,dp,dl,?_,?_,placed,bound,?_⟩
  · have base : (pub 0).val=A.frame := B.frameBase_word _ fits
    rw [base]; exact lower
  · have len := dir.directory_length_le (ISA.placement (readings mid) pl.raw) (ISA.placement (readings mid) lo)
    omega
  · rw [ht]; exact (show r*A.stride ≤ A.next by change A.frame ≤ A.next; omega).trans upto
  · change A.ibase+A.count ≤ task.cube.pairBase
    exact (show A.ibase+A.count ≤ A.next by unfold StartupArena.next StartupArena.hbase; omega).trans upto
  · intro c
    apply (private_size_le _ _ _ gap dir.description c).trans
    simpa only [dataSlabs_size] using cap c

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfilePublishedLabels.lean
section

/-! # The actual label chooser on a published finite-field directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {w : ℕ}

/-- Every occupied natural descriptor from the slotted writer is encoded
without wrapping, by its own real key and the size of that key's cell. -/
theorem slotted_row_words {a : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (write : SlottedWriter a D pp lp pins pub mid base cell id width)
    (teams : D.teams ≤ 2^w) (procs : D.processors ≤ 2^w) (fields : D.fields ≤ 2^w)
    (literal : D.literal<2^w) (cells : a.cells ≤ 2^w) (stride : a.cellStride ≤ 2^w) :
    ∀ i : Fin (D.directory pp lp).length,∀ j ∈ (D.directory pp lp)[i.val].words,j<2^w := by
  apply D.populated_words_fit_of_slabs pp lp write.destinations write.fields write.tailRoom teams procs fields literal
  · intro key
    rw [write.placement.entry]
    exact (cell (write.placement.key key)).isLt.trans_le cells
  · intro key
    rw [write.placement.entry,←write.placement.width_eq]
    exact (DataSlabs.base_end_le cell id width (write.placement.key key)).trans ((write.slabs _).trans stride)

/-- The public cells, cable endpoints and receiving rows read by the
actual chooser after publication. The equivalence of cell IDs is the
canonical cast by the computed count, so separate exterior runs can use it. -/
theorem slotted_label_placement {D s t d k b : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin t)
    (F : Fields s a.cables t a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (widthFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w) :
    let head := (pub 0).val
    let h := privateLayout head origin a.cables a.cells dir.entries dir.description gap
    let tables := bases origin a.cables a.cells dir.entries
    let pp := ISA.placement (readings mid) h.raw
    let lp := ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let m := readings (ISA.publish mid head base rows)
    let l := LabelIndex.layout head m
    ∀ {I : Type*} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins},
    SlottedWriter a dir pp lp pins pub mid base sc sid sw →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before) →
    h.Image (readings before) dir.entries (readings mid) → h.Fits w (readings before) →
    Header head origin a.cables a.cells dir.entries (readings before) →
    base+7*dir.candidates ≤ origin → origin < 2^w →
    dir.teams ≤ 2^w → dir.processors ≤ 2^w → dir.fields ≤ 2^w → dir.literal<2^w →
    a.cells ≤ 2^w → a.cellStride ≤ 2^w →
    ∃ (count : l.cells=a.cells) (ep : Endpoints l m) (edges : N.CrossingEdge cell ↪ Fin l.cableCount)
      (del : Fin rows.length ≃ Fin l.deliveryCount) (recv : Fin rows.length → Fin a.cells),
      (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding) := by
  intro head h tables pp lp rows m l I _ sc sid sw pins write img placed fit headWords span hi
    teams procs fields literal cells stride
  have num : rows.length ≤ dir.candidates := dir.directory_length_le pp lp
  have low := write.rawStart
  change head+112 ≤ base at low
  have early : head+11 < origin := by omega
  have src : readings before (head+8)=base :=
    (private_before_ends placed _ (by dsimp [bases]; omega)).symm.trans write.pointers.1
  obtain ⟨ca,cc,de,rc,cn⟩ := chooser_header (readings before) mid rows headWords src early (by omega) placed (by omega)
  change l.cables=origin at ca
  change l.cableCount=a.cables at cc
  change l.deliveries=base at de
  change l.deliveryCount=rows.length at rc
  change l.cells=a.cells at cn
  let named : LabelIndex.Layout := {l with cables:=origin,cableCount:=a.cables,deliveries:=base,deliveryCount:=rows.length,cells:=a.cells}
  have same : named=l := by dsimp only [named]; rw [←ca,←cc,←de,←rc,←cn]
  obtain ⟨recv,atCell,ep,del,matchRows⟩ := after_private_placement named N cell aux siteID edgeID portID F x net ids
    wireFit hk widthFit positive dir original live liveWidth write.destinations head gap (readings before) mid
    img placed fit rfl (by change head+9<origin; omega) (by change head+9<base; omega)
    (Or.inr (by change base+7*rows.length ≤ origin; omega)) (slotted_row_words write teams procs fields literal cells stride)
  let witness (v : LabelIndex.Layout) := ∃ (count : v.cells=a.cells) (ep : Endpoints v m)
    (edges : N.CrossingEdge cell ↪ Fin v.cableCount) (del : Fin rows.length ≃ Fin v.deliveryCount)
    (recv : Fin rows.length → Fin a.cells), (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables v m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding)
  exact (congrArg witness same).mp ⟨rfl,ep,CableTriples.wireOrd N cell edgeID,del,recv,atCell,matchRows⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfileCommonLabels.lean
section

/-! # One common delivery traffic array across positive finite exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM Crossing RoutingISA RoutingISA.Evaluator Packing.Directory
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

private theorem transfer_rows {D C : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (r q : List Row) (same : r=q) (dest : Fin r.length → Fin C)
    (named : ∀ i,(dest i).val=r[i.val].cell) (l : LabelIndex.Layout) (m : ℕ → ℕ)
    (cn : l.cells=C) (ep : Endpoints l m) :
    (∃ (count : l.cells=C) (endpoints : Endpoints l m) (edges : N.CrossingEdge cell ↪ Fin l.cableCount)
      (data : Fin q.length ≃ Fin l.deliveryCount) (recv : Fin q.length → Fin C),
      (∀ i,(recv i).val=q[i.val].cell) ∧ RowPlacement (networkRows N cell recv (fun i => q[i.val].width))
        (fromTables l m endpoints) (finCongr count.symm) (edges.sumMap data.toEmbedding)) →
    ∃ (edges : N.CrossingEdge cell ↪ Fin l.cableCount) (data : Fin r.length ≃ Fin l.deliveryCount),
      RowPlacement (networkRows N cell dest (fun i => r[i.val].width)) (fromTables l m ep)
        (finCongr cn.symm) (edges.sumMap data.toEmbedding) := by
  subst q
  rintro ⟨_,_,edges,data,recv,atCell,placed⟩
  have eq : dest=recv := funext fun i => Fin.ext ((named i).trans (atCell i).symm)
  exact ⟨edges,data,eq.symm ▸ placed⟩

/-- From the actual publication certificates on arbitrary team/exterior
pairs, obtain a single canonical delivery domain, receiver, width and
slot key. The count casts are the ones consumed by the native group scheduler. -/
theorem common_published_labels {D C : ℕ} {P T I : Type*} {bits : P → ℕ} [Fintype I]
    (N : Network D P bits) (cell : N.Site → Fin C) (dir : Packing.Directory.Layout) (ref : T)
    (pp lp : T → ℕ → ℕ × ℕ) (sc : I → Fin C) (id : I ↪ ℕ) (sw : I → ℕ)
    (place : ∀ u, BankPlacement dir (pp u) (lp u) I sc id sw)
    (keys : ∀ u k,(place u).key k=(place ref).key k) (bounds : dir.DestinationBounds)
    (l : T → LabelIndex.Layout) (m : T → ℕ → ℕ) (count : ∀ u,(l u).cells=C) (ep : ∀ u, Endpoints (l u) (m u)) :
    let rows := fun u => dir.directory (pp u) (lp u)
    (∀ u, ∃ (n : (l u).cells=C) (endpoints : Endpoints (l u) (m u))
      (e : N.CrossingEdge cell ↪ Fin (l u).cableCount) (a : Fin (rows u).length ≃ Fin (l u).deliveryCount)
      (v : Fin (rows u).length → Fin C), (∀ i,(v i).val=(rows u)[i.val].cell) ∧
        RowPlacement (networkRows N cell v (fun i => (rows u)[i.val].width)) (fromTables (l u) (m u) endpoints)
          (finCongr n.symm) (e.sumMap a.toEmbedding)) →
    ∃ (dest : Fin (rows ref).length → Fin C) (edges : ∀ u,N.CrossingEdge cell ↪ Fin (l u).cableCount)
      (data : ∀ u,Fin (rows ref).length ↪ Fin (l u).deliveryCount), ∀ u,
      RowPlacement (networkRows N cell dest (fun i => (rows ref)[i.val].width)) (fromTables (l u) (m u) (ep u))
        (finCongr (count u).symm) ((edges u).sumMap (data u)) := by
  intro rows placed
  obtain ⟨_,_,_,_,dest,base,_⟩ := placed ref
  have same (u : T) : rows ref = rows u := ((place u).directory_eq (place ref) (keys u) bounds).symm
  choose e a localRows using fun u => transfer_rows N cell (rows ref) (rows u) (same u) dest base (l u) (m u)
    (count u) (ep u) (placed u)
  exact ⟨dest,e,fun u => (a u).toEmbedding,localRows⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfilePinnedHeaders.lean
section

/-! # The finite candidate's common routing, geometry and cube frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM CubeHeaderInstall

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 4500 in
/-- One concrete wide extension supplies both the geometry output schema and
the true native cube-table pointers, including the host bank at word 72. -/
theorem FrontReceipt.routing_headers (task : SignedTaskArena.Layout) (D : Directory.Layout)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (raw subt start clock fresh origin profile gates outputs width off ell : ℕ)
    (hdr : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let extra := signedProfileExtension task old D origin task.cube.cables task.cube.cells raw u.val subt
      fresh profile gates outputs width off ell
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let other' := withDemandBase (task.routeBank A.frame other) A.next
    let pub := B.bank (core other' origin task.cube.cables task.cube.cells)
    let F := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    B.Fits w → A.next ≤ fresh → A.next < 2^w → task.cube.stop < 2^w →
    controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+8 < 2^w →
    ∀ z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory F w),
    FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
      hdr clock fresh origin words →
      (pub 0).val=A.frame ∧ (extra 41).val=task.cube.hostDirectory ∧
      Header A.frame origin task.cube.cables task.cube.cells D.entries (readings z.val.2.2) ∧
      readings z.val.2.2 (A.frame+92)=controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites) ∧
      readings z.val.2.2 (A.frame+8)=A.next := by
  intro A extra B other' pub F fitted reserve small room control z receipt
  have frame : (pub 0).val=A.frame := B.frameBase_word _ fitted
  have fr : A.frame+112 ≤ A.broadcastBase := by change A.frame+112 ≤ A.frame+112+A.copied; omega
  have ib : A.broadcastBase+L.header=A.ibase := rfl
  have hb : A.ibase+A.count=A.hbase := rfl
  have nx : A.hbase+A.count=A.next := rfl
  obtain ⟨_,ordinary,extended⟩ := receipt.route_sources G u ext A.ibase A.hbase A.dense L.header
    A.broadcastBase pub bank lib ret fuel (frame ▸ fr) (by omega) (by omega) (by change A.ibase+A.count ≤ fresh; omega)
  let prev := pinFields (task.extension raw u.val subt old) (Allocation.stop fresh profile gates outputs width w)
    task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
    (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
  have before := routing_frame_of_words B other' (directoryFields prev D) origin task.cube.cables task.cube.cells D.entries
    (D.teams*D.sites) fresh profile gates outputs width off ell z.val.2.2 (by omega) ordinary (fun i => by
      rw [extended i]; exact congrFun (signedProfileExtension_geometry ..) i)
  have hostFit : task.cube.hostDirectory<2^w := by
    have ord := task.cube.writer_order
    omega
  have get : (extra 41).val=task.cube.hostDirectory := by
    rw [show extra 41=task.extension raw u.val subt old 41 from signedProfileExtension_taskWord task old D origin task.cube.cables task.cube.cells raw u.val subt fresh profile gates outputs width off ell 41 (by decide)]
    rw [task.extension_cube raw u.val subt old 41 (by decide)]
    exact Nat.mod_eq_of_lt hostFit
  have rawAt := congrArg Fin.val (ordinary (8 : Fin 31))
  have arg : (pub 9).val=A.next := Nat.mod_eq_of_lt small
  exact ⟨frame,get,frame ▸ before.header,frame ▸ before.control,frame ▸ rawAt.trans arg⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfilePublishedWriter.lean
section

/-! # Slotted writer and chooser returned by the actual finite publication program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank GeometryAdvice DiagonalResidueRAM CubeHeaderInstall
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {R r lit link inner n w nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2500000 in
/-- For every actual accepted field profile, execute the two publication passes
on its own native memory, yielding the complete writer input and the corresponding
physical chooser placement, on exactly the same private placement return. -/
theorem FrontReceipt.published_writer {D s p depth k b v : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (hk : k ≤ b) (widthFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t,bits (live t)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (gapIndex : 8<v) (controls : Fin v → Fin (2^b))
    (raw subt o start clock profile gates off ell : ℕ) (hdr : List Bool) (len : hdr.length=L.header) :
    let a := task.cube
    let A := ProfileArena.arena G L ([] : List (Word w))
    let outputs := a.cables*3+(RoutingOutputs.count a.cables a.cells dir.entries (dir.teams*dir.sites)+
      ((a.cells+(dir.entries+a.cells))+(v+o)))
    let fresh := A.next+7*dir.candidates
    let origin := Allocation.dest fresh profile gates outputs b
    let extra := signedProfileExtension task old dir origin a.cables a.cells raw u.val subt fresh profile gates outputs b off ell
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let params := core (withDemandBase (task.routeBank A.frame other) A.next) origin a.cables a.cells
    let pub := B.bank params
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let mac := TeamSiteEvents.macros lib fuel
    let f := G.transferFrame u L.header A.broadcastBase
    let h := privateLayout A.frame origin a.cables a.cells dir.entries dir.description (controls ⟨8,gapIndex⟩).val
    let tables := bases origin a.cables a.cells dir.entries
    let sc := Sum.elim (fun j : SuppliedWord N cell => j.1) (id : Fin a.cells → Fin a.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin a.cells => (controls ⟨8,gapIndex⟩).val)
    let si := reserveID (C:=a.cells) (suppliedID N cell edgeID portID)
    B.Fits w → A.next < 2^w → a.stop < 2^w → fresh ≤ a.header.header →
    controlsBase origin a.cables a.cells dir.entries (dir.teams*dir.sites)+8<2^w →
    dir.teams=R+1 → dir.processors=r → dir.literal=G.program.length+lit → dir.link=link →
    dir.DestinationBounds → 0<dir.fields → dir.processors≤dir.sites → dir.entries≤dir.teams*dir.sites →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
    (∀ c, suppliedSize N cell c+(controls ⟨8,gapIndex⟩).val+dir.entries*dir.description ≤ a.cellStride) →
    ISA.wordBound (ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride)<2^w →
    a.cells ≤ 2^w → ∀ words : Fin outputs → ℕ, ∀ z : Returns profileFront pub mac bank (processorMemory fields w),
    FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
      hdr clock fresh origin words →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings z.val.2.2) →
    readings z.val.2.2 (controlsBase origin a.cables a.cells dir.entries (dir.teams*dir.sites)+8)=(controls ⟨8,gapIndex⟩).val →
    ∃ (es fs : List (TeamRAM.Event w)) (mr fr : Bank w) (mid : Memory w),
      let pp := ISA.placement (readings mid) h.raw
      let lp := ISA.placement (readings mid) tables.livePairs
      let rows := dir.directory pp lp
      let out := ISA.publish mid A.frame A.next rows
      let lab := LabelIndex.layout A.frame (readings out)
      Runs pub mac PrivatePlacement.program z.val.2.1 z.val.2.2 es mr mid ∧
      h.Image (readings z.val.2.2) dir.entries (readings mid) ∧ h.Fits w (readings z.val.2.2) ∧
      Runs pub mac ISA.program mr mid fs fr out ∧
      Runs pub mac (.seq PrivatePlacement.program ISA.program) z.val.2.1 z.val.2.2 (es++fs) fr out ∧
      traceCost (es++fs) ≤ deliveryScanTicks dir.entries dir.teams dir.sites ∧
      (∀ e∈es++fs,e.choices=[] ∧ e.sign=.plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u A.ibase A.hbase A.dense)) out ∧
      LocalRow.BootPins pub f extra hdr out ∧
      (∃ writer : SlottedWriter a dir pp lp B.layout pub mid A.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      ∃ (count : lab.cells=a.cells) (ep : Endpoints lab (readings out))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin a.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings out) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding) := by
  intro a A outputs fresh origin extra B params pub fields mac f h tables sc sw si fitted nextFit cubeFit
    headerFloor control dt dp dl dlink bounds fieldsPos procs entries tail cellRoom wordRoom cells words z receipt img gap
  let prev := pinFields (task.extension raw u.val subt old) (Allocation.stop fresh profile gates outputs b w)
    a.header.d (a.n+1) (a.h*a.b) a.header.blocks profile (declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
  have geom : extra=Allocation.fields (controlsExtension (directoryFields prev dir) origin a.cables a.cells dir.entries
      (dir.teams*dir.sites)) fresh profile gates outputs b off ell := signedProfileExtension_geometry ..
  have fd : fresh ≤ origin := by dsimp only [origin,Allocation.dest,Allocation.temp]; omega
  have nf : A.next ≤ fresh := Nat.le_add_right ..
  have ht : dir.teams ≤ 2^w := by rw [dt]; exact (fitted B.layout.teams (by simp [PacketOperands.values])).le
  have hp : dir.processors ≤ 2^w := by rw [dp]; exact (fitted B.layout.processors (by simp [PacketOperands.values])).le
  have hl : dir.literal < 2^w := by rw [dl]; exact fitted B.layout.literal (by simp [PacketOperands.values])
  have small : ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride < 2^w := by
    let v := ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride
    change 32*(v+1)^4 < 2^w at wordRoom
    nlinarith only [wordRoom,Nat.zero_le (v^4),Nat.zero_le (v^3),Nat.zero_le (v^2)]
  have wide : tables.livePairs<2^w ∧ a.cellStride<2^w := by dsimp only [ISA.placementBound] at small; omega
  have hf : dir.fields ≤ 2^w := by
    have count := bounds.fields
    have two : 2 ≤ 2^w := by
      dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense] at nextFit
      omega
    omega
  obtain ⟨base,host,head,controlAt,_⟩ := receipt.routing_headers G L u ext bank lib ret fuel task dir other old raw subt
    start clock fresh origin profile gates outputs b off ell hdr words fitted nf nextFit cubeFit control z
  have primary : A.frame+92<2^w := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense] at nextFit
    omega
  have ready := img.privateFit N cell aux siteID edgeID portID F net ids wireFit original (live ∘ finProdFinEquiv.symm)
    A.frame origin dir.description (controls ⟨8,gapIndex⟩).val (readings z.val.2.2) primary (by rw [controlAt]; exact control)
    wide.1 (fun c => (cellRoom c).trans_lt wide.2)
  have receipt' := receipt
  rw [geom] at receipt'
  obtain ⟨es,fs,mr,fr,mid,first,placed,second,joined,paid,ordinary,source,boot⟩ :=
    FrontReceipt.publish_image G L u ext bank lib ret fuel o v gapIndex dir N cell aux siteID edgeID portID F x net ids wireFit
      original (live ∘ finProdFinEquiv.symm) controls (task.routeBank A.frame other) prev start profile gates off ell
      a.cellStride clock hdr len fitted ⟨dt,dp,dl,dlink⟩ bounds (dt ▸ Nat.zero_lt_succ R) fieldsPos procs entries
      (by omega) control cellRoom wordRoom words z receipt' img gap
  rw [←geom] at boot
  let W := receipt.slottedNetwork G L u ext bank lib ret fuel task dir N cell aux siteID edgeID portID F x net
    ids wireFit original live liveWidth other extra start clock fresh origin (controls ⟨8,gapIndex⟩).val hdr words fitted nf
    (nf.trans fd) nextFit cubeFit host headerFloor dt dp dl fieldsPos tail bounds cellRoom z img ready mid placed
  refine ⟨es,fs,mr,fr,mid,first,placed,ready,second,joined,paid,ordinary,source,boot,⟨W,fun key => by cases key <;> rfl⟩,?_⟩
  have labels := slotted_label_placement a dir N cell aux siteID edgeID portID F x net ids wireFit hk widthFit positive
    original live liveWidth pub A.next origin (controls ⟨8,gapIndex⟩).val z.val.2.2 mid W img
    (base ▸ placed) (base ▸ ready) (base ▸ head) fd (by dsimp only [controlsBase,bases] at control; omega)
    ht hp hf hl cells wide.2.le
  rw [←base]
  exact labels

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPinnedRawInput.lean
section

/-! # Computing the raw finite schedule inputs from the reached publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader VPVNP.BurstRAM
open PackedHistoryCircuit RoutingOutputs

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {R r lit link inner n w nt ng o : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
    (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
    (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
    (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

local_atom "wf" => Wiring.transferFrame G u header dst
local_atom "pf" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local_atom "mc" => TeamSiteEvents.macros lib fuel

/-- The actual returning geometry processor retains the copied bit string,
all signed extension words, and the native team ID before private placement.
These are the inputs to the label-arena bound on the published table. -/
theorem FrontReceipt.geometry_boot {count pinClock fresh origin : ℕ} {extension : Fin 81 → Word w}
    {copy : List Bool} {words : Fin o → ℕ} {z : Returns profileFront pub mc bank (processorMemory pf w)}
    (receipt : FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension copy pinClock fresh origin words)
    (frameEnd : (pub 0).val+112 ≤ dst) (indexStart : dst ≤ ib) (liveStart : dst ≤ hb)
    (endBank : ib+(G.pinLayout u ib hb sb).count ≤ fresh) :
    BootPins pub wf extension copy z.val.2.2 := by
  obtain ⟨inputs,_,read⟩ := receipt.route_sources G u ext ib hb sb header dst pub bank lib ret fuel
    frameEnd indexStart liveStart endBank
  exact ⟨inputs.broadcast.1,inputs.broadcast.2.1,inputs.broadcast.2.2.2.2.2.2,read,receipt.headerAt⟩

end FiniteDiagonal

namespace RoutingISA.Evaluator

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader VPVNP.BurstRAM
open PackedHistoryCircuit RoutingOutputs FiniteDiagonal

variable {W e s n d k b : ℕ} {pub : Arg → Word W} {f : BroadcastFrame} (task : SignedTaskArena.Layout)
    (old : Fin 81 → Word W) (dir : Directory.Layout)
    (fresh gates outputs width off ell raw team subtotal : ℕ) (historyBits : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (R X origin next gap : ℕ) (start mid : Memory W)
    {P : Type} [Fintype P] {bits : P → ℕ} (N : Network e P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables n task.cube.cells d k b σ) {x : σ → Bool}
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)

local_atom "a" => SignedTaskArena.Layout.cube task
local_atom "frame" => (pub 0).val
local_atom "addr" => controlsBase origin (a).cables (a).cells dir.entries (dir.teams*dir.sites)
local_atom "q" => privateLayout frame origin (a).cables (a).cells dir.entries dir.description gap
local_atom "t" => bases origin (a).cables (a).cells dir.entries
local_atom "pp" => Directory.ISA.placement (readings mid) (q).raw
local_atom "lp" => Directory.ISA.placement (readings mid) (t).livePairs
local_atom "rows" => dir.directory pp lp
local_atom "after" => Directory.ISA.publish mid frame next rows
local_atom "prev" => routingExtension (task.extension raw team subtotal old) dir origin (a).cables (a).cells
local_atom "extra" => signedProfileExtension task old dir origin (a).cables (a).cells raw team subtotal fresh historyBits.length gates outputs width off ell
local_atom "copy" => padded (spelling (historyBits++DeclarationBits.spelling word) claims) pad

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- After the reached private table and seven-word publication, the header
addresses, chooser rows and the two physical cube-buffer operands meet the
scheduler input predicate even on an incorrect declaration. -/
theorem SlottedWriter.signed_pinned_input
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (small : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (hb : b ≤ W) (positive : 0<(a).cells)
    (block : ∀ key, bits (live key)=dir.block) (destinations : dir.DestinationBounds)
    (fields : 0 < dir.fields) (tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {pins : Pins.Layout} {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {id : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter a dir pp lp pins pub mid next host id size)
    (beforeBoot : BootPins pub f extra copy start) (publishedBoot : BootPins pub f extra copy after)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (hdr : Header frame origin (a).cables (a).cells dir.entries (readings start))
    (demand : readings start (frame+8)=next) (pointer : readings start (frame+92)=addr)
    (controls : ∀ i : Fin 28, readings start (addr+i.val)=task.controls i.val)
    (prior : frame+112 ≤ next) (front : frame+112 ≤ f.dst) (copied : f.dst+(copy).length ≤ next)
    (span : next+7*dir.candidates ≤ origin) (endCables : origin+(a).cables*3 ≤ (a).publicBase)
    (placed : (q).Image (readings start) dir.entries (readings mid)) (fit : (q).Fits W (readings start))
    (dims : dir.teams≤2^W ∧ dir.processors≤2^W ∧ dir.fields≤2^W ∧ dir.literal<2^W ∧
      (a).cells≤2^W ∧ (a).cellStride≤2^W) (count : (rows).length<2^W)
    (shape : (a).header=geometryInputs fresh historyBits.length gates outputs width W (a).header.d (a).n (a).header.blocks (a).b (a).h (a).s)
    (secondary : addr+10 < (a).header.header) (two : 2 ≤ (a).header.d)
    (replay : (a).ReplayRoom W frame) (teamCount : f.teams=R+1) (teamArena : (a).teams=R+1)
    (budget : (prev 0).val=X) (million : 1000000 < 2^W) (scaled : 1000000*X*(R+1) < 2^W)
    (processors : 0 < dir.processors) (payload : 0 < dir.block) (fieldsMax : dir.fields≤2)
    (rawSpace : 1000000*((a).stop+3*dir.teams*(dir.processors*dir.literal))+2*(a).stop < 2^W)
    (records : (rows).length+(a).header.d.choose 2 ≤ (a).maxRows)
    (envelope : LabelIndex.wordEnvelope (a).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^W) :
    SignedPrep.PinnedRawInput (ar := task.cube) (D := dir) («pp» := pp) («lp» := lp) (pub := pub)
      (slotted := mid) (base := next) f prev fresh gates outputs width off ell addr historyBits claims pad word R X := by
  have hlen := dir.directory_length_le pp lp
  have room : next+7*(rows).length ≤ origin := (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hlen) next).trans span
  have geo : origin ≤ addr := by simp [controlsBase,bases]; omega
  have low : next ≤ origin := (Nat.le_add_right ..).trans span
  have numbers := slotted_row_words writer dims.1 dims.2.1 dims.2.2.1 dims.2.2.2.1 dims.2.2.2.2.1 dims.2.2.2.2.2
  have lab := labelPrefixFits_published a prev fresh historyBits.length gates outputs width off ell start mid beforeBoot
    N cell aux siteID edgeID portID F net ids small hk hb positive dir original live block destinations fields tails
    origin next gap img hdr demand prior copied (.inl (by omega)) endCables
    (by have h := replay.primary; omega) replay.alphabet replay.stopFit envelope placed fit room count numbers
  obtain ⟨_,_,_,_,cellCount⟩ := chooser_header (readings start) mid rows hdr demand (by omega) (by omega) placed count
  obtain ⟨ptr,ctrl⟩ := directoryPublished_controls dir pp lp (fun j => task.controls j.val) prior span placed pointer controls
  rw [ptr] at ctrl
  exact ⟨publishedBoot,shape,replay.primary,by omega,two,Nat.pos_of_mul_pos_right replay.payload,replay.positive,
    replay.stopFit,lab,cellCount,teamCount,teamArena,budget,million,scaled,secondary,
    ⟨ptr,(ctrl 9).trans task.consumer_words.2.2.1,(ctrl 10).trans task.consumer_words.2.2.2.1⟩,
    processors,payload,fieldsMax,rawSpace,records⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedProfilePublication.lean
section

/-! # The real signed profile reaches the labelled routing directory on the same pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {D s p depth k b w d g : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w) (origin gap extent : ℕ)
    (raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    {f : BroadcastFrame} {A : AdviceLayout} {hdr : List Bool}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {initial : Memory w}
    {trace out saved} (boot : Runs pub mac JointHeader.bootHeader bank initial trace out saved)
    (stable : f.Stable (readings out)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin g → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (profile : (Fin g → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank initial)
    (profileChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (v : Fin g → Bool)

local_atom "B" => a.operands u slot packet
local_atom "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local_atom "control" => controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
local_atom "sc" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local_atom "sw" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local_atom "si" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

include net ids wireFit liveWidth boot stable positive pinChoices profileChoices in
/-- Start at the chosen pin of an accepted full signed geometry profile. Its very
next two returns publish the original private slots, exact seven-word demand
rows, source pins, and the chooser's actual endpoint and receiver tables.
The clock includes startup, substitution, geometry, placement and publication. -/
theorem signed_profile_publication
    (pubEq : pub=(B).bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells))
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
    (ctrl : control+8<2^w) (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir (loc).raw (tabs).livePairs extent)<2^w)
    (dst : f.dst=a.broadcastBase) (length : hdr.length=a.header) (fields : Pins.ProcessorFields (B).layout)
    (res : BootResidence (F:=fields) a u slot packet f A pub mac hdr initial bank v (profile v).val.2.2)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings (profile v).val.2.2))
    (gapRead : readings (profile v).val.2.2 (control+8)=gap) :
    ∃ (epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (mid lastMem : Memory w),
      let pp := Directory.ISA.placement (readings mid) (loc).raw
      let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
      let rows := dir.directory pp lp
      let lab := LabelIndex.layout a.frame (readings lastMem)
      epoch.val.2.2=mid ∧ published.val.2.2=lastMem ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ published.val.1.flatMap TeamRAM.Event.choices=[] ∧
      traceCost trace+2+traceCost (pins v).val.1+traceCost epoch.val.1+traceCost published.val.1 ≤
        traceCost (profile v).val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      lastMem=Directory.ISA.publish mid a.frame a.next rows ∧ (loc).Fits w (readings (profile v).val.2.2) ∧
      (loc).Image (readings (profile v).val.2.2) dir.entries (readings mid) ∧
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
      ∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac (profile v).val.2.1 (profile v).val.2.2,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites := by
  subst pub
  let params := core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells
  let publ := (B).bank params
  let before := (profile v).val.2.2
  have frame : (publ 0).val=a.frame := (B).frameBase_word _ fits
  have residence := res
  obtain ⟨_,_,_,_,state,retained⟩ := residence
  obtain ⟨header,pointed,shape,host⟩ := signed_publication_fields task dir a u slot packet other old
    origin raw team subtotalWidth fresh reserve gates outputs width off ell extent (Pins.extendGuess v) installed
    ctrl widthOne two room wordRoom fits state retained
  have recordFit : task.cube.records<2^w := by
    have order := task.cube.writer_order
    omega
  obtain ⟨es,fs,r₁,r₂,mid,place,privateFit,privateImage,publish,_,paid,_,writer,keyEq⟩ :=
    signed_publication task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
      a u slot packet other origin gap (Pins.extendGuess v) extent mac (profile v).val.2.1 fits span recordFit host rawRoom
      dt dp dl ll fieldsPos payload bounded localRoom state retained img header shape pointed gapRead ctrl teamsPos procs entries
      globalRoom wordRoom
  obtain ⟨epoch,lastRun,epochState,lastState,epSilent,dirSilent,clock⟩ :=
    chosenPin_publication f boot stable positive pins pinChoices profile profileChoices v place publish
  have tables := BootResidence.signedPublishedInputs task a u slot packet other origin task.cube.cables task.cube.cells gap dir
    dst length room span fits fields res privateImage
  have tRoom : dir.teams≤2^w := dt ▸ (fits (B).layout.teams (by simp [PacketOperands.values])).le
  have pRoom : dir.processors≤2^w := dp ▸ (fits (B).layout.processors (by simp [PacketOperands.values])).le
  have lRoom : dir.literal<2^w := dl ▸ fits (B).layout.literal (by simp [PacketOperands.values])
  have strideRoom : task.cube.cellStride≤2^w :=
    ((Nat.le_mul_of_pos_left _ cells).trans (Nat.le_add_left _ task.cube.cellBank)).trans room.le
  have startRoom : origin<2^w := by dsimp only [controlsBase,bases] at ctrl; omega
  have labels := FiniteDiagonal.slotted_label_placement task.cube dir N cell aux siteID edgeID portID F x net ids wireFit
    hk hw cells original live liveWidth publ a.next origin gap before mid writer img
    (frame ▸ privateImage) (frame ▸ privateFit) (frame ▸ header) span startRoom tRoom pRoom (two.trans widthOne)
    lRoom cellsFit strideRoom
  let physicalLabels (head : ℕ) : Prop :=
    let placed := privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let rows := dir.directory (Directory.ISA.placement (readings mid) placed.raw)
      (Directory.ISA.placement (readings mid) (tabs).livePairs)
    let data := readings (Directory.ISA.publish mid head a.next rows)
    let lab := LabelIndex.layout head data
    ∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab data) (edges : N.CrossingEdge cell ↪ Fin lab.cableCount)
      (del : Fin rows.length ≃ Fin lab.deliveryCount) (recv : Fin rows.length → Fin task.cube.cells),
      (∀ i,(recv i).val=rows[i.val].cell) ∧ RowPlacement (networkRows N cell recv (fun i => rows[i.val].width))
        (fromTables lab data ep) (finCongr count.symm) (edges.sumMap del.toEmbedding)
  have actual : physicalLabels (publ 0).val := labels
  have labelled : physicalLabels a.frame := (congrArg physicalLabels frame).mp actual
  have midEq : epoch.val.2.2=mid := congrArg Prod.snd epochState
  have finalEq := congrArg (fun p => p.2.2) lastState
  refine ⟨epoch,lastRun,mid,_,midEq,finalEq,epSilent,dirSilent,?_,?_⟩
  · rw [clock]
    rw [Transmission.cost_append] at paid
    omega
  · exact ⟨rfl,privateFit,privateImage,tables.1,tables.2.1,tables.2.2.1,tables.2.2.2,⟨writer,keyEq⟩,labelled,
      ⟨⟨(es++fs,r₂,_),place.seq publish⟩,(congrArg Prod.snd lastState).symm,paid⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterReturnedPadding.lean
section

/-! # Real occupied widths, owner and packet addresses at the distributed padding guard -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM

/-- The allocated scalar cache, real checked owner and width tables and all
numerical startup conditions of this native guard. -/
structure Returned (ar : CubeArena.Layout) {R : ℕ} (axis : Fin (ar.n+1)) (group : Fin ar.header.d → Fin (R+1))
    (u : Fin (R+1)) (frame w : ℕ) (mem used : ℕ → ℕ) : Prop where
  layout : Layout.fromFrame frame mem = (arenaPointers ar).layout frame u.val ar.header.packetBase axis
    ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s
  header : HeaderFits w frame mem
  tail : TailHeader axis group Fin.valEmbedding u (Layout.fromFrame frame mem) mem used ar.header.blocks ar.b ar.h ar.K ar.s
  fits : (Layout.fromFrame frame mem).Fits w mem

end Cube.Padding

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim m : ℕ} {P : Type*} {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells)
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The earlier native interval and pair producers, true boot pointers, actual
data writer and arbitrary owned traversal supply every operand and bound at
the padding instruction's true entry. -/
theorem SharedWriters.returned_padding (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial)) :
    Padding.Returned ar decl.1 group u (readings (F.pub u) 0) w (readings (F.output u)) (fun k => dir (il.widths+k)) := by
  let frame := readings (F.pub u) 0
  let mem := readings (F.output u)
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have entry' := atFrame ▸ entry
  have keep := writer.owned_host_retention symbols handoff receipt u W ready records source _ entry'
  have input : CubeAllocation.HostPointers ar g.frame (src u) := by
    rw [source,handoff.frame u]
    exact (show CubeAllocation.HostPointers ar (readings (H u).pub 0) (readings initial) from atFrame ▸ fixed).after_data
      W entry' ready records (handoff.room u).primary
  have widthRead := Padding.owned_widths keep (base ▸ entry) base.symm fields interval low widths space.ordinals
  obtain ⟨layout,header,ownersWord⟩ := writer.owned_padding_frame symbols handoff receipt u input widthRead.1
  obtain ⟨host,_,_,_⟩ := writer.owned_host_words symbols handoff receipt u input
  have data := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval fit fields
    atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have triples := data.triples
  rw [host.pairs] at triples
  have room := handoff.room u
  let l := (Padding.arenaPointers ar).layout frame u.val ar.header.packetBase decl.1 ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s
  have tail : Padding.TailHeader decl.1 group Fin.valEmbedding u l mem (fun k => dir (il.widths+k))
      ar.header.blocks ar.b ar.h ar.K ar.s := by
    refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,ownersWord,?_,triples⟩
    intro k hk
    exact widthRead.2 k (by simpa only [l,Padding.Pointers.layout,Padding.Layout.count,pow_two,CubeArena.Layout.alphabet] using hk)
  have bounds := Padding.physicalRoom_of_arena ar frame u.val decl.1 room.alphabet room.stopFit
  have all := tail.fits_of_room room.alphabet bounds (Padding.occupied_le rows interval cap)
  exact ⟨layout,header,layout ▸ tail,layout ▸ all⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

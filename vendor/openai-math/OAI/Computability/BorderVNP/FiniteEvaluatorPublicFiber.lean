-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
import OAI.Computability.BorderVNP.PackedSewnWireRoute

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalPinnedBroadcastRouting.lean
section

/-! # Native routed preparations on the actual substituted pin and parsed header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local_atom "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local_atom "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local_atom "head" => fun c : RawBroadcast ar => (p(c)).bits
local_atom "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (wire : RawBroadcast ar → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local_atom "pubAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local_atom "macAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local_atom "regAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local_atom "memAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

/-- At one true profile and an arbitrary claimed subtotal word, extract the
routed assignment and the actual report tapes from every simultaneously
returning pre-call prefix. The inverse starts all processors with precisely
the local guesses of the same substituted raw pin. -/
noncomputable def routedPinnedPreparations (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a)) :
    (Σ c : RawBroadcast ar, runs(c)) ≃
      Σ q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}, S.actual q.val := by
  let retitle (c : RawBroadcast ar) : runs(c) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt c :=
    Equiv.sigmaCongr (extentEquiv(c)) (fun _ => Equiv.refl _)
  let route := allBroadcastPreparedEquiv G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed (fun c z => checked c ((retitle c).symm z)) honest frames builders source
  exact (Equiv.sigmaCongrRight retitle).trans route

set_option maxHeartbeats 180000 in
/-- Replaying a source assignment determines both the parsed cube bits and
the complete raw physical exterior, even though the checked relay widths
vary with the public declaration. -/
theorem routedPinnedPreparations_inverse
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    (E.symm ⟨q,reports⟩).1 = c.val ∧
      (E.symm ⟨q,reports⟩).2.1.val = cubeExterior G (wire c.val) f.tab f.row f.dataDir f.privatePlacement
        f.livePlacement f.guess f.rows (Scatter.Assignment.Routed.encode owners q.val).shared (p(c.val)).bits f.length := by
  intro E c f
  let retitle (k : RawBroadcast ar) : runs(k) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt k :=
    Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
  let accepted := fun k z => checked k ((retitle k).symm z)
  constructor
  · rfl
  · exact allBroadcastPreparedEquiv_exterior G ar owners id S wire fixed head live pubAt macAt regAt memAt
      allowed accepted honest frames builders source q reports

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedGeometryReturn.lean
section

/-! # Readback on each returning geometry prefix of the physical pin start -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local_atom "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local_atom "installed" => install gen n mac
local_atom "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local_atom "f" => G.transferFrame u (args u).header (args u).dst
local_atom "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local_atom "initial" => processorMemory F w

/-- The true full returning startup obtained from this specific reconstructed
geometry. Every fact about the memory of all complete profile returns can be
used at this local prefix, including publication of a typed frozen packet. -/
theorem BootedPinStart.fullGeometryReturn (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    ∃ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial, run.val.2 = geo.val.2 := by
  have boot : Runs (pub u) installed JointHeader.bootHeader (regs u) initial B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  obtain ⟨_,_,pre,head,_,start,copy⟩ := Runs.seq_iff.mp boot
  let es := dispatchPrefix f B.memory pre head ++ ((B.pins g).val.1 ++ geo.val.1)
  exact ⟨⟨(es,geo.val.2),(evaluation_startup_iff f pinGeometry start copy B.stable B.positive).mpr
    ⟨_,rfl,(B.pins g).property.seq geo.property⟩⟩,rfl⟩

open private before_iff from OAI.Computability.BorderVNP.PackedSparseArgumentControls

/-- Every successful pre-call visit contains this local reconstruction, the
following publisher, and the ensuing group scheduler on its actual memory.
The corresponding full booted return has precisely the reconstruction result. -/
theorem BootedPinStart.preparedGeometryReturn {dim box lanes selectors symbols : ℕ}
    (id : BorderVNP.Cube.TableEntry dim box lanes selectors symbols → ℕ) (prep : B.start.Prefix id) :
    let g := prep.1
    let visit := (SignedPrep.visitsEquiv id (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2).symm prep.2
    ∃ geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2,
    ∃ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
    ∃ write : Returns (.seq PrivatePlacement.program Packing.Directory.ISA.program) (pub u) installed geo.val.2.1 geo.val.2.2,
    ∃ groups : Returns (scheduleGroups dim (selectorWidth dim selectors lanes)) (pub u) installed write.val.2.1 write.val.2.2,
      run.val.2=geo.val.2 ∧ visit.profile.val.2=groups.val.2 ∧
      visit.profile.val.1=geo.val.1++(write.val.1++groups.val.1) := by
  intro g visit
  obtain ⟨bank,mem,trace,tail,events,reconstruct,rest⟩ :=
    Runs.seq_iff.mp ((before_iff dim (selectorWidth dim selectors lanes)).mp visit.profile.property)
  obtain ⟨next,published,descs,sched,rfl,write,groups⟩ := Runs.seq_iff.mp rest
  let geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2 :=
    ⟨(trace,bank,mem),reconstruct⟩
  obtain ⟨run,state⟩ := B.fullGeometryReturn g geo
  exact ⟨geo,run,⟨(descs,next,published),write⟩,⟨(sched,visit.profile.val.2),groups⟩,state,rfl,events⟩

/-- Read the actual reconstruct result using the profile run for the same pin digits.
The clock includes the selected pin prefix and the real boot, and the returned memory
is compared to the pin start's own snapshot even if the profile enumerator obtained
its boot trace independently. -/
theorem BootedPinStart.geometryReadback
    (profile : (Fin (L).guessWidth → Bool) ≃ Returns (withStartup pinGeometry) (pub u) installed (regs u) initial)
    (stream : ∀ g, (profile g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g)
    {header : List Bool} {packet : ReferencePacket w d} {next : ℕ}
    (memory : ∀ g, ∃ trace z saved, Runs (pub u) installed JointHeader.bootHeader (regs u) initial trace z saved ∧
      JointHeader.BootHeaderState F f (args u).advice packet (pub u) header z saved ∧
      ∀ i < next, (profile g).val.2.2 i = Pins.preparedMemory L (extendGuess g) saved (L).count i)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    (profile g).val.2 = geo.val.2 ∧
    B.used + traceCost (B.pins g).val.1 + traceCost geo.val.1 = traceCost (profile g).val.1 ∧
    JointHeader.BootHeaderState F f (args u).advice packet (pub u) header B.out B.memory ∧
    ∀ i < next, geo.val.2.2 i = Pins.preparedMemory L (extendGuess g) B.memory (L).count i := by
  have boot : Runs (pub u) installed JointHeader.bootHeader (regs u) initial B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  obtain ⟨eqn,_,cost⟩ := profile_at_pin_return f boot B.stable B.positive B.pins
    (fun a => (B.outputs a).1) profile stream g geo
  obtain ⟨tr,z,saved,runs,headerState,keep⟩ := memory g
  obtain ⟨_,registers,mem⟩ := boot.unique_of_deterministic (by decide) runs
  exact ⟨eqn,cost.symm,registers ▸ mem ▸ headerState,fun i hi => eqn ▸ mem ▸ keep i hi⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedGeometryProfile.lean
section

/-! # The actual full geometry return for a fixed booted private pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local_atom "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local_atom "installed" => install gen n mac
local_atom "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local_atom "f" => G.transferFrame u (args u).header (args u).dst
local_atom "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local_atom "initial" => processorMemory F w

/-- The full return consumed by the frozen packet verifier uses this exact
private pin and reconstructs exactly this native register/memory pair. Its
clock, output row and saved data are read on that same trace. -/
theorem BootedPinStart.profileReturnAt {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident) (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    ∃ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
      run.val.2=geo.val.2 ∧ run.val.1.flatMap TeamRAM.Event.choices=List.ofFn g ∧
      traceCost run.val.1=B.used+traceCost (B.pins g).val.1+traceCost geo.val.1 ∧
      traceCost run.val.1≤time ∧ signedWeight run.val.1=1 ∧ resident g geo.val.2.2 ∧
      ∀ i, readings geo.val.2.2 (dest+i.val)=words i := by
  obtain ⟨full,_⟩ := B.fullGeometryReturn g geo
  obtain ⟨choice,obs⟩ := paths.outputs (paths.passes.mp ⟨full⟩)
  have boot : Runs (pub u) installed JointHeader.bootHeader (regs u) initial B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  obtain ⟨same,_,cost⟩ := profile_at_pin_return f boot B.stable B.positive B.pins
    (fun a => (B.outputs a).1) choice (fun a => (obs a).1) g geo
  have kept := paths.memory (choice g) g (obs g).1
  exact ⟨choice g,same,(obs g).1,cost,(obs g).2.1,(obs g).2.2.1,same ▸ kept,same ▸ (obs g).2.2.2⟩

/-- Read a proved property of all complete startup returns on the particular
physical geometry return. The same private digits still witness the profile's
resident input, even when the property depends on the returned registers. -/
theorem BootedPinStart.allReturns_on_pin {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident) (Q : Bank w → Memory w → Prop)
    (every : ∀ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial, Q run.val.2.1 run.val.2.2)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    Q geo.val.2.1 geo.val.2.2 ∧ resident g geo.val.2.2 ∧
      B.used+traceCost (B.pins g).val.1+traceCost geo.val.1≤time ∧
      ∀ i, readings geo.val.2.2 (dest+i.val)=words i := by
  obtain ⟨run,same,_,cost,clock,_,saved,read⟩ := B.profileReturnAt paths g geo
  exact ⟨same ▸ every run,saved,cost ▸ clock,read⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedNativeReturn.lean
section

/-! # The full native startup on the input tape used by the public header decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local_atom "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local_atom "installed" => install gen n mac
local_atom "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local_atom "f" => G.transferFrame u (args u).header (args u).dst
local_atom "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local_atom "initial" => processorMemory F w

private theorem return_on_mac {width : ℕ} {c : Code} {input : Arg → Word width} {s : RoutingISA.Bank width}
    {m : Memory width} {m₀ m₁ : TeamOpcode.Macros width 8} (h : m₀=m₁) (r : Returns c input m₀ s m) :
    ∃ out : Returns c input m₁ s m, out.val=r.val := by
  subst m₁
  exact ⟨r,rfl⟩

/-- Restore the full installed startup on the original public processor tape.
The tape is fixed before any of the three scratch base addresses are used. -/
theorem BootedPinStart.fullNativeGeometryReturnAt (ib hb sb : ℕ) (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    ∃ run : Returns (withStartup pinGeometry) (pub u) mac (regs u)
      (processorMemory (G.processorFields u live wire ib hb sb) w), run.val.2=geo.val.2 := by
  obtain ⟨run,same⟩ := B.fullGeometryReturn g geo
  obtain ⟨out,eqn⟩ := return_on_mac (siteLibrary_installed gen n).symm run
  exact ⟨out,(congrArg Prod.snd eqn).trans same⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceOwnedReceipt.lean
section

/-! # Identifying the physically recovered ownership receipt at the exact source route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep.DeliveredBuilder

open VPVNP.BurstRAM BorderVNP.Cube Physical Scatter Scatter.Assignment TeamContraction
open private native_injective from OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    (B : DeliveredBuilder ar owners decl raw id pub mac reg mem)
    (z : OwnedRuns ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2))
    {group : Fin ar.header.d → Fin (R+1)}

local_atom "family" => ownedHistory ar pub mac (fun u => (B.constants u).val.2.1)
  (fun u => (B.constants u).val.2.2) z

/-- Every physical recovery of the native ownership pass has the very selector,
common traffic and private choices returned by its builder. The proof uses
injectivity of the full routed encoding, including each team's ordered tape. -/
theorem observedReceipt (any : ∃ v, ObservedOwned ar decl group family owners raw v) :
    ObservedOwned ar decl group family owners raw (B.owned z).val := by
  obtain ⟨v,obs⟩ := any
  have native := (Routed.realizes_iff owners Fin.valEmbedding ((family).layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) v _).mp obs.observed
  have same : v=(B.owned z).val := native_injective owners (native.trans (B.observes z).symm)
  exact same ▸ obs

end RoutingISA.Evaluator.SignedPrep.DeliveredBuilder

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)


/-- On the exact original prepared registers, the physical recovery witness
returned by the trace scanner belongs to the decoded route. No separate
identification or uniqueness premise on decoded selectors is required. -/
theorem PreparationFrame.sourceEquiv_owned_receipt (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let v := fun u => (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    let reached := ownedHistory ar (pub full.1) (mac full.1) (fun u => (v u).constants.val.2.1)
      (fun u => (v u).constants.val.2.2) (fun u => (v u).owned)
    (∃ v, ObservedOwned ar decl F.group reached owners raw.val v) →
      ObservedOwned ar decl F.group reached owners raw.val q.val.val := by
  intro full raw v reached
  let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
  have restored := F.sourceEquiv_owned_history fixed S B agree q reports
  change reached = _ at restored
  rw [restored]
  intro any
  have seen := (B raw).observedReceipt physical any
  simp only [physical,Equiv.apply_symm_apply] at seen
  exact seen

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeReportReconstruction.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The physical per-team suffix returned by the joint native report bijection -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {w : ℕ}

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
    (constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u))

local_atom "Q" => Matching ar owners decl raw
set_option quotPrecheck false in
local_atom "End" => OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2)

/-- On any simultaneous proposal, the suffix for each team consists of its
selected four control calls, sampled chronological report, and actual fitted
argument return after those same report words. -/
theorem nativeOwnedReportEquiv_rebuilt (owned : End ≃ Q) (pins : Q → Prop)
    (controlsAt : Q → Fin (R+1) → OpenSuffix.Inputs)
    (controlPaths : ∀ a : Q, let z := owned.symm a
      OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a))
    (data : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
      LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2)
    (a : Subtype pins) (rows : (u : Fin (R+1)) → ReportAssignments (data a u).cells) (u : Fin (R+1)) :
    let physical := owned.symm a.val u
    let ctl := ((controlPaths a.val).returns.mpr a.property).some u
    let d := data a u
    let tail := (fittedReportTailEquiv ctl (d.seed ctl) (d.argumentsFit ctl)).symm (rows u)
    let input := (nativeOwnedReportEquiv ar owners decl raw id pub mac reg mem constants owned pins
      controlsAt controlPaths data).symm ⟨a,rows⟩
    input u=(inputCut id (pub u) (mac u) (constants u)).symm ⟨physical,tail⟩ := by
  rfl

/-- Unsorting the declared report rows restores the unique compatible
physical word table and leaves every proposed report on its original team. -/
theorem jointRowReportsEquiv_rebuilt
    (pins : ∀ raw : SharedWords ar decl, Matching ar owners decl raw.val → Prop)
    (layout : ∀ (raw : SharedWords ar decl), Subtype (pins raw) → Fin (R+1) → ReportLayout)
    (cells : ∀ (raw : SharedWords ar decl) (a : Subtype (pins raw)) (u : Fin (R+1)), List (ReportCell (layout raw a u)))
    (pn : PinnedDeclared ar owners decl pins)
    (rows : let x := (pinnedMatchingEquiv ar owners decl pins).symm pn
      (u : Fin (R+1)) → ReportAssignments (cells x.1 x.2 u)) :
    let x := (pinnedMatchingEquiv ar owners decl pins).symm pn
    (jointRowReportsEquiv ar owners decl pins layout cells).symm ⟨pn,rows⟩=⟨x.1,x.2,rows⟩ := by
  rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceReportFrame.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three chronological local calls on a reconstructed source report -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 800000
set_option maxRecDepth 6500


/-- The physical source inverse reconstructs its local preparation by
passing each chosen report to its own physical assignment on the same pinned packet. -/
theorem PreparationFrame.sourceEquiv_return_reports (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let pin : PinnedDeclared ar owners decl (fun raw => (B raw).pins) := ⟨q.val,checked.property⟩
    let input := (F.returnEquiv fixed id owners B).symm ⟨pin,fun t =>
      (agree.cells raw checked t).equiv.symm (reports t)⟩
    full=input := by
  intro full raw a checked pin input
  apply congrArg (F.returnEquiv fixed id owners B).symm
  rfl

/-- The remainder of the native computation at the exact state of the
shared router replay. Both cuts use this same dependent family. -/
abbrev PreparationFrame.RoutedInputs (raw : SharedWords ar decl) :=
  let z := F.replay fixed raw
  (u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
    (pub z.1 u) (mac z.1 u) (z.2 u).val.2.1 (z.2 u).val.2.2

/-- All reports on one physically compatible assignment of the shared words. -/
abbrev PreparationFrame.LocalSelections (raw : SharedWords ar decl) :=
  Σ c : Subtype (B raw).pins, (u : Fin (R+1)) → ReportAssignments ((B raw).localRows c u).cells

/-- The joint equivalence at the routing cut, before the per-team scalar
constants, owned scans, report traversals and typed argument calls. -/
noncomputable def PreparationFrame.preparedRawEquiv :
    (Σ x : HeaderExterior L header, (u : Fin (R+1)) → Returns
      (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
        (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)))
      (pub x u) (mac x u) (reg x u) (mem x u)) ≃
    Σ raw : SharedWords ar decl, F.RoutedInputs (id:=id) fixed raw :=
  exteriorPreparedEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows decl fixed header
    F.length id pub mac reg mem F.schedule F.empty F.initialized F.copies F.emitted F.fitted F.records F.count
    F.dataCount F.room F.frame

/-- The remaining joint input returns after the physical router replay. -/
noncomputable def PreparationFrame.reportInputEquiv (raw : SharedWords ar decl) :
    F.RoutedInputs (id:=id) fixed raw ≃ F.LocalSelections fixed B raw :=
  let z := F.replay fixed raw
  nativeOwnedReportEquiv ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1)
    (fun u => (z.2 u).val.2.2) (B raw).constants (B raw).owned (B raw).pins (B raw).controlsAt
    (B raw).paths (B raw).localRows

/-- Separate the routing, local report and global indexing equivalences
before using any concrete RAM return as their argument. -/
theorem PreparationFrame.returnEquiv_decomposition :
    let pins := fun raw => (B raw).pins
    let rows := jointRowReportsEquiv ar owners decl pins (fun raw q u => ((B raw).localRows q u).layout)
      (fun raw q u => ((B raw).localRows q u).cells)
    F.returnEquiv fixed id owners B = (F.preparedRawEquiv (id:=id) fixed).trans
      ((Equiv.sigmaCongrRight (fun raw => F.reportInputEquiv fixed B raw)).trans rows) := by
  unfold PreparationFrame.returnEquiv nativePreparedReportEquiv PreparationFrame.preparedRawEquiv
    PreparationFrame.reportInputEquiv
  rfl

/-- The simulator's original schedule and routed return are concatenated
with precisely the selected post-routing continuation on each team. -/
theorem PreparationFrame.preparedRawEquiv_rebuilt (raw : SharedWords ar decl)
    (inputs : let z := F.replay fixed raw
      (u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
        (pub z.1 u) (mac z.1 u) (z.2 u).val.2.1 (z.2 u).val.2.2) :
    let z := F.replay fixed raw
    (F.preparedRawEquiv (id:=id) fixed).symm ⟨raw,inputs⟩ =
      ⟨z.1,fun u => (fixedScheduleEquiv id (F.schedule z.1 u) (F.empty z.1 u)) ⟨z.2 u,inputs u⟩⟩ := by
  unfold PreparationFrame.preparedRawEquiv exteriorPreparedEquiv
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceReportReconstruction.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Chronological rows of the physical source inverse -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 800000
set_option maxRecDepth 6500


private theorem orderedInverse {I X Y : Type*} {V W : I → Type*} (all : X ≃ Y) (start : X ≃ Sigma V)
    (localEquiv : ∀ i, V i ≃ W i) (sort : Sigma W ≃ Y)
    (decomposed : all=start.trans ((Equiv.sigmaCongrRight localEquiv).trans sort)) (y : Y) (i : I) (w : W i)
    (picked : sort.symm y=⟨i,w⟩) :
    all.symm y=start.symm ⟨i,(localEquiv i).symm w⟩ := by
  subst all
  exact congrArg (fun pair => start.symm ((Equiv.sigmaCongrRight localEquiv).symm pair)) picked

local_atom "reportPins" => fun raw : SharedWords ar decl => (B raw).pins
local_atom "assignedCharts" => fun (raw : SharedWords ar decl) (c : Subtype (B raw).pins)
  (u : Fin (R+1)) => ((B raw).localRows c u).layout
local_atom "assignedCells" => fun (raw : SharedWords ar decl) (c : Subtype (B raw).pins)
  (u : Fin (R+1)) => ((B raw).localRows c u).cells
local_atom "allSorted" => jointRowReportsEquiv ar owners decl reportPins assignedCharts assignedCells
local notation3 (prettyPrint := false) "inputsOf(" p ")" => (pinnedMatchingEquiv ar owners decl reportPins).symm p

/-- Taking the inverse at the declared row cut recovers the unique native
word table together with its selected owned and local returns. -/
theorem PreparationFrame.returnEquiv_input (pn : PinnedDeclared ar owners decl (fun raw => (B raw).pins))
    (rs : let x := (pinnedMatchingEquiv ar owners decl (fun raw => (B raw).pins)).symm pn
      (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells) :
    let x := (pinnedMatchingEquiv ar owners decl (fun raw => (B raw).pins)).symm pn
    (F.returnEquiv fixed id owners B).symm ⟨pn,rs⟩ =
      (F.preparedRawEquiv (id:=id) fixed).symm ⟨x.1,(F.reportInputEquiv fixed B x.1).symm ⟨x.2,rs⟩⟩ := by
  have shapeProof := F.returnEquiv_decomposition fixed B
  have sorted := jointRowReportsEquiv_rebuilt ar owners decl reportPins assignedCharts assignedCells pn rs
  with_reducible_and_instances
    have actual := orderedInverse (V:=F.RoutedInputs (id:=id) fixed) (W:=F.LocalSelections fixed B)
      (F.returnEquiv fixed id owners B) (F.preparedRawEquiv (id:=id) fixed) (fun raw => F.reportInputEquiv fixed B raw)
      allSorted shapeProof ⟨pn,rs⟩ (inputsOf(pn)).1 ⟨(inputsOf(pn)).2,rs⟩ sorted
  dsimp only at actual ⊢
  with_reducible_and_instances exact actual

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceChosenReturn.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The routed physical return selected by a particular joint report proposal -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 550000
set_option maxRecDepth 6500

local notation3 (prettyPrint := false) "chosenAt(" packet "," ok ")" =>
  (pinnedMatchingEquiv ar owners decl (fun word => (B word).pins)).symm ⟨(packet).val,ok⟩

private theorem changeInputIndex {I X : Type*} {V W : I → Type*} (start : X ≃ Sigma V)
    (localEquiv : ∀ i, V i ≃ W i) (i j : I) (a : W i) (b : W j) (h : Sigma.mk i a=Sigma.mk j b) :
    start.symm ⟨i,(localEquiv i).symm a⟩=start.symm ⟨j,(localEquiv j).symm b⟩ :=
  congrArg (fun packet : Sigma W => start.symm ⟨packet.1,(localEquiv packet.1).symm packet.2⟩) h

/-- A declared proposal reconstructs the particular shipped router and the
matching owned/local input continuation for every team. The equality retains
the whole source run, including its registers and memory. -/
theorem PreparationFrame.sourceEquiv_chosen_return (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let rs := fun t => (agree.cells raw checked t).equiv.symm (reports t)
    let z := F.replay fixed raw
    let inputs := (F.reportInputEquiv fixed B raw).symm ⟨checked,rs⟩
    (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩ =
      ⟨z.1,fun t => (fixedScheduleEquiv id (F.schedule z.1 t) (F.empty z.1 t)) ⟨z.2 t,inputs t⟩⟩ := by
  intro raw a checked rs z inputs
  let pn : PinnedDeclared ar owners decl (fun raw => (B raw).pins) := ⟨q.val,checked.property⟩
  have s0 := F.sourceEquiv_return_reports fixed S B agree q reports
  have s1 := F.returnEquiv_input fixed B pn rs
  have s2 := F.preparedRawEquiv_rebuilt (id:=id) fixed raw inputs
  dsimp only [pn,rs,inputs,raw,a,checked] at s0 s1 s2
  with_reducible_and_instances have firstTwo := s0.trans s1
  let named := (pinnedMatchingEquiv ar owners decl (fun word => (B word).pins)).symm pn
  let original : Σ word, F.LocalSelections fixed B word := ⟨named.1,named.2,rs⟩
  let current : Σ word, F.LocalSelections fixed B word := ⟨raw,checked,rs⟩
  have name_eq : original=current := by rfl
  let leftData : F.LocalSelections fixed B (chosenAt(q,checked.property)).1 := ⟨(chosenAt(q,checked.property)).2,rs⟩
  have state_eq := changeInputIndex (V:=fun word => F.RoutedInputs (id:=id) fixed word)
      (W:=fun word => F.LocalSelections fixed B word) (F.preparedRawEquiv (id:=id) fixed)
      (fun word => F.reportInputEquiv fixed B word) (chosenAt(q,checked.property)).1 raw leftData ⟨checked,rs⟩ name_eq
  dsimp only [leftData,pn,rs,raw,a,checked] at state_eq
  with_reducible_and_instances have currentState := firstTwo.trans state_eq
  with_reducible_and_instances have fullEq := currentState.trans s2
  dsimp only [z,inputs,rs,checked,a,raw]
  with_reducible_and_instances exact fullEq

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceReportVisit.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three chronological local calls on a reconstructed source report -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 420000
set_option maxRecDepth 6500

/-- For arbitrary report guesses the actual source equivalence returns that
same report on the previously reconstructed control state and then runs the
typed argument program on its particular output. No equality of field values
or validity test of the private cells is used. -/
theorem PreparationFrame.sourceEquiv_report_visits (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let ctl := (((B raw).paths a).returns.mpr checked.property).some u
    let data := (B raw).localRows checked u
    let bits := ((agree.cells raw checked u).equiv).symm (reports u)
    let report := assignedReportReturnEquiv (data.seed ctl) (mac full.1 u) ctl.val.2.1 bits
    let args := (arguments_returns (data.argumentsFit ctl bits)).some
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    (v.controls.val,v.reports.val,v.arguments.val)=(ctl.val,report.val,args.val) := by
  intro full raw a checked ctl data bits report args v
  let physical := (B raw).owned.symm a
  let z := F.replay fixed raw
  let rs := fun t => (agree.cells raw checked t).equiv.symm (reports t)
  let inputs := (F.reportInputEquiv fixed B raw).symm ⟨checked,rs⟩
  have fullEq := F.sourceEquiv_chosen_return fixed S B agree q reports
  have last := nativeOwnedReportEquiv_rebuilt ar owners decl raw.val id (pub z.1) (mac z.1)
    (fun t => (z.2 t).val.2.1) (fun t => (z.2 t).val.2.2) (B raw).constants (B raw).owned (B raw).pins
    (B raw).controlsAt (B raw).paths (B raw).localRows checked rs u
  let tail := (fittedReportTailEquiv ctl (data.seed ctl) (data.argumentsFit ctl)).symm bits
  have localInput : inputs u=(inputCut id (pub z.1 u) (mac z.1 u) ((B raw).constants u)).symm
      ⟨physical u,tail⟩ := last
  with_reducible_and_instances
    have assembled := returned_report_visits id pub mac reg mem z.1 (F.schedule z.1) (F.empty z.1)
      z.2 inputs full fullEq u ((B raw).constants u) (physical u) ctl data bits localInput
  dsimp only [v,report,args]
  with_reducible_and_instances exact assembled

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrameSourceOwnedAt.lean
section

/-! # The public arguments and complete ownership return of a prepared source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (builders : F.Builders fixed id owners) (agree : F.SourceAgreement fixed S builders)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val)

/-- The decoded source provides its own public words and ownership return.
The trace, register bank and RAM come from splitting its original native
preparation on the actual source exterior. -/
noncomputable def PreparationFrame.sourceOwnedAt (u : Fin (R+1)) :
    (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w :=
  let original := (F.sourceEquiv fixed S builders agree).symm ⟨q,reports⟩
  let v := (visitsEquiv id (pub original.1 u) (mac original.1 u) (reg original.1 u)
    (mem original.1 u)).symm (original.2 u)
  (pub original.1 u,v.owned.val)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalUniformSourceOwnedAt.lean
section

/-! # Reindexing the actual issued ownership state at the common frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {Φ : Type} (atFrame : Φ → SourceReports ar owners) {physical uniform : Φ}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem) (builders : F.Builders fixed id owners)

/-- The native ownership register bank, trace and memory are the same after
the installed frame coordinates are replaced by their common value. The cast
carries the original report proposal and the selected padded route. -/
theorem PreparationFrame.sourceOwnedAt_onUniform (alignment : physical=uniform)
    (agree : F.SourceAgreement fixed (atFrame physical) builders)
    (q : {v : Declared ar owners decl // (atFrame physical).pins v.val})
    (reports : (atFrame physical).actual q.val.val) (u : Fin (R+1)) :
    let canonical := (congrArg (fun f => F.SourceAgreement fixed (atFrame f) builders) alignment).mp agree
    let padded : {v : Declared ar owners decl // (atFrame uniform).pins v.val} :=
      ⟨q.val,(congrArg (fun f => (atFrame f).pins q.val.val) alignment).mp q.property⟩
    let tape := cast (congrArg (fun f => (atFrame f).actual q.val.val) alignment) reports
    F.sourceOwnedAt fixed (atFrame physical) builders agree q reports u =
      F.sourceOwnedAt fixed (atFrame uniform) builders canonical padded tape u := by
  cases alignment
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeRawDictionary.lean
section

/-! # Routed finite-field cube terms and complete native return tuples

The flat cell work, selectors and common crossing suffixes are fixed. Varying
the private packet/singleton assignment runs through exactly the true team
histories. Their addressed cube entries multiply to the factor in the opened
field path, including for zero-valued entries and empty local directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open Padding.Banks FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped Classical BigOperators

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

/-- Replace the distributed private fiber in the concrete raw path while
retaining the original selected tuple, observed common words and flat cell work. -/
def withPrivate (f : CubeTriple.Fiber raw.1.2) : V.Raw R := (⟨raw.1.1,f.val⟩,raw.2)

variable (layout : Fin (R+1) → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Fin (R+1) → ℕ)
variable (rows : Sym2 (Fin L.alphabet) → Fin (L.dimension+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
variable (mac : Fin (R+1) → TeamOpcode.Macros w 8) (initialRegs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local_atom "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "teamOwner" => V.owners R (Sigma.fst (Prod.fst raw))
local_atom "number" => Fin.val ∘ teamOwner
local_atom "scan" => CubeTriple.teamLayout layout (Fin.valEmbedding : Fin (R+1) ↪ ℕ) L.alphabet
local_atom "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis teamOwner

/-- On the actual observed public setup the field path's private payload fiber
is in bijection with all returning owned-group histories, retaining each
physical address, incident bank word, selected cube factor, and measured bound. -/
theorem native_owned_dictionary
    (setup : ∀ t, TeamRows.PhysicalSetup (l := scan t) (V.bankData R raw (packet t) (single t)) number
      (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t)) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ CubeTriple.Histories pub mac initialRegs initial L.dimension L.bitWidth L.copies L.alternatives L.supply,
      ∀ f, let next := V.withPrivate R raw f
        ((∀ t, let out := E f t
          let A := V.bankData R next (packet t) (single t)
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
          traceCost out.val.1 ≤ 4+(TeamRows.ticks (scan t) (TeamRows.wordOwner number)
            (TeamRows.physicalCostAt (scan t) L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11) ∧
          CubeTriple.Readback (l := scan t) A number (power t) (base t) (stop t) (initial t) out.val.2.2 ∧
          ∀ j : Fin (V.teamPairs R next t).length, let z := V.teamVisit R next (packet t) t j
            z.tripleAt (readings out.val.2.2) (base t+3*j.val) ∧ VertexAt out.val.2.2 z.base z.selector z.vertex z.ends z.supply) ∧
          ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R next t).length, V.teamEntry R next (packet t) t j =
            cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) := by
  obtain ⟨E,works⟩ := CubeTriple.assignment_dictionary ⟨Fin.val,Fin.val_injective⟩ layout packet single power base stop actual claimed
    rows pub mac initialRegs initial raw.1.2 setup
  refine ⟨E,fun f => ?_⟩
  let next := V.withPrivate R raw f
  refine ⟨fun t => ?_,V.team_entries R next packet⟩
  obtain ⟨trace,cost,read⟩ := works f t
  refine ⟨trace,cost,read,fun j => ?_⟩
  have tri := V.team_triples R next t (packet t) (single t) (base t) _ read.triples
  have views (x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)) (own : V.owners R next.1.1 (x.row axis).1=t) :
      (V.bankData R next (packet t) (single t)).Holds (E f t).val.2.2 x := by
    apply read.views x
    exact congrArg Fin.val own
  exact ⟨tri j,V.team_banks R next (packet t) (single t) _ t views j⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeArenaDictionary.lean
section

/-! # The native cube lookup on every history in a physical field arena

Actual decoder words and received strict-row buffers instantiate the team
setup. The same fixed field deck serves the whole private fiber. Each native
return carries the prepared lookup at its actual memory endpoint, including
the source separation needed for the intervening private cell routines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (task : Fin (R+1) → TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
variable (regs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local_atom "arena" => planArena L R header profile cells cables maxRows stride
local_atom "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local_atom "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis (V.owners R (Sigma.fst (Prod.fst raw)))
local_atom "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local_atom "single" => CubeArena.Layout.singleBank arena
local_atom "vbase" => CubeArena.Layout.vertexBase arena
local_atom "stop" => CubeArena.Layout.publicBase arena
local_atom "power" => CubeArena.Layout.powerBase arena
local_atom "fresh" => CubeArena.Layout.stop arena
local_atom "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local_atom "srcRows" => sharedWords decl (Assignment.Routed.physicalShared (V.owners R) (Prod.fst raw))

/-- The native cube lookup inputs as allocated in the true team frame,
including its published visit count and actual selected-word destination. -/
noncomputable def allocatedInputs (t : Fin (R+1)) :=
  let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
  let dst := (CubeAllocation.after arena table B (task t) sw bw).ids
  V.cubeInputs R raw t packet f rfl table fresh dst

/-- Budget of the physically scheduled group traversal at its actual team frame. -/
noncomputable def ownedTicks (t : Fin (R+1)) :=
  let l := (arena).scanner (readings (pub t) 0) t.val (axis).val (arena).rowSelectorBits
  4+(ticks l (wordOwner number) (physicalCostAt l L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11)

/-- All returning group histories, in both directions, produce the actual field
lookup inputs. Only real scanner words, received buffers, boot table and numeric
allocation bounds are required. -/
theorem arena_dictionary
    (room : ∀ t, (arena).ReplayRoom w (readings (pub t) 0))
    (scanner : ∀ t, (arena).ScannerWords (readings (pub t) 0) t.val (axis).val number (readings (pub t)) (readings (initial t)) (Prod.snd decl))
    (received : ∀ t, (arena).RawViews (readings (pub t) 0) t.val (axis).val number srcRows (initial t))
    (boot : ∀ t, let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
      CubeDeck.At table f fresh (readings (initial t)))
    (frameWords : ∀ t, let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
      Frame.resident {f with count:=readings (initial t) ((pub t 0).val+46)} (readings (pub t)) (readings (initial t)))
    (tableWord : ∀ t, readings (initial t) ((pub t 0).val+47)=ptr)
    (dstWord : ∀ t, readings (initial t) ((pub t 0).val+71)=(CubeAllocation.after arena table B (task t) sw bw).ids)
    (word : ∀ t, (CubeAllocation.after arena table B (task t) sw bw).packed ≤ 2^w)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ CubeTriple.Histories pub mac regs initial L.dimension L.bitWidth L.copies L.alternatives L.supply,
      ∀ f, let next := V.withPrivate R raw f
        let Y := V.allocatedInputs R next header profile cells cables maxRows stride table B task sw bw
        (∀ t, let out := E f t
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
            traceCost out.val.1 ≤ V.ownedTicks R raw header profile cells cables maxRows stride pub t ∧
            CubePacket.Prepared (Y t) (pub t) out.val.2.2 ∧
            CubePacket.Sources (Y t) (CubeAllocation.tasks arena table B (task t) sw bw)) ∧
          (∏ t, ∏ i, (Y t).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let scan (t : Fin (R+1)) := (arena).scanner (readings (pub t) 0) t.val (axis).val (arena).rowSelectorBits
  let A := V.bankData R raw packet single
  let actual := (arena).header.header+13
  let claim := (arena).header.header+13+(arena).header.entries
  have setup (t : Fin (R+1)) : PhysicalSetup (l := scan t) A number power vbase stop actual claim (decl).2 (pub t) (initial t) :=
    (arena).replaySetup (V.owners R) Fin.valEmbedding raw.1 t (pub t) (initial t) decl srcRows rfl rfl
      (room t) (scanner t) (received t)
  obtain ⟨E,cert⟩ := V.native_owned_dictionary R raw scan (fun _ => packet) (fun _ => single) (fun _ => power)
    (fun _ => vbase) (fun _ => stop) (fun _ => actual) (fun _ => claim) (decl).2 pub mac regs initial setup
  refine ⟨E,fun f => ?_⟩
  let next := V.withPrivate R raw f
  obtain ⟨vis,product⟩ := cert f
  constructor
  · intro t
    obtain ⟨bits,cost,h,_⟩ := vis t
    have ready := V.cube_ready_of_readback R next t header profile cells cables maxRows stride table B (task t) sw bw
      (pub t) (initial t) (E f t).val.2.2 h (boot t) (frameWords t) (tableWord t) (dstWord t) (room t).primary (word t)
    exact ⟨bits,cost,ready⟩
  · refine (Finset.prod_congr rfl fun t _ => ?_).trans product
    exact V.cubeInputs_product R next t packet _ rfl table fresh _ fixed

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeInstalledArena.lean
section

/-! # Actual initialization and group histories in the allocated field arena

The native initializer writes the static Boolean field deck using four primary
frame pointers. It has one return and preserves the scanner and the delivered
shared rows. Prepending that return extends the private assignment dictionary
to the complete installer and traversal, with the actual final cube operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeDeck

open BorderVNP.Cube BorderVNP.Cube.Tally RoutingISA VPVNP.BurstRAM
variable {w n b h K s : ℕ} {F : Type*} [Fintype F] (table : TableEntry n b h K s → F)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r : Bank w} {m : Memory w}

/-- Prepending the actual constant installer is a bijection on the returns of
every subsequent native program, keeping its final bank and memory. -/
noncomputable def prepend (c : Code) (x : Evaluator.Returns (install table) pub mac r m) :
    Evaluator.Returns c pub mac x.val.2.1 x.val.2.2 ≃ Evaluator.Returns (.seq (install table) c) pub mac r m := by
  let J := Evaluator.seqReturnEquiv (install table) c pub mac r m
  apply Equiv.ofBijective (fun y => J ⟨x,y⟩)
  constructor
  · intro y z h
    exact eq_of_heq (Sigma.mk.inj (J.injective h)).2
  · intro q
    obtain ⟨⟨v,y⟩,h⟩ := J.surjective q
    have det (p : Code) (hp : p.unsigned=true) : p.deterministic=true := by
      induction p <;> simp_all [Code.unsigned,Code.deterministic]
    obtain ⟨trace,regs,mem⟩ := v.property.unique_of_deterministic (det _ (CubeConstants.install_unsigned _).1) x.property
    obtain rfl : v=x := Subtype.ext (Prod.ext trace (Prod.ext regs mem))
    exact ⟨y,h⟩

/-- The initializer events precede the traversal, whose terminal memory and
register bank are the result of the actual combined program. -/
theorem prepend_val (c : Code) (x : Evaluator.Returns (install table) pub mac r m)
    (y : Evaluator.Returns c pub mac x.val.2.1 x.val.2.2) :
    (prepend table c x y).val=(x.val.1++y.val.1,y.val.2) := rfl

end FiniteEvaluator.CubeDeck

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (task : Fin (R+1) → TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
variable (regs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local_atom "arena" => planArena L R header profile cells cables maxRows stride
local_atom "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local_atom "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis (V.owners R (Sigma.fst (Prod.fst raw)))
local_atom "fresh" => CubeArena.Layout.stop arena
local_atom "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local_atom "srcRows" => sharedWords decl (Assignment.Routed.physicalShared (V.owners R) (Prod.fst raw))

/-- Complete installer and traversal histories over the physical shared rows.
The fixed scalar deck is produced by the genuine first program from the frame
pointers. Every true return belongs to exactly one compatible private fiber
and supplies the allocated lookup in its own terminal memory. -/
theorem installed_arena_dictionary
    (room : ∀ t, (arena).ReplayRoom w (readings (pub t) 0))
    (scanner : ∀ t, (arena).ScannerWords (readings (pub t) 0) t.val (axis).val number (readings (pub t)) (readings (initial t)) (Prod.snd decl))
    (received : ∀ t, (arena).RawViews (readings (pub t) 0) t.val (axis).val number srcRows (initial t))
    (frameWords : ∀ t, let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
      Frame.resident {f with count:=readings (initial t) ((pub t 0).val+46)} (readings (pub t)) (readings (initial t)))
    (tableWord : ∀ t, readings (initial t) ((pub t 0).val+47)=ptr)
    (dstWord : ∀ t, readings (initial t) ((pub t 0).val+71)=(CubeAllocation.after arena table B (task t) sw bw).ids)
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : ∀ t, (CubeAllocation.after arena table B (task t) sw bw).packed ≤ 2^w)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((t : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        (pub t) (mac t) (regs t) (initial t)),
      ∀ f, let next := V.withPrivate R raw f
        let Y := V.allocatedInputs R next header profile cells cables maxRows stride table B task sw bw
        (∀ t, let out := E f t
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots + V.ownedTicks R raw header profile cells cables maxRows stride pub t ∧
            CubePacket.Prepared (Y t) (pub t) out.val.2.2 ∧
            CubePacket.Sources (Y t) (CubeAllocation.tasks arena table B (task t) sw bw)) ∧
          (∏ t, ∏ i, (Y t).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let fr (t : Fin (R+1)) := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
  let A := V.bankData R raw (arena).header.packetBase (arena).singleBank
  have space (t : Fin (R+1)) : (pub t 0).val+112 ≤ fresh ∧ CubeConstants.arenaEnd fresh (CubeDeck.entry table) < 2^w := by
    have length := congrArg List.length (V.numbered_pairs R raw t)
    have cap : (V.teamPairs R raw t).length ≤ (arena).vertexCap := length.symm ▸ CubeAllocation.team_count arena axis number t.val
    obtain ⟨lo,ds,_,_,rf,dst,top⟩ := CubeAllocation.rooms arena table B (task t) sw bw A rfl cap (room t).primary (word t)
    exact ⟨lo,ds.trans_lt (by omega)⟩
  have one (t : Fin (R+1)) : ∃ x : Evaluator.Returns (CubeDeck.install table) (pub t) (mac t) (regs t) (initial t),
      DiagonalResidueRAM.TraceOK x.val.1 [] x.val.1.length ∧ traceCost x.val.1 ≤ (CubeDeck.install table).slots ∧
        CubeDeck.At table (fr t) fresh (readings x.val.2.2) ∧ ∀ j < fresh, x.val.2.2 j=initial t j := by
    obtain ⟨_,_,recipes,_,_,zero,one,_,_⟩ := frameWords t
    obtain ⟨es,u,mu,run,cost,deck,keep,clean⟩ := CubeDeck.install_run table (fr t) fresh (pub t) (mac t) (regs t)
      (initial t) (space t).1 (space t).2 wide ⟨zero,one,recipes,tableWord t⟩
    exact ⟨⟨(es,u,mu),run⟩,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,cost,deck,keep⟩
  choose init ok cost boot kept using one
  let loaded (t : Fin (R+1)) := (init t).val.2.2
  have below (t : Fin (R+1)) (j : ℕ) (hj : j < 112) :
      readings (loaded t) ((pub t 0).val+j)=readings (initial t) ((pub t 0).val+j) :=
    congrArg Fin.val (kept t _ (by have := (space t).1; omega))
  have dir : (arena).pairDirectory ≤ fresh :=
    (arena).source_order.2.2.trans ((Nat.le_add_right _ _).trans (arena).separated.2.2.2.2.2)
  have newWords (t : Fin (R+1)) := (scanner t).transfer (room t).axes (room t).primary
    (out := readings (loaded t)) (fun j hj _ => congrArg Fin.val (kept t j (hj.trans_le dir)))
  have newViews (t : Fin (R+1)) : (arena).RawViews (readings (pub t) 0) t.val (axis).val number srcRows (loaded t) := by
    intro p side owned
    apply (received t p side owned).congr
    intro j hj
    have high := hj.2
    change j < (arena).pairBase+(arena).pairStride*(L.alphabet*L.alphabet) at high
    have eqn : (arena).pairBase+(arena).pairStride*(L.alphabet*L.alphabet) = (arena).cellBank := by
      rw [Nat.mul_comm (arena).pairStride,←pow_two]; rfl
    exact kept t j ((high.trans_le eqn.le).trans_le (arena).separated.2.2.2.2.2)
  have newFrame (t : Fin (R+1)) : Frame.resident {(fr t) with count:=readings (loaded t) ((pub t 0).val+46)}
      (readings (pub t)) (readings (loaded t)) := by
    have orig := frameWords t
    dsimp only [Frame.resident] at orig ⊢
    exact ⟨rfl,(below t 78 (by decide)).trans orig.2.1,(below t 79 (by decide)).trans orig.2.2.1,
      (below t 80 (by decide)).trans orig.2.2.2.1,(below t 45 (by decide)).trans orig.2.2.2.2.1,
      (below t 81 (by decide)).trans orig.2.2.2.2.2.1,(below t 82 (by decide)).trans orig.2.2.2.2.2.2.1,
      (below t 83 (by decide)).trans orig.2.2.2.2.2.2.2.1,(below t 84 (by decide)).trans orig.2.2.2.2.2.2.2.2⟩
  obtain ⟨E,cert⟩ := V.arena_dictionary R raw header profile cells cables maxRows stride table B task sw bw pub mac
    (fun t => (init t).val.2.1) loaded room newWords newViews boot newFrame
    (fun t => (below t 47 (by decide)).trans (tableWord t)) (fun t => (below t 71 (by decide)).trans (dstWord t)) word fixed
  let c := ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply
  let J := Equiv.piCongrRight (fun t => CubeDeck.prepend table c (init t))
  refine ⟨E.trans J,fun f => ?_⟩
  obtain ⟨teams,prod⟩ := cert f
  refine ⟨fun t => ?_,prod⟩
  obtain ⟨bits,charge,prepared,sources⟩ := teams t
  change DiagonalResidueRAM.TraceOK ((init t).val.1++(E f t).val.1) _ ((init t).val.1++(E f t).val.1).length ∧ traceCost ((init t).val.1++(E f t).val.1) ≤ _ ∧ _
  exact ⟨by simpa only [List.nil_append,List.length_append] using (ok t).append bits,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add (cost t) charge),prepared,sources⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedCubeInputs.lean
section

/-! # True signed-arena finite field lookup after the reconstructed physical team return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally FiniteEvaluator RoutingISA
open VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (u : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)

local_atom "ar" => planArena L R header profile cells cables maxRows stride
local_atom "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local_atom "single" => CubeArena.Layout.singleBank ar
local_atom "fresh" => CubeArena.Layout.stop ar
local_atom "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))

/-- The field plan uses the same signed task layout, fixed scalar ID table and sparse
fragment reservation as the machine's length-only extension. -/
noncomputable def signedPlanArena (L : FieldPacketPlan N F) (R header profile cells cables maxRows stride : ℕ)
    (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (p : SignedTaskArena.Parameters) : SignedTaskArena.Layout :=
  ⟨planArena L R header profile cells cables maxRows stride,CubeDeck.entry table,p⟩

local_atom "signed" => signedPlanArena L R header profile cells cables maxRows stride table params
local_atom "f" => SignedTaskArena.Layout.lookupFrame signed (List.length (teamPairs V R raw u))
local_atom "dst" => DiagonalTallyAllocation.AfterTasks.ids (SignedTaskArena.Layout.after signed)

/-- The exact lookup whose descriptor and reference outputs follow all fragment,
report and private call reservations in the signed evaluator. -/
noncomputable def signedInputs :=
  V.cubeInputs R raw u packet f rfl table fresh dst

local_atom "Y" => signedInputs V R raw u header profile cells cables maxRows stride table params

set_option maxHeartbeats 1600000 in
/-- For an allocated signed layout every original lookup operand is in the
primary frame, the earlier packet/triple area, or the actual fixed field deck. -/
theorem signedRead_location (pub : Arg → Word w) {addr : ℕ} (read : CubePacket.ReadAt Y pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨ (packet ≤ addr ∧ addr<(ar).cellBank) ∨
      (fresh ≤ addr ∧ addr<CubeConstants.arenaEnd fresh (CubeDeck.entry table)) := by
  let A := V.bankData R raw packet single
  have bounded : (V.teamPairs R raw u).length ≤ (ar).vertexCap :=
    (congrArg List.length (V.numbered_pairs R raw u)).symm ▸ CubeAllocation.team_count ar axis number u.val
  exact CubeAllocation.read_location_frame ar table f dst rfl A rfl bounded (V.teamVisit R raw packet u)
    (fun i => ⟨((V.teamPairs R raw u).get i).1,rfl⟩) D pub read

set_option maxHeartbeats 1600000 in
/-- Source readiness and all generated lookup addresses for the signed task windows,
including the physical fragment area preceding those windows. -/
theorem signed_cube_of_readback (pub : Arg → Word w) (initial mem : Memory w) (offsets control : ℕ)
    (read : CubeTriple.Readback (l := (ar).scanner (pub 0).val u.val (axis).val (ar).rowSelectorBits)
      (V.bankData R raw packet single) number (ar).powerBase (ar).vertexBase (ar).publicBase initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (frameWords : Frame.resident {f with count := readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47) = CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
    (dstWord : readings initial ((pub 0).val+71) = dst)
    (primary : (pub 0).val+112 ≤ header) (fit : (signed).after.packed ≤ 2^w)
    (countRoom : (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth) :
    CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y ((signed).tasks u.val (pub 0).val offsets control) := by
  let A := V.bankData R raw packet single
  have length := congrArg List.length (V.numbered_pairs R raw u)
  have bounded : (V.teamPairs R raw u).length ≤ (ar).vertexCap := length.symm ▸ CubeAllocation.team_count ar axis number u.val
  have place : (ar).publicBase ≤ fresh := (ar).separated.2.2.2.1.trans ((Nat.le_add_right ..).trans (ar).separated.2.2.2.2.2)
  have triple := V.team_triples R raw u packet single (ar).vertexBase mem read.triples
  have views x (who : V.owners R raw.1.1 (x.row axis).1=u) := read.views x (congrArg Fin.val who)
  have deck := read.deck table f f fresh place boot
  have frame := read.resident f (pub := pub) rfl length.symm frameWords
  obtain ⟨frameRoom,deckRoom,tripleRoom,banks,rows,refs,word⟩ :=
    (signed).lookup_rooms A rfl bounded countRoom digits primary fit
  have ranges := (signed).lookup_sources u.val (pub 0).val offsets control A rfl bounded
  exact ⟨V.cubeInputs_original R raw u packet f rfl table fresh dst single deck frame triple views
    ((read.field 47 (by decide) (by decide)).trans tableWord) ((read.field 71 (by decide) (by decide)).trans dstWord)
    frameRoom deckRoom tripleRoom (fun j => banks ((V.teamPairs R raw u).get j).1) rows refs word,
    V.cubeInputs_sources R raw u packet f rfl table fresh dst _ ranges.1 ranges.2.1
      (fun j => ranges.2.2 ((V.teamPairs R raw u).get j).1)⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPublicFiber.lean
section

/-! # Accepted transmissions over a fixed common broadcast

Fixing the declaration and the complete selector-bearing shared rows leaves
exactly the native private packet choices. The words in this fiber record
each team's private bits in physical chronological order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Scatter.Assignment
open Physical.NativeAssignments FiniteEvaluator
open scoped Classical BigOperators

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local_atom "owners" => V.owners R
local_atom "obs" => Assignment.Routed.encode owners (Prod.fst raw)
local_atom "sel" => Sigma.fst (Prod.fst raw)
local_atom "axis" => chosen L.bitWidth L.supply sel
local_atom "enc" => nativeWordsEquiv L.bitWidth L.supply sel axis (owners sel)

/-- Checked public words whose declaration and shared lists are precisely
the observed transmission. Their private lists are unconstrained except
for the real decoder's length checks. -/
abbrev PublicFiber := {z : V.Public R // z.val.declaration=(obs).declaration ∧ z.val.shared=(obs).shared}

private theorem shared_eq (f : CubeTriple.Fiber raw.1.2) :
    (Assignment.Routed.encode owners (V.withPrivate R raw f).1).shared=(obs).shared := by
  funext p
  change commonSelectors sel axis p ++ ((enc f.val).1 p).val =
    commonSelectors sel axis p ++ ((enc raw.1.2).1 p).val
  rw [f.property]

/-- The observed packet fiber emits a checked triple of declaration, shared
lists and team-private lists. -/
noncomputable def publicOnFiber (f : CubeTriple.Fiber raw.1.2) : V.PublicFiber R raw :=
  ⟨(Assignment.Routed.wordsEquiv owners L.bitWidth L.supply) (V.withPrivate R raw f).1,
    rfl,V.shared_eq R raw f⟩

/-- Every checked choice of chronological team words over the observed
declaration and common lists decodes to exactly one actual private assignment. -/
noncomputable def publicFiberEquiv : CubeTriple.Fiber raw.1.2 ≃ V.PublicFiber R raw := by
  apply Equiv.ofBijective (V.publicOnFiber R raw)
  constructor
  · intro f g h
    have eq : (V.withPrivate R raw f).1 = (V.withPrivate R raw g).1 :=
      (Assignment.Routed.wordsEquiv owners L.bitWidth L.supply).injective (congrArg Subtype.val h)
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2)
  · rintro ⟨⟨⟨decl,common,tapes⟩,accepted⟩,hd,hc⟩
    change decl=(obs).declaration at hd
    change common=(obs).shared at hc
    subst decl
    subst common
    let a := Assignment.Routed.physicalShared owners raw.1
    let privateWords : TeamPrivateWords L.bitWidth L.supply sel axis (owners sel) :=
      fun t => ⟨tapes t,accepted.sizes a (Assignment.Routed.encode_shared owners raw.1).symm t⟩
    let f := (enc).symm ((enc raw.1.2).1,privateWords)
    have hf : enc f=((enc raw.1.2).1,privateWords) := (enc).apply_symm_apply _
    let choice : CubeTriple.Fiber raw.1.2 := ⟨f,by simpa only using (congrArg Prod.fst hf)⟩
    refine ⟨choice,Subtype.ext (Subtype.ext (Assignment.Routed.Words.ext rfl (V.shared_eq R raw choice) ?_))⟩
    funext t
    change ((enc f).2 t).val=tapes t
    rw [hf]

/-- Decoding each accepted word fiber returns the same selectors and
the actual underlying distributed choices of its inverse. -/
theorem readPublic_fiber (f : CubeTriple.Fiber raw.1.2) :
    V.readPublic R (V.publicFiberEquiv R raw f).val=(V.withPrivate R raw f).1 :=
  (Assignment.Routed.wordsEquiv owners L.bitWidth L.supply).symm_apply_apply _

/-- An exact finite reindexing for the private work of one fixed routed
broadcast, including when a private list has length zero. -/
theorem sum_publicFiber [Fintype (CubeTriple.Fiber raw.1.2)] [Fintype (V.PublicFiber R raw)]
    (work : CubeTriple.Fiber raw.1.2 → F) :
    ∑ f, work f=∑ z, work ((V.publicFiberEquiv R raw).symm z) :=
  Fintype.sum_equiv (V.publicFiberEquiv R raw) _ _ fun _ => by rw [Equiv.symm_apply_apply]

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

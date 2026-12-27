-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.BranchIncidenceCount
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.RoutingISACallModel
import Mathlib.Algebra.BigOperators.Intervals
import OAI.Computability.BorderVNP.FiniteScalarLibrarySign
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands

-- OAI/Computability/BorderVNP/FiniteDiagonalUnitTraceProduct.lean
section

/-! # The field product along the zero-tag unit trace of Lemma 8.3

A successful unit trace consists only of ordinary word instructions. In particular
it cannot visit even a private call of length zero. Thus arbitrary terminal values
of the private routines make no contribution to this branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamRAM FieldProcessor
open scoped Classical

variable {w : ℕ}

/-- The architectural action of every event in a deterministic fragment is ordinary. -/
theorem ordinary_of_deterministic {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt) (hd : c.deterministic = true) :
    ∀ e ∈ es, ∃ probe, e.action = .ordinary probe := by
  induction r with
  | @atom c s m a t sg bits hc ha step =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    change ∃ probe, a = .ordinary probe
    cases c <;> try cases hc <;> try cases hd <;> try exact ⟨_,(Option.some.inj ha).symm⟩
    case atom.binary.refl.refl op dst x y =>
      by_cases hz : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [Code.atom,hz,Instr.action] at ha
      exact ⟨_,ha.symm⟩
  | seq first second ih ih' =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hd
    intro e he
    exact (List.mem_append.mp he).elim (ih ha e) (ih' hb e)
  | ifEq h ih | ifLt h ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hd
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨none, rfl⟩
    · exact ih (by split <;> assumption) e he
  | choose => contradiction
  | whileDone h =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨none,rfl⟩
  | whileStep guard body tail ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨none,rfl⟩
    · exact (List.mem_append.mp he).elim (ih hd e) (ih' hd e)

variable {Q Γ : Type} {F : Type*} [Field F] {p r k a m g : ℕ}

/-- On a positive ordinary chronological path, the adaptive path product over a
field is one, regardless of the library of terminal field returns. -/
theorem pathProduct_ordinary_positive (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m a) (fuel : ℕ)
    (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (steps : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es)
    (ordinary : ∀ e ∈ es, ∃ probe, e.action = .ordinary probe)
    (positive : ∀ e ∈ es, e.sign = .plus) :
    pathProduct P pub lib ret fuel s es = 1 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨act, next, adv, rest⟩ := steps
    obtain ⟨pr,hpr⟩ := ordinary e List.mem_cons_self
    have hs := positive e List.mem_cons_self
    have tail := ih next rest (fun v hv => ordinary v (List.mem_cons_of_mem _ hv))
      (fun v hv => positive v (List.mem_cons_of_mem _ hv))
    change foldEvents P pub lib fuel (eventWeight lib ret fuel) next es = 1 at tail
    simp only [pathProduct,foldEvents,adv,tail,mul_one]
    cases tag : (TeamOpcode.prepare P pub s).1 with
    | native | sign => simp [eventWeight, hs, Sign.value]
    | call j address length pc =>
      rw [← TeamOpcode.prepare_action,tag,hpr] at act
      simp only [TeamOpcode.Exit.action, Instr.action] at act
      split at act <;> simp at act

/-- On a genuine zero reference tag, the native field weight of every accepting
trace of the assembled program is the unit of the field. -/
theorem startup_unit_pathProduct (eval : Code) {pub : Arg → Word w} {s mm es t mt}
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    (run : Runs pub (TeamSiteEvents.macros lib fuel) (withStartup eval) s mm es t mt)
    (unitRun : Runs pub (TeamSiteEvents.macros lib fuel) (withStartup unit) s mm es t mt) :
    pathProduct (withStartup eval).program pub lib ret fuel ⟨0,s⟩ es = 1 :=
  pathProduct_ordinary_positive _ _ _ _ _ _ _ (execute_spec run.execute).1
    (ordinary_of_deterministic unitRun (by decide)) (fun e he => (unitRun.unsigned_events (by decide) e he).2)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalUnitTraceLocal.lean
section

/-! # Reindexing the bounded unit traces of one physical processor

At a zero reference tag the startup and unit test are deterministic on actual
memory. The unique accepting trace exists exactly at the prescribed pin and
incident exterior condition. Its native field weight is one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open scoped Classical

variable {w m g : ℕ} {Q Γ : Type} {K : Type*} [Field K]

open private withoutAccept from OAI.Computability.BorderVNP.TransmissionStartupArena

/-- The unique bounded successful trace of a zero-tag execution represents the
truth of its physical test and carries field value one. -/
theorem unitTrace_of_test {L : Layout} (fields : ProcessorFields L) (pub : Arg → Word w)
    (bank : Bank w) (eval : Code) (fallsThrough : eval.withoutAccept = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    {ct ticks burst clock : ℕ} (budget : ct ≤ ticks) {ok : Prop} {post : NatState → Prop}
    (test : TestRun pub (TeamSiteEvents.macros lib fuel) (withStartup eval)
      bank (processorMemory fields w) ct ok post)
    (zero : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) (withStartup eval)
      bank (processorMemory fields w) es t mt → Runs pub (TeamSiteEvents.macros lib fuel)
      (withStartup unit) bank (processorMemory fields w) es t mt) :
    let M := processorMachine (withStartup eval) pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift ok) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (withStartup eval).program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro M
  have runs (p : NativePath M ticks burst clock) : ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel)
      (withStartup eval) bank (processorMemory fields w) p.val t mt :=
    ((Code.execute_iff_runs (withoutAccept fallsThrough)).mp p.property.1).1
  have yes (p : NativePath M ticks burst clock) : ok := by
    obtain ⟨_,_,run⟩ := runs p
    exact (test.sound run).1
  refine ⟨⟨Equiv.ofBijective (fun p => (⟨yes p⟩ : PLift ok)) ⟨?_,?_⟩⟩,?_⟩
  · intro p q _
    obtain ⟨_,_,rp⟩ := runs p
    obtain ⟨_,_,rq⟩ := runs q
    exact Subtype.ext ((zero rp).unique_of_deterministic (by decide) (zero rq)).1
  · intro h
    obtain ⟨es,t,mt,run,_,_⟩ := test.complete h.down
    have lim := (startup_unit_effects eval test zero ⟨(es,t,mt),run⟩).1
    exact ⟨⟨es, run.execute, lim.cost.trans budget, fun e he => (lim.length e he).trans (Nat.zero_le _),
      fun e he => (lim.choices e he).trans (Nat.zero_le _)⟩,Subsingleton.elim ..⟩
  · intro p
    obtain ⟨_,_,run⟩ := runs p
    exact startup_unit_pathProduct eval lib ret fuel run (zero run)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalUnitTracePacket.lean
section

/-! # Accepted unit traces from the assembled physical input

The boot, literal-advice gather, reference-column lookup, broadcast and zero-tag
selector yield the exact local trace fiber. Private returns may take any field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w R r t d link inner n m g : ℕ} {Edge Q Γ : Type} {K : Type*} [Field K]
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)

/-- At a physically selected unit tag the full table has precisely the path for
the incident link and column tests, and its field weight is one. -/
theorem Wiring.startup_unit_trace (pub : Arg → Word w)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8)
    (fuel : ℕ) (s : Bank w)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ct ticks burst clock : ℕ) :
    let mac := TeamSiteEvents.macros lib fuel
    let f := G.transferFrame u header dst
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let initial := processorMemory F w
    ∀ {es a ma}, Runs pub mac unitStartup s initial es a ma → traceCost es ≤ ct →
      F.ContainsInput ma → (∀ i : Fin d, ma (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat) →
      f.At (readings pub) (readings ma) → Frame L (readings pub) (readings ma) → f.Fits w (pub 0).val →
      readings initial (f.addr f.partner 0) = 0 → L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
      (L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) → (L.team = 0 → IdentityFits L w) →
      ct+(f.readTicks+(2+unitBudget f L)) ≤ ticks →
      let M := processorMachine (withStartup eval) pub mac s F
      Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin advised ext)) ∧
        ∀ path : NativePath M ticks burst clock,
          FieldProcessor.pathProduct (withStartup eval).program pub lib ret fuel ⟨0,s⟩ path.val = 1 := by
  intro mac f L F initial es a ma startRun cost physical reference image frame fit initZero hs hc room apart pins tickFit
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun eq => partner.1 (congrArg Fin.val eq.symm)
  have bits : f.ReferenceBits (readings ma) := by
    intro j hj
    have cap := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using cap⟩
    exact (G.read_exterior_val hw u v ne pin ext ibase hbase starbase ma physical pos).trans_lt (Bool.toNat_lt _)
  have zero : readings ma (f.addr f.partner 0) = 0 := by
    have hi := f.addr_lt_input fit partner.2 partner.1 (fit.branch.trans_le fit.cap)
    have lt : f.addr f.partner 0 < F.header.length := by
      rw [F.header_length]
      simpa [f,F,Wiring.transferFrame,Wiring.pinLayout,Layout.stride,Layout.offset,BroadcastFrame.stride,
        Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi
    exact (congrArg Fin.val ((physical _ lt).trans ((F.containsInput_initial w) _ lt).symm)).trans initZero
  have check := startup_unit_test f L eval startRun cost image fit bits zero frame hs hc room apart pins
  have logical := check.mono le_rfl (G.unitTest_iff u pin advised ext header dst ibase hbase starbase
    ma physical reference hw room) (fun _ h => h)
  exact FiniteDiagonal.unitTrace_of_test F pub s eval fallsThrough lib ret fuel tickFit logical
    (fun run => (startup_zero_runs_iff f eval startRun image fit bits zero).mp run)

end TeamContraction

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- A genuine advised packet on the zero tag produces the complete local unit trace
index and its exact multiplicative field weight. -/
theorem jointPacket_unit_trace (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) {Q' Γ' : Type} {K : Type*} [Field K] {m' g' : ℕ}
    (nativeLib : Fin 8 → TeamSite.Macro Q' Γ' m' g') (ret : FieldProcessor.Returns Q' Γ' K m' 8)
    (fuel : ℕ) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let mac := TeamSiteEvents.macros nativeLib fuel
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings (processorMemory F w) (f.addr f.partner 0) = 0 →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
    packetUnitBudget A.count w f L ≤ ticks →
    let M := processorMachine (withStartup eval) pub mac s F
    Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin p.reference ext)) ∧
      ∀ path : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (withStartup eval).program pub nativeLib ret fuel ⟨0,s⟩ path.val = 1 := by
  intro mac G L F f p scalar physical advice extended off count star zero stride cap room apart pins allowance
  obtain ⟨es,b,mb,run,cost,_,input,frame,_,_,ref⟩ := jointPacket_run P lib S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar physical advice extended off count star
  exact G.startup_unit_trace u pin p.reference ext header dst ibase hbase starbase pub nativeLib ret fuel s eval
    fallsThrough (jointBudget A.count w) ticks burst clock run cost input ref frame.broadcast frame.pins
    physical zero stride cap room apart (fun eq => pins (Fin.ext eq)) allowance

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalUnitTraceTuple.lean
section

/-! # The unit tag indexes exactly the accepted physical unit tuple

The unit summand has no private guesses. The product of the local trace indices
therefore tests the all-zero exterior assignment and the true reference column,
and every such tuple carries field weight one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator ProcessorSlots
open scoped BigOperators Classical

variable {F : Type*} [Field F] {R r d w link : ℕ}

/-- Assemble local trace bijections before summing. Only the reference column on
team zero matters, even if the other teams' literal packets have different reference columns. -/
theorem unitTuple_decode {ι S : Type*} (M : Fin (R+1) → MachineInput w S)
    (bnd : ∀ u, Bounds r (M u).inputSize)
    (weight : ∀ u, NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock → F)
    (pin : Fin d → Bool) (ref : Fin (R+1) → Fin d → Bool) (ext : Exterior R r link → Bool)
    (localData : ∀ u, Nonempty (NativePath (M u) (bnd u).ticks (bnd u).burst
      (bnd u).privateClock ≃ PLift (LocalUnit u pin (ref u) ext)) ∧ ∀ p, weight u p = 1) :
    ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
      {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0},
      ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  have equiv (u) := Classical.choice (localData u).1
  have unitValue (p : NativeTuple M bnd) : tuplePathWeight (M := M) (b := bnd) weight p = 1 := by
    simp [tuplePathWeight, fun u => (localData u).2 (p u)]
  have common : (∀ u, LocalUnit u pin (ref u) ext) ↔ ext = (fun _ => false) ∧ pin = ref 0 := by
    rw [← forall_localUnit pin (ref 0) ext]
    constructor <;> intro h u <;> exact ⟨(h u).1,fun hu => by subst u; exact (h 0).2 rfl⟩
  let encode (p : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0}) :
      {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0} :=
    ⟨none,rfl,common.mp fun u => (equiv u (p.val u)).down⟩
  refine ⟨Equiv.ofBijective encode ⟨?_,?_⟩, fun p => ⟨rfl,unitValue p.val⟩⟩
  · intro x y _
    apply Subtype.ext
    funext u
    exact (equiv u).injective (Subsingleton.elim ..)
  · rintro ⟨tag,htag,hOK⟩
    subst tag
    let p : NativeTuple M bnd := fun u => (equiv u).symm ⟨common.mpr hOK u⟩
    exact ⟨⟨p,(unitValue p).trans_ne one_ne_zero⟩,Subtype.ext rfl⟩

/-- Numeric and address placement conditions for a single actual zero-tag packet.
All local trace bijections are derived from these physical frame checks. -/
structure UnitPacketPlacement (pkt : ReferencePacket w d) (f : BroadcastFrame) (L : Layout)
    (fields : ProcessorFields L) (pub : Arg → Word w) (A : AdviceLayout) (offset ticks : ℕ) : Prop where
  /-- The true public operands encode the fixed boot layout. -/
  scalar : PacketFrame L f A pkt.entry.length w (fun _ => 0) (operand pub)
  /-- The broadcast region is in word-address range. -/
  broadcast : f.Fits w (pub 0).val
  /-- The literal-advice region and its source are disjoint and in range. -/
  advice : A.Fits f w (pub 0).val
  /-- The extended boot frame fits the allocated words. -/
  extension : ExtendedFrame.Fits w (pub 0).val A.dst pkt.entry.length
  /-- The advised data start at the actual compiled site offset. -/
  location : A.offset = offset
  /-- All packet bits fit in the literal-advice region. -/
  capacity : pkt.bits.length ≤ A.count
  /-- The reference column is read from the decoded packet. -/
  reference : L.starbase = A.dst+pkt.offset
  /-- The physical reference branch bit is zero. -/
  zeroTag : readings (processorMemory fields w) (f.addr f.partner 0) = 0
  /-- Stride and count fit the architectural register width. -/
  stride : L.stride < 2^w
  /-- The flattened pin slots fit a single register. -/
  count : L.count < 2^w
  /-- The live column fits the flattened processor slots. -/
  room : L.width ≤ L.count
  /-- The broadcast preserves the advised column. -/
  separate : L.starbase+d ≤ f.dst ∨ f.dst+f.header ≤ L.starbase
  /-- The owner can address every bit of both columns. -/
  pins : L.team = 0 → IdentityFits L w
  /-- All three boot phases and the zero-tag check fit the charged clock. -/
  time : packetUnitBudget A.count w f L ≤ ticks

variable {pc reg k routines m g a n e m' g' : ℕ} {Q Γ Q' Γ' : Type} [Fintype Q]

/-- Direct unit summand of the finite diagonal: the accepted bounded native tuples
of the actual assembled processors on a zero tag are indexed by the single unit tag
exactly on the zero exterior and matching column. -/
theorem jointPacket_unitTuple {ι : Type*} (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → TeamSite.Macro Q Γ m g) (S : SiteData R r reg k w a)
    (pack : Fin (R+1) → ReferencePacket w d) (fit : Fits P lib r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : Fin (R+1) → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (bank : Fin (R+1) → Bank w)
    (A : Fin (R+1) → AdviceLayout) (eval : Code) (fallsThrough : eval.withoutAccept = true)
    (nativeLib : Fin 8 → TeamSite.Macro Q' Γ' m' g') (ret : FieldProcessor.Returns Q' Γ' F m' 8)
    (fuel : ℕ) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L (u) := G.pinLayout u (ibase u) (hbase u) (starbase u)
    let f (u) := G.transferFrame u (header u) (dst u)
    let fields (u) := G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
    let mac := TeamSiteEvents.macros nativeLib fuel
    let M (u) := processorMachine (withStartup eval) (pub u) mac (bank u) (fields u)
    ∀ bnd : ∀ u, Bounds r (M u).inputSize,
      (∀ u, UnitPacketPlacement (pack u) (f u) (L u) (fields u) (pub u) (A u)
        (adviceOffset P lib r w n) (bnd u).ticks) →
      let weight (u) (p : NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock) :=
        FieldProcessor.pathProduct (withStartup eval).program (pub u) nativeLib ret fuel ⟨0,bank u⟩ p.val
      ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
        {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = (pack 0).reference},
        ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  intro G L f fields mac M bnd place weight
  apply unitTuple_decode M bnd weight pin (fun u => (pack u).reference) ext
  intro u
  let h := place u
  exact jointPacket_unit_trace P lib S pack link n e fit u pin ext (header u) (dst u) (ibase u)
    (hbase u) (starbase u) (pub u) nativeLib ret fuel (bank u) (A u) eval fallsThrough
    (bnd u).ticks (bnd u).burst (bnd u).privateClock h.scalar h.broadcast h.advice h.extension
    h.location h.capacity h.reference h.zeroTag h.stride h.count h.room h.separate
    (fun eq => h.pins (congrArg Fin.val eq)) h.time

/-- Identify the decoded unit fiber with the `none` summand in the finite
branch count. The selected data pin equals the reference on its owner. -/
def unitTagsEquiv {ι : Type*} {Edge : Type} {t inner : ℕ} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} (ref : Fin d → Bool) (same : pin = ref)
    (layout : ι → Routing.WireLayout (R+1) r link)
    (banks : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (fixed : ι → Routing.Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F)
    (ext : Exterior R r link → Bool) :
    {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref} ≃
    {tag : Option ι // tag = none ∧ branchPasses layout banks fixed header high payload ext tag ∧
      branchWeight value tag ≠ 0} :=
  Equiv.subtypeEquivRight fun tag => by
    cases tag with
    | none =>
      change (_ ∧ ext = _ ∧ pin = ref) ↔ (_ ∧ (∀ u, LocalUnit u pin pin ext) ∧ (1:F) ≠ 0)
      simp [forall_localUnit, same]
    | some => simp

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalUnitTraceHeader.lean
section

/-! # Common first bit on every accepted full tuple of finite team processors

The startup may be the multi-bit loader. Soundness of the actual broadcast
comparison forces agreement at the two ends of each shared physical link.
Every accepting team therefore reads the same zero-or-one selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

/-- The chronological startup, shared-header read and branch selection of one team. -/
def dispatchTable (boot eval : Code) : Code := .seq boot (.seq readBroadcast (select eval))

/-- A returning boot on the genuine header with the unchanged exterior words and
the installed scalar frame used by the following broadcast scan. -/
structure BootSnapshot {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (boot : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) where
  /-- True chronological startup events. -/
  events : List (TeamRAM.Event w)
  /-- Post-startup register bank. -/
  registers : Bank w
  /-- Post-startup shared memory. -/
  mem : Memory w
  /-- Normal execution from the physical processor input. -/
  run : Runs pub mac boot bank (processorMemory (G.processorFields u pin ext ibase hbase starbase) w)
    events registers mem
  /-- Every original processor input word has its true value. -/
  input : (G.processorFields u pin ext ibase hbase starbase).ContainsInput mem
  /-- The scalar frame points at this team's physical broadcast and destination. -/
  frame : (G.transferFrame u header dst).At (readings pub) (readings mem)
  /-- All addresses and the nonempty reference prefix fit the physical word width. -/
  fit : (G.transferFrame u header dst).Fits w (pub 0).val

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {boot eval : Code}

/-- A bounded path of the complete fetched table can exist only if the actual
post-startup memory passes the incident-header comparisons. -/
theorem BootSnapshot.agrees {u : Fin (R+1)} {ibase hbase starbase header dst : ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w}
    (b : BootSnapshot G u pin ext ibase hbase starbase header dst boot pub mac bank)
    (det : boot.deterministic = true) (returns : (dispatchTable boot eval).withoutAccept = true)
    {ticks burst clock : ℕ}
    (p : NativePath (processorMachine (dispatchTable boot eval) pub mac bank
      (G.processorFields u pin ext ibase hbase starbase)) ticks burst clock) :
    (G.transferFrame u header dst).Agrees (readings b.mem) := by
  obtain ⟨⟨z,mz,run⟩,_⟩ := (Code.execute_iff_runs returns).mp p.property.1
  obtain ⟨s,m,_,_,_,pre,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic det b.run
  obtain ⟨_,_,_,_,_,bc,_⟩ := Runs.seq_iff.mp tail
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst b.mem b.input b.fit).1
  exact ((readBroadcast_test _ pub mac _ _ b.frame b.fit bits).sound bc).1

/-- The word tested at the reference position by every team in an accepting native tuple
is one common Boolean value, including on the all-batch finite boot program. -/
theorem acceptedTuple_commonTag
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (bank : Fin (R+1) → Bank w)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      boot (pub u) (mac u) (bank u))
    (det : boot.deterministic = true) (returns : (dispatchTable boot eval).withoutAccept = true) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let M (u) := processorMachine (dispatchTable boot eval) (pub u) (mac u) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ bnd : ∀ u, Bounds r (M u).inputSize, NativeTuple M bnd →
      ∃ tag : Bool, ∀ u, readings (snap u).mem ((f u).addr (f u).partner 0) = tag.toNat := by
  intro f M bnd paths
  let val (u : Fin (R+1)) := readings (snap u).mem ((f u).addr (f u).partner 0)
  have atEdge (u v : Fin (R+1)) (hne : u ≠ v) :
      readings (snap u).mem ((f u).addr v 0) = val u :=
    (snap u).agrees det returns (paths u) v v.isLt (fun h => hne (Fin.ext h.symm)) 0 (snap u).fit.branch
  have allEqual (u v : Fin (R+1)) : val u = val v := by
    by_cases he : u = v
    · rw [he]
    have cap := (snap u).fit.branch.trans_le (snap u).fit.cap
    let pos : Fin (r*link) := ⟨0, by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using cap⟩
    have wire := G.read_exterior_swap u v he pin ext (ibase u) (hbase u) (starbase u)
      (ibase v) (hbase v) (starbase v) (snap u).mem (snap v).mem (snap u).input (snap v).input pos
    exact (atEdge u v he).symm.trans ((congrArg Fin.val wire).trans (atEdge v u (Ne.symm he)))
  have bits := (G.broadcast_input 0 pin ext (ibase 0) (hbase 0) (starbase 0) (header 0) (dst 0)
    (snap 0).mem (snap 0).input (snap 0).fit).1 0 (snap 0).fit.branch
  change val 0 < 2 at bits
  by_cases hz : val 0 = 0
  · exact ⟨false,fun u => (allEqual u 0).trans hz⟩
  · exact ⟨true,fun u => (allEqual u 0).trans (by change val 0 = 1; omega)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalUnitTraceWideBoot.lean
section

/-! # The actual all-batch boot supplies the finite team's broadcast snapshot

The joint literal image can carry the field-valued machine prefix. Its serialized
stripe is read from the original physical processor tapes, including at batch size
one. Both boot stages preserve the input region and scalar frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open FiniteBoot GeometryAdvice

/-- The ordinary scalar boot followed by the wide finite-field advice loader. -/
def wideStartup : Code := .seq bootFrame FiniteBoot.installFrame

/-- Charged tick allowance for the deterministic wide startup on a given advice count. -/
def wideStartupBudget (w count : ℕ) : ℕ :=
  126 + (FiniteBoot.setup.slots+count*(copyStripeBit.slots+1)+1 +
    (ExtendedFrame.setup.slots+8*81*(w+1)+8))

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Every actual jointly installed packet yields the post-startup snapshot for
the common-tag theorem and the pin frame for the unit and evaluation branches. -/
theorem wideBootSnapshot_fields (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (a : AdviceLayout) (pre : List (Word w)) (extension : Fin 81 → Word w)
    (D : Packing.Directory.Layout) (start tail : ℕ) (geom : Stripe) (geomBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) :
    let L := G.pinLayout u ibase hbase starbase
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let stripe := bootStripe a f (pre.length+81)
    PacketFrame L f a pre.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val →
    a.count = (pre.length+81)*w → a.offset+width a.count f.processors ≤ f.literal →
    ExtendedFrame.Fits w (pub 0).val a.dst pre.length →
    JointImage D start tail stripe geom (serialized (pre ++ List.ofFn extension)) geomBits strings u.val fields →
    ∃ b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank,
      PacketFrame L f a pre.length w (readings pub) (readings b.mem) ∧
      (∀ i : Fin 81, b.mem ((pub 0).val+31+i.val) = extension i) ∧
      (∀ i : Fin 31, b.mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
      traceCost b.events ≤ wideStartupBudget w a.count := by
  intro L f fields stripe scalar fit count room space joint
  let initial := processorMemory fields w
  let mb := bootMemory pub initial 31
  obtain ⟨bs,b,boot,bc⟩ := bootFrame_run pub mac bank initial (by have := space.frameBound; omega)
  have bootFields : PacketFrame L f a pre.length w (readings pub) (readings mb) :=
    scalar.congr (boot_field pub initial)
  have inputRoom : fields.header.length ≤ (pub 0).val := by
    rw [fields.header_length,scalar.input_extent]
    exact fit.input
  have bootInput : fields.ContainsInput mb := (fields.containsInput_initial w).boot pub 31 inputRoom
  have cap : (serialized (pre ++ List.ofFn extension)).length ≤ L.processors*stripe.width := by
    simp only [serialized_length,List.length_append,List.length_ofFn]
    change (pre.length+81)*w ≤ f.processors*width a.count f.processors
    rw [← count]
    exact capacity a.count f.processors fit.procs
  have same := joint.stripe_install_eq true stripe _ (by simp) (Nat.zero_lt_succ _) cap
  have loaded : (stripe.install fields (serialized (pre++List.ofFn extension))).ContainsInput mb := by rw [same]; exact bootInput
  obtain ⟨fs,z,wide,ct,_⟩ := initialize_run a f pub mac b mb pre extension fields bootFields.broadcast
    bootFields.pins bootFields.advice fit bootFields.extension count room space loaded
  let dest := stripe.image f.stride mb a.count
  let mt := ExtendedFrame.installed dest (pub 0).val extension
  have below (j : ℕ) (hj : j < (pub 0).val+31) : mt j = mb j := by
    apply (ExtendedFrame.installed_outside dest (pub 0).val extension j (.inl hj)).trans
    exact stripe.image_outside mb (.inl (by change j < a.dst; have := space.separate; omega))
  have keep : fields.ContainsInput mt := fun j hj =>
    (below _ (by have := hj.trans_le inputRoom; omega)).trans (bootInput j hj)
  have post : PacketFrame L f a pre.length w (readings pub) (readings mt) :=
    bootFields.congr fun i hi => by
      change (mt ((pub 0).val+i)).val = (mb ((pub 0).val+i)).val
      exact congrArg Fin.val (below _ (by omega))
  let snap : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank :=
    ⟨bs++fs,z,mt,boot.seq wide,keep,post.broadcast,fit⟩
  refine ⟨snap,post,fun i => ExtendedFrame.installed_at ..,fun i => ?_,?_⟩
  · exact (below _ (by have := i.isLt; omega)).trans (by
      simp only [mb,bootMemory,Nat.le_add_right,Nat.add_sub_cancel_left,i.isLt,and_self,dite_true]
      apply congrArg pub; apply Fin.ext
      exact (Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val+1 < 32)).symm)
  · change traceCost (bs++fs) ≤ 126+_
    exact (Transmission.cost_append bs fs).trans_le (Nat.add_le_add bc.le ct)

/-- Every actual jointly installed packet yields the post-startup snapshot for
the common-tag theorem and the pin frame for the unit and evaluation branches. -/
theorem wideBootSnapshot (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (a : AdviceLayout) (pre : List (Word w)) (extension : Fin 81 → Word w)
    (D : Packing.Directory.Layout) (start tail : ℕ) (geom : Stripe) (geomBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) :
    let L := G.pinLayout u ibase hbase starbase
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let stripe := bootStripe a f (pre.length+81)
    PacketFrame L f a pre.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val →
    a.count = (pre.length+81)*w → a.offset+width a.count f.processors ≤ f.literal →
    ExtendedFrame.Fits w (pub 0).val a.dst pre.length →
    JointImage D start tail stripe geom (serialized (pre ++ List.ofFn extension)) geomBits strings u.val fields →
    ∃ b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank,
      Frame L (readings pub) (readings b.mem) ∧ traceCost b.events ≤ wideStartupBudget w a.count := by
  intro L f fields stripe scalar fit count room space joint
  obtain ⟨b,frame,_,_,time⟩ := wideBootSnapshot_fields G u pin ext ibase hbase starbase header dst
    pub mac bank a pre extension D start tail geom geomBits strings scalar fit count room space joint
  exact ⟨b,frame.pins,time⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalUnitTraceDispatch.lean
section

/-! # The unit path with the all-batch finite-field startup

After any deterministic unsigned prefix delivering the actual physical words, the
zero-tag selector enters the unit check. The trace bijection uses the full fetched
program with this prefix, so it also applies to the wide field-valued startup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w m g : ℕ} {Q Γ : Type} {K : Type*} [Field K]

private theorem deterministic_branch_trace {L : Layout} (fields : ProcessorFields L)
    (pub : Arg → Word w) (bank : Bank w) (actual alt : Code)
    (fallsThrough : actual.withoutAccept = true) (det : alt.deterministic = true)
    (unsigned : alt.unsigned = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    {ct ticks burst clock : ℕ} (budget : ct ≤ ticks) {ok : Prop} {post : NatState → Prop}
    (test : TestRun pub (TeamSiteEvents.macros lib fuel) actual bank (processorMemory fields w) ct ok post)
    (mirror : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) actual bank (processorMemory fields w) es t mt →
      Runs pub (TeamSiteEvents.macros lib fuel) alt bank (processorMemory fields w) es t mt) :
    let M := processorMachine actual pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift ok) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct actual.program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro M
  have runs (p : NativePath M ticks burst clock) : ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel)
      actual bank (processorMemory fields w) p.val t mt := ((Code.execute_iff_runs fallsThrough).mp p.property.1).1
  have yes (p : NativePath M ticks burst clock) : ok := by
    obtain ⟨_,_,h⟩ := runs p
    exact (test.sound h).1
  refine ⟨⟨Equiv.ofBijective (fun p => (⟨yes p⟩ : PLift ok)) ⟨?_,?_⟩⟩,?_⟩
  · intro p q _
    obtain ⟨_,_,hp⟩ := runs p
    obtain ⟨_,_,hq⟩ := runs q
    exact Subtype.ext ((mirror hp).unique_of_deterministic det (mirror hq)).1
  · intro h
    obtain ⟨es,t,mt,run,ct',_⟩ := test.complete h.down
    have hAlt := mirror run
    have extra (e) (he : e ∈ es) : e.action.extra = 0 := by
      obtain ⟨probe,hp⟩ := ordinary_of_deterministic hAlt det e he
      rw [hp]; rfl
    refine ⟨⟨es,run.execute,ct'.trans budget,fun e he => (extra e he).le.trans (Nat.zero_le _),?_⟩,Subsingleton.elim ..⟩
    intro e he
    rw [(hAlt.unsigned_events unsigned e he).1]
    exact Nat.zero_le _
  · intro p
    obtain ⟨_,_,run⟩ := runs p
    have hAlt := mirror run
    exact pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
      (ordinary_of_deterministic hAlt det) (fun e he => (hAlt.unsigned_events unsigned e he).2)

variable {R r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {u : Fin (R+1)} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
  {ibase hbase starbase header dst : ℕ} {pub : Arg → Word w} {bank : Bank w}

/-- The local trace index for a full wide-boot field machine, at its zero header bit.
The numerical field outputs of all private routines are arbitrary. -/
theorem BootSnapshot.unitTrace (advised : Fin d → Bool)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    (b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub (TeamSiteEvents.macros lib fuel) bank)
    (eval : Code) (fallsThrough : (dispatchTable wideStartup eval).withoutAccept = true)
    (ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let L := G.pinLayout u ibase hbase starbase
    let fields := G.processorFields u pin ext ibase hbase starbase
    (∀ i : Fin d, b.mem (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat) →
    readings b.mem (f.addr f.partner 0) = 0 → Frame L (readings pub) (readings b.mem) →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) → (L.team = 0 → IdentityFits L w) →
    traceCost b.events + (f.readTicks+(2+unitBudget f L)) ≤ ticks →
    let M := processorMachine (dispatchTable wideStartup eval) pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin advised ext)) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (dispatchTable wideStartup eval).program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro f L fields ref zero frame stride count room apart pins budget
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib fuel
  have hw : 0 < w := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    have := b.fit.frame; have := b.fit.out; simp at *; omega
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst b.mem b.input b.fit).1
  have localTest := broadcast_unit f L eval pub mac b.registers b.mem b.frame b.fit bits zero frame
    stride count room apart pins
  have tailTest := localTest.mono le_rfl (G.unitTest_iff u pin advised ext header dst ibase hbase starbase b.mem
    b.input ref hw room) (fun _ h => h)
  have test : TestRun pub mac (dispatchTable wideStartup eval) bank (processorMemory fields w)
      (traceCost b.events+(f.readTicks+(2+unitBudget f L))) (LocalUnit u pin advised ext)
      (fun _ => True) := by
    constructor
    · intro ok
      obtain ⟨es,z,mz,go,cost,_⟩ := tailTest.complete ok
      exact ⟨b.events++es,z,mz,b.run.seq go,(Transmission.cost_append ..).trans_le
        (Nat.add_le_add_left cost _),trivial⟩
    · intro es z mz run
      obtain ⟨s,m,_,_,_,boot,tail⟩ := Runs.seq_iff.mp run
      obtain ⟨_,rfl,rfl⟩ := boot.unique_of_deterministic (by decide) b.run
      exact ⟨(tailTest.sound tail).1,trivial⟩
  apply deterministic_branch_trace fields pub bank _ (dispatchTable wideStartup unit) fallsThrough
    (by decide) (by decide) lib ret fuel budget test
  intro es z mz run
  obtain ⟨s,m,fs,gs,joined,pre,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic (by decide) b.run
  obtain ⟨bb,mm,hs,qs,rfl,bc,branch⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,stable,copy⟩ := (readBroadcast_test f pub mac _ _ b.frame b.fit bits).sound bc
  have at0 : (mm f.dst).val = 0 := by
    change readings mm f.dst = _
    change readings mm = f.copied (readings b.mem) f.header at copy
    rw [copy,←Nat.add_zero f.dst,f.copied_at _ b.fit.branch,zero]
  obtain ⟨body,eq,inside⟩ := (select_iff f eval bb mm stable).mp branch
  exact Runs.seq_iff.mpr ⟨_,_,fs,hs++qs,joined,pre,Runs.seq_iff.mpr ⟨_,_,hs,qs,rfl,bc,
    (select_iff f unit bb mm stable).mpr ⟨body,eq,by simpa only [at0,ite_true] using inside⟩⟩⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalUnitTraceSplit.lean
section

/-! # Partition of the field-weighted native tuples by their common physical tag -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {eval : Code}

/-- A successful ordinary or wide dispatch cannot halt early if its startup
and evaluation branch fall through. -/
theorem dispatchTable_withoutAccept {boot : Code} (hb : boot.withoutAccept = true)
    (he : eval.withoutAccept = true) : (dispatchTable boot eval).withoutAccept = true := by
  simp only [dispatchTable,Code.withoutAccept,hb,select,he,
    show unit.withoutAccept = true by decide,show readBroadcast.withoutAccept = true by decide,
    Bool.and_self]

/-- A common bit partitions the nonzero-weight original tuples, without changing the
underlying tuple or any of its private chronological events. -/
noncomputable def splitOnTag {X : Type*} (tag : Fin (R+1) → ℕ)
    (common : X → ∃ v : Bool, ∀ u, tag u = v.toNat) :
    X ≃ ({_x : X // ∀ u, tag u = 0} ⊕ {_x : X // ∀ u, tag u = 1}) := by
  classical
  refine (Equiv.sumCompl (fun _ : X => ∀ u, tag u = 0)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun x => ?_))
  constructor
  · intro h
    obtain ⟨v,hv⟩ := common x
    cases v with
    | false => exact (h hv).elim
    | true => exact hv
  · intro h h'
    have a := h 0
    have b := h' 0
    omega

/-- The actual finite-field evaluator's nonzero trace tuples split into its unit
and evaluation fibers. A mixed zero/one reference input has no successful tuple. -/
noncomputable def wideTupleTagEquiv {K : Type*} [Field K]
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (bank : Fin (R+1) → Bank w)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      wideStartup (pub u) (mac u) (bank u)) (he : eval.withoutAccept = true) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let tag (u) := readings (snap u).mem ((f u).addr (f u).partner 0)
    let M (u) := processorMachine (dispatchTable wideStartup eval) (pub u) (mac u) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ (bnd : ∀ u, Bounds r (M u).inputSize) (weight : NativeTuple M bnd → K),
      let Paths := {p : NativeTuple M bnd // weight p ≠ 0}
      Paths ≃ ({_p : Paths // ∀ u, tag u = 0} ⊕ {_p : Paths // ∀ u, tag u = 1}) := by
  intro f tag M bnd weight Paths
  apply splitOnTag tag
  intro x
  exact acceptedTuple_commonTag ibase hbase starbase header dst pub mac bank snap (by decide)
    (dispatchTable_withoutAccept (by decide) he) bnd x.val

/-- The actual wide-boot tuple on the zero tag reindexes onto the one unit summand.
The startup snapshots may come from any field-machine prefix and batch size. -/
theorem wide_unitTuple {K ι : Type*} [Field K] {Q Γ : Type} {m g : ℕ}
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (bank : Fin (R+1) → Bank w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      wideStartup (pub u) (TeamSiteEvents.macros lib fuel) (bank u)) (he : eval.withoutAccept = true)
    (ref : Fin (R+1) → Fin d → Bool) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let L (u) := G.pinLayout u (ibase u) (hbase u) (starbase u)
    let M (u) := processorMachine (dispatchTable wideStartup eval) (pub u) (TeamSiteEvents.macros lib fuel) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ bnd : ∀ u, Bounds r (M u).inputSize,
      (∀ u, (∀ i : Fin d, (snap u).mem (starbase u+i.val) = TeamTapeInputEmit.word w (ref u i).toNat) ∧
        readings (snap u).mem ((f u).addr (f u).partner 0) = 0 ∧
        Frame (L u) (readings (pub u)) (readings (snap u).mem) ∧
        (L u).stride < 2^w ∧ (L u).count < 2^w ∧ (L u).width ≤ (L u).count ∧
        ((L u).starbase+(L u).width ≤ (f u).dst ∨ (f u).dst+(f u).header ≤ (L u).starbase) ∧
        ((L u).team = 0 → IdentityFits (L u) w) ∧
        traceCost (snap u).events + ((f u).readTicks+(2+unitBudget (f u) (L u))) ≤ (bnd u).ticks) →
      let weight (u) (p : NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock) :=
        FieldProcessor.pathProduct (dispatchTable wideStartup eval).program (pub u) lib ret fuel ⟨0,bank u⟩ p.val
      ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
        {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0},
        ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  intro f L M bnd h weight
  apply unitTuple_decode M bnd weight pin ref ext
  intro u
  obtain ⟨href,hzero,hframe,hs,hc,hr,ha,hi,ht⟩ := h u
  exact (snap u).unitTrace (ref u) lib ret fuel eval (dispatchTable_withoutAccept (by decide) he)
    (bnd u).ticks (bnd u).burst (bnd u).privateClock href hzero hframe hs hc hr ha hi ht

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalUnitTraceSelected.lean
section

/-! # Reindexing positive-tag wide-boot native traces onto their evaluation-body returns

Every bounded body return extends to the unique accepted full trace on the true
initialized RAM, with the original chronological choices and final registers.
Only the actual startup, broadcast and two dispatch ticks are deducted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open private within_prefix from OAI.Computability.BorderVNP.GeometryOutputPrefix

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
  {boot eval : Code} {bank mem pre post after hs b mb}

private def enterBody (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (header : Runs pub mac readBroadcast post after hs b mb) (stable : f.Stable (readings b))
    (positive : (mb f.dst).val ≠ 0) (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
    Returns (dispatchTable boot eval) pub mac bank mem := by
  have branch : Runs pub mac (select eval) b mb (dispatchEvents f mb x.val.1) x.val.2.1 x.val.2.2 :=
    (select_iff f eval b mb stable).mpr ⟨_,rfl,by simpa only [positive,ite_false] using x.property⟩
  exact ⟨(pre++(hs++dispatchEvents f mb x.val.1),x.val.2),startup.seq (header.seq branch)⟩

private noncomputable def bodyReturnsEquiv (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (det : boot.deterministic = true) (header : Runs pub mac readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) :
    Returns eval pub mac (Function.update b 10 (mb f.dst)) mb ≃ Returns (dispatchTable boot eval) pub mac bank mem := by
  apply Equiv.ofBijective (enterBody f startup header stable positive)
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    change (pre++(hs++dispatchEvents f mb x.val.1),x.val.2) =
      (pre++(hs++dispatchEvents f mb y.val.1),y.val.2) at e
    obtain ⟨events,state⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (by simpa [dispatchEvents] using events) state)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨_,_,_,_,rfl,first,next⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := startup.unique_of_deterministic det first
    obtain ⟨_,_,_,_,rfl,bc,sel⟩ := Runs.seq_iff.mp next
    obtain ⟨rfl,rfl,rfl⟩ := header.unique_of_deterministic (by decide) bc
    obtain ⟨body,rfl,go⟩ := (select_iff f eval b mb stable).mp sel
    exact ⟨⟨(body,z,mz),by simpa only [positive,ite_false] using go⟩,rfl⟩

private theorem prefixBounds (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (det : boot.deterministic = true) (unsigned : boot.unsigned = true)
    (header : Runs pub mac readBroadcast post after hs b mb) :
    Within (pre.length+hs.length+2) 0 0 (dispatchPrefix f mb pre hs) ∧
    traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
  have cost : traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
    simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
    change traceCost pre + (traceCost hs + 2) = _
    rw [startup.deterministic_cost det,header.deterministic_cost (by decide)]
    omega
  have ordinary {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt)
      (d : c.deterministic = true) (u : c.unsigned = true) (e) (he : e ∈ es) :
      e.action.extra = 0 ∧ e.choices = [] := by
    obtain ⟨p,hp⟩ := ordinary_of_deterministic r d e he
    exact ⟨by rw [hp]; rfl,(r.unsigned_events u e he).1⟩
  have unitEvents (e : TeamRAM.Event w) (he : e ∈ dispatchPrefix f mb pre hs) :
      e.action.extra = 0 ∧ e.choices = [] := by
    simp only [dispatchPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h | h | rfl | rfl
    · exact ordinary startup det unsigned _ h
    · exact ordinary header (by decide) (by decide) _ h
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  exact ⟨⟨cost.le,fun e he => (unitEvents e he).1.le,fun e he => by rw [(unitEvents e he).2]; rfl⟩,cost⟩

/-- Bijection from charged body returns at the actual post-broadcast memory onto full
native traces. The event equation identifies the appended trace, including every
old word and every branch choice in the private library. -/
theorem charged_positiveBodyEquiv {L : Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (startup : Runs pub mac wideStartup bank (processorMemory fields w) pre post after)
    (header : Runs pub mac readBroadcast post after hs b mb) (stable : f.Stable (readings b))
    (positive : (mb f.dst).val ≠ 0) (he : eval.withoutAccept = true)
    (ticks burst clock : ℕ) (fits : pre.length+hs.length+2 ≤ ticks) :
    let M := processorMachine (dispatchTable wideStartup eval) pub mac bank fields
    ∃ E : {x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb //
        Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1} ≃ NativePath M ticks burst clock,
      ∀ x, (E x).val = dispatchPrefix f mb pre hs ++ x.val.val.1 := by
  intro M
  let lift := bodyReturnsEquiv (eval := eval) f startup (by decide) header stable positive
  have hc := dispatchTable_withoutAccept (boot := wideStartup) (by decide) he
  let conv := lift.trans (returnAcceptEquiv (dispatchTable wideStartup eval) pub mac bank (processorMemory fields w) hc)
  have events (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
      (conv x).val.2 = dispatchPrefix f mb pre hs ++ x.val.1 := by
    change pre++(hs++dispatchEvents f mb x.val.1) = _
    simp [dispatchPrefix,dispatchEvents]
  have budgets (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
      Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1 ↔
        Within ticks burst clock (conv x).val.2 := by
    rw [events]
    have hp := prefixBounds f startup (by decide) (by decide) header
    exact (within_prefix hp.1 hp.2 fits).symm
  let E := (conv.subtypeEquiv budgets).trans
    (boundedAcceptEquiv (dispatchTable wideStartup eval) pub mac bank fields ticks burst clock)
  exact ⟨E,fun x => events x.val⟩

variable {R r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
  {u : Fin (R+1)} {ibase hbase starbase header dst : ℕ}

/-- The full positive-tag tuple really starts its evaluator body in the unique
post-broadcast bank and memory. The reindex uses the remaining exact tick budget,
preserves every event of the body, and prepends only the true deterministic prefix. -/
theorem BootSnapshot.positiveBody (snap : BootSnapshot G u pin ext ibase hbase starbase header dst
      wideStartup pub mac bank) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let M := processorMachine (dispatchTable wideStartup eval) pub mac bank fields
    f.Agrees (readings snap.mem) → readings snap.mem (f.addr f.partner 0) = 1 →
    traceCost snap.events + f.readTicks + 2 ≤ ticks →
    ∃ (hs : List (TeamRAM.Event w)) (b : Bank w) (mb : Memory w),
      Runs pub mac readBroadcast snap.registers snap.mem hs b mb ∧
      readings mb = f.copied (readings snap.mem) f.header ∧ f.Stable (readings b) ∧
      ∃ E : {x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb //
          Within (ticks-(snap.events.length+hs.length+2)) burst clock x.val.1} ≃ NativePath M ticks burst clock,
        ∀ x, (E x).val = dispatchPrefix f mb snap.events hs ++ x.val.val.1 := by
  intro f fields M agree positive ticksFit
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst snap.mem snap.input snap.fit).1
  obtain ⟨hs,b,mb,go,cost,stable,copied⟩ :=
    (readBroadcast_test f pub mac _ _ snap.frame snap.fit bits).complete agree
  change readings mb = f.copied (readings snap.mem) f.header at copied
  have branch : (mb f.dst).val ≠ 0 := by
    change readings mb f.dst ≠ 0
    rw [copied,←Nat.add_zero f.dst,f.copied_at _ snap.fit.branch,positive]
    decide
  have hfit : snap.events.length+hs.length+2 ≤ ticks := by
    rw [snap.run.deterministic_cost (by decide)] at ticksFit
    rw [go.deterministic_cost (by decide)] at cost
    omega
  exact ⟨hs,b,mb,go,copied,stable,charged_positiveBodyEquiv fields f snap.run go stable branch he _ _ _ hfit⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAFiniteScalarBatch.lean
section

/-! # Chronological finite-field scalar calls after the owned cell validators

The fixed stage reloads the prepared compact task table, obtains each actual
tail width by its global call-row number, and executes one field routine.
Its sole successful chronology includes all ordinary packing stores and one
field-returning burst per owned cell, with no new choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM CellDispatch Finset

/-- Reload the concrete frame and task-directory operands after the signed validators. -/
def setup : Code := .block [readFrame 40 62 63 30,readFrame 41 62 63 89,readFrame 42 62 63 90,
  readFrame 50 62 63 14,readFrame 51 62 63 92,.constant 52 7,.binary .add 51 51 52,.load 51 51,
  .constant 52 3,.constant 43 0,.constant 44 7,.constant 47 1]

/-- Fixed scalar suffix entry with one loop iteration per owned typed task. -/
def code : Code := .seq setup (.whileLt 43 42 body)

/-- The scalar suffix writes only packed count words into the existing cell scratch arenas. -/
def written {w : ℕ} (m : Memory w) (rows : ℕ → Row) : ℕ → Memory w
  | 0 => m
  | i+1 => (rows i).image (written m rows i)

/-- Recognize a native private call, including a call on a zero-length interval. -/
def isBurst {w : ℕ} (e : TeamRAM.Event w) : Bool := match e.action with
  | .burst .. => true
  | .ordinary .. => false

/-- Every private call in the scalar suffix, in instruction order. -/
def bursts {w : ℕ} (es : List (TeamRAM.Event w)) := es.filter isBurst

/-- The one genuine scalar return at the indicated owned cell. -/
def Row.event (r : Row) (w : ℕ) := FiniteScalarCall.event r.task.cell.scratchBase (r.words w)

private theorem noBursts {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c s m es t mt} (run : Runs pub mac c s m es t mt) (h : c.deterministic=true) : bursts es=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨p,action⟩ := FiniteDiagonal.ordinary_of_deterministic run h e he
  simp [isBurst,action]

private theorem rowBursts {w : ℕ} (r : Row) : bursts [r.event w,tick w] = [r.event w] := rfl

private theorem setup_run {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : (pub 0).val+92 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (tableWord : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (callWord : (m ((pub 0).val+14)).val=calls)
    (control : (m ((pub 0).val+92)).val+7 < 2^w) (tailWord : (m ((m ((pub 0).val+92)).val+7)).val=tails) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready table count calls tails 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide:=true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readings]
    have nz : w ≠ 0 := by rintro rfl; simp at frame
    omega
  obtain ⟨es,t,r,c,hr⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨_,t,r,c,?_⟩
  change (readings t 40=w ∧ readings t 41=table ∧ readings t 42=count ∧ readings t 43=0 ∧
    readings t 44=7 ∧ readings t 47=1) ∧ readings t 50=calls ∧ readings t 51=tails ∧ readings t 52=3
  rw [hr]
  simp (config := {decide:=true}) [setup,readFrame,Code.block,Code.evalNat,addressOp,readings,width,tableWord,len,callWord,tailWord]

private theorem loop {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (m : Memory w) (rows : ℕ → Row) (hw : 0 < w) (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written m rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (scalar : ∀ i < count, ∀ bs, mac 1 ((rows i).words w) bs = if bs.isEmpty then some .plus else none)
    (i : ℕ) (hi : i ≤ count) (s : Bank w) (ready : Ready table count calls tails i s) :
    ∃ es t, Runs pub mac (.whileLt 43 42 body) s (written m rows i) es t (written m rows count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range' i (count-i)).map (fun j => (rows j).event w) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs v mv, Runs pub mac (.whileLt 43 42 body) s (written m rows i) fs v mv →
        fs=es ∧ v=t ∧ mv=written m rows count := by
  have hindex := ready.1.2.2.2.1
  have hcount := ready.1.2.2.1
  by_cases endRow : i=count
  · rw [endRow]
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by omega
    refine ⟨[tick w],s,.whileDone guard,?_,?_,?_,fun _ _ _ r => while_last r guard⟩
    · change 1 ≤ _; omega
    · simp [bursts,isBurst,tick]
    · simp [tick]
  · have lt : i<count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by omega
    obtain ⟨pre,u,v,ordinary,first,cost,next,unique⟩ := body_run (pub:=pub) (mac:=mac) (rows i) s
      (written m rows i) hw ready (source i lt) (fit i lt) lt space (scalar i lt)
    let one := pre++[(rows i).event w,tick w]
    change Runs pub mac body s (written m rows i) one v (written m rows (i+1)) at first
    obtain ⟨ys,t,rest,cy,byes,clean,only⟩ := loop pub mac m rows hw space source fit scalar (i+1) lt v next
    refine ⟨_,t,.whileStep guard first rest,?_,?_,?_,?_⟩
    · change 1+traceCost (one++ys) ≤ _
      rw [show traceCost (one++ys) = traceCost one+traceCost ys from VPVNP.RAMBuckets.cost_append ..,sum_eq_sum_Ico_succ_bot lt]
      change traceCost one ≤ (rows i).cost w at cost
      omega
    · have bp := noBursts ordinary (by decide)
      have br := rowBursts (w:=w) (rows i)
      have hr : count-i = (count-(i+1))+1 := by omega
      simp only [bursts] at bp br byes ⊢
      have firstFalse : isBurst (tick w) = false := rfl
      simp only [List.filter_cons,firstFalse,Bool.false_eq_true,ite_false,one,List.filter_append,bp,br,byes,List.nil_append,hr,
        List.range'_succ,List.map_cons,List.singleton_append]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rfl,rfl⟩
      · rcases List.mem_append.mp he with h | h
        · rcases List.mem_append.mp h with h | h
          · exact ordinary.unsigned_events (by decide) _ h
          · rcases List.mem_cons.mp h with rfl | h
            · exact ⟨rfl,rfl⟩
            · obtain rfl := List.mem_singleton.mp h; exact ⟨rfl,rfl⟩
        · exact clean _ h
    · intro fs b mb r
      obtain ⟨gs,a,ma,zs,rfl,step,ending⟩ := while_next r guard
      obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ step
      obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ ending
      exact ⟨rfl,rfl,rfl⟩
termination_by count-i

/-- The actual native suffix has one returning chronology. The private calls are
exactly the ordered fixed-macro events on the bit-major reports, with no further
private guesses and with total RAM charge linear in the true supplied tail sizes. -/
theorem run {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rows : ℕ → Row) (frame : (pub 0).val+92 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (tableWord : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (callWord : (m ((pub 0).val+14)).val=calls)
    (control : (m ((pub 0).val+92)).val+7 < 2^w) (tailWord : (m ((m ((pub 0).val+92)).val+7)).val=tails)
    (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written m rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (scalar : ∀ i < count, ∀ bs, mac 1 ((rows i).words w) bs = if bs.isEmpty then some .plus else none) :
    ∃ es t, Runs pub mac code s m es t (written m rows count) ∧
      traceCost es ≤ setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs v mv, Runs pub mac code s m fs v mv → fs=es ∧ v=t ∧ mv=written m rows count := by
  obtain ⟨gs,u,init,cs,ready⟩ := setup_run pub mac s m frame width tableWord len callWord control tailWord
  have hw : 0 < w := by cases w with
    | zero => simp at frame
    | succ w => exact Nat.zero_lt_succ w
  obtain ⟨ys,t,rest,cy,bs,cl,only⟩ := loop pub mac m rows hw space source fit scalar 0 (Nat.zero_le _) u ready
  refine ⟨_,t,init.seq rest,?_,?_,?_,?_⟩
  · rw [show traceCost (gs++ys)=traceCost gs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    rw [Nat.Ico_zero_eq_range] at cy
    omega
  · have zero := noBursts init (by decide)
    change bursts (gs++ys) = _
    rw [show bursts (gs++ys) = bursts gs++bursts ys from List.filter_append ..,zero,List.nil_append,bs]
    simp [List.range_eq_range']
  · exact fun e he => (List.mem_append.mp he).elim (init.unsigned_events (by decide) e) (cl e)
  · intro fs v mv r
    obtain ⟨zs,a,ma,ss,rfl,first,ending⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := init.unique_of_deterministic (by decide) first
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ ending
    exact ⟨rfl,rfl,rfl⟩

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAFiniteScalarPhysical.lean
section

/-! # The native scalar suffix with the actual finite-field routine installed

The ordinal for each scalar is fixed in the finite control. A cell supplies
only its bit-major digit bank, as physically addressed in the task table.
All extracted private events and their finite-field outputs agree with
the original cell subtotals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM TeamSite FiniteScalarRounds FiniteScalarLibrary

/-- On a well-formed finite-field row the fixed library at slot one has only the
empty successful choice string. Its unique native return is the row's field multiplier. -/
theorem Row.scalar {Q : Type} {m d w fuel : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (r : Row) (c : Index F → Fin d → Bool) (hw : 0 < w) (claims : r.claims=stream F c)
    (clock : 2*d*Fintype.card F < fuel) :
    (∀ bs, TeamSiteEvents.macros (combine F lib) fuel 1 (r.words w) bs =
      if bs.isEmpty then some .plus else none) ∧
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel (r.event w) =
      some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) := by
  constructor
  · intro bs
    rw [Row.words,claims]
    exact macro_one F lib c hw fuel clock bs
  · have oldWords : (r.event w).old=CompactFrame.pack w (stream F c) := congrArg (CompactFrame.pack w) claims
    rw [scalar_return F lib old c hw (r.event w) fuel oldWords clock]
    rfl

/-- The checked digit suffix is physically present whenever the real task's external
bank is the supplied-port prefix followed by that digit bank. -/
theorem Row.source {w : ℕ} (r : Row) (m : Memory w) (bank : r.task.cell.external = r.supplied ++ r.claims)
    (actual : CompactWrite.Source m r.task.cell.externalBase r.task.cell.external) :
    CompactWrite.Source m r.src r.claims := by
  rw [bank] at actual
  intro i hi
  have h := actual (r.supplied.length+i) (by simp;omega)
  simpa only [Row.src,Nat.add_assoc,List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] using h

/-- Every private event of the true scalar-stage chronology receives its original
field product. Retaining the event itself also distinguishes a zero field return
from a failing count validation at the preceding signed cell. -/
theorem field_run {Q : Type} {w m table count calls tails fuel : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (rows : ℕ → Row)
    (d : ℕ → ℕ) (claim : (i : ℕ) → Index F → Fin (d i) → Bool)
    (frame : (pub 0).val+92 < 2^w) (width : (mem ((pub 0).val+30)).val=w)
    (tableWord : (mem ((pub 0).val+89)).val=table) (len : (mem ((pub 0).val+90)).val=count)
    (callWord : (mem ((pub 0).val+14)).val=calls) (control : (mem ((pub 0).val+92)).val+7 < 2^w)
    (tailWord : (mem ((mem ((pub 0).val+92)).val+7)).val=tails) (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written mem rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (streamAt : ∀ i < count, (rows i).claims=stream F (claim i))
    (clock : ∀ i < count, 2*d i*Fintype.card F < fuel) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    ∃ es t, Runs pub mac code s mem es t (written mem rows count) ∧
      traceCost es ≤ setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (bursts es).map (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel) =
        (List.range count).map (fun j => some (∏ i, (Fintype.equivFin F).symm i ^
          FieldPowers.digits (List.ofFn (claim j i)))) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ gs v mu, Runs pub mac code s mem gs v mu → gs=es ∧ v=t ∧ mu=written mem rows count := by
  intro mac
  have hw : 0 < w := by cases w with
    | zero => simp at frame
    | succ w => exact Nat.zero_lt_succ w
  have h (i : ℕ) (hi : i < count) := (rows i).scalar F lib old (claim i) hw (streamAt i hi) (clock i hi)
  obtain ⟨es,t,r,cost,events,clean,unique⟩ := run pub mac s mem rows frame width tableWord len callWord
    control tailWord space source fit (fun i hi => (h i hi).1)
  refine ⟨es,t,r,cost,events,?_,clean,unique⟩
  rw [events,List.map_map]
  exact List.map_congr_left (fun i hi => (h i (List.mem_range.mp hi)).2)

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAFiniteScalarMemory.lean
section

/-! # Live scalar suffixes after signed packet construction

All task headers, exterior words and tail widths precede the reusable scratch
arena. The signed validators publish only to their own argument fields.
The subsequent finite-field suffix packs therefore recover the actual claims
of each checked cell from the same shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM Packing.Directory.ISA TypedTaskBuilder

variable {w : ℕ}

/-- A scalar pack does not touch an address below every task's scratch interval. -/
theorem written_below (m : Memory w) (rows : ℕ → Row) (i a : ℕ)
    (below : ∀ k < i, a < (rows k).task.cell.scratchBase) : written m rows i a = m a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [written,Row.image,putWords_outside _ _ _ _ (.inl (below i (Nat.lt_succ_self _)))]
    exact ih (fun j h => below j (Nat.lt_succ_of_lt h))

/-- Reusing a signed task's scratch arena leaves enough words to pack its checked
tail. This also holds for a cell with zero report bits. -/
theorem Row.pack_le (r : Row) (hw : 2 ≤ w) (bank : r.task.cell.external=r.supplied++r.claims) :
    (r.words w).length ≤ r.task.cell.payload.length := by
  rw [Row.words,CompactFrame.length_pack,←CompactFrame.wordCount,CompactFrame.wordCount_terminator (by omega)]
  have div : (2*r.claims.length)/w ≤ r.claims.length := by
    calc _ ≤ (w*r.claims.length)/w := Nat.div_le_div_right (Nat.mul_le_mul_right _ hw)
         _ = _ := Nat.mul_div_cancel_left _ (by omega)
  simp only [CellPacket.Task.payload,CellPacket.envelope,RationalHitting.StackLanguage.codeWord_length,bank,List.length_append]
  omega

variable (l : Layout) (publicMem : ℕ → ℕ) (rows : ℕ → Row)

/-- The exterior inputs, actual counts, and native task rows survive the complete
signed preparation and all earlier scalar scratch stores. -/
theorem live {original : Memory w} (room : l.Room publicMem w) (ar : l.Arenas publicMem w (fun j => (rows j).task))
    (tailRange : l.SourceRange l.tails l.cells)
    (ids : ∀ i < l.before publicMem l.cells, (rows i).cell=globalCell l publicMem i)
    (stored : ∀ i < l.before publicMem l.cells, (rows i).task.Stored original l.tasks i)
    (data : ∀ i < l.before publicMem l.cells, (rows i).task.cell.Stored original)
    (bank : ∀ i < l.before publicMem l.cells, (rows i).task.cell.external=(rows i).supplied++(rows i).claims)
    (tail : ∀ i < l.before publicMem l.cells, (original (l.tails+(rows i).cell)).val=(rows i).claims.length) :
    let count := l.before publicMem l.cells
    let after := TypedBatch.written original (fun j => (rows j).task) count
    ∀ i < count, Stored (rows i) (written after rows i) l.tasks l.calls l.tails i ∧ Fits (rows i) w l.tails := by
  intro count after i hi
  let r := rows i
  have global : r.cell < l.cells := by rw [show r.cell = _ from ids i hi]; exact (global_spec l publicMem hi).1
  have count_le : count ≤ l.cells := l.before_le publicMem l.cells
  have keep (a : ℕ) (below : a < l.scratch) (apart : a < l.calls ∨ l.calls+3*l.cells ≤ a) :
      written after rows i a = original a := by
    rw [written_below after rows i a (fun j hj => by
      have sr := (ar.starts j (hj.trans hi)).2.1
      change (rows j).task.cell.scratchBase = _ at sr
      omega)]
    exact TypedBatch.preserve original (fun j => (rows j).task) (i:=0) (Nat.zero_le _) a
      (fun j _ hj => TypedTaskBuilder.below l publicMem ar hj below apart)
  have header (k : ℕ) (hk : k < 7) : written after rows i (l.tasks+7*i+k)=original (l.tasks+7*i+k) := by
    apply keep
    · have h := ar.table; omega
    · rcases room.ownerTasks with z|z <;> omega
  have ext := ar.external i hi
  change l.SourceRange r.task.cell.externalBase r.task.cell.external.length at ext
  have len := congrArg List.length (bank i hi)
  change r.task.cell.external.length = (r.supplied++r.claims).length at len
  rw [List.length_append] at len
  have cellRoom := task_room l publicMem room ar hi
  change r.task.cell.Room w at cellRoom
  have st := stored i hi
  change r.task.Stored original l.tasks i at st
  have tbase := (ar.starts i hi).2.1
  change r.task.cell.scratchBase = _ at tbase
  have hw : 2 ≤ w := by
    by_contra! h
    have hf := room.frame
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ 1 by omega)
    norm_num at p
    omega
  have q := r.pack_le hw (bank i hi)
  change Stored r (written after rows i) l.tasks l.calls l.tails i ∧ Fits r w l.tails
  constructor
  · constructor
    · unfold TypedBatch.Task.Stored at st ⊢
      simp only [show written after rows i (l.tasks+7*i) = original (l.tasks+7*i) from header 0 (by decide),
        header 1 (by decide),header 2 (by decide),header 3 (by decide),header 4 (by decide),
        header 5 (by decide),header 6 (by decide)]
      exact st
    · exact (ar.starts i hi).1.trans (congrArg (l.call ·) (ids i hi).symm)
    · rw [keep _ (by have := tailRange.end_le; omega) (by rcases tailRange.calls with h|h <;> omega)]
      exact tail i hi
    · exact bank i hi
    · have bits := r.source original (bank i hi) (data i hi).external
      intro k hk
      have small := ext.end_le
      change (written after rows i (r.task.cell.externalBase+r.supplied.length+k)).val = _
      rw [keep _ (by omega) (by rcases ext.calls with h|h <;> omega)]
      exact bits _ hk
  · have sFit := cellRoom.sourceFit
    have dst := cellRoom.scratchFit
    have extEnd := ext.end_le
    refine ⟨by have := room.tails; omega,?_,?_,?_,?_,?_⟩
    · change r.task.cell.externalBase+r.supplied.length < 2^w; omega
    · change r.task.cell.externalBase+r.supplied.length+r.claims.length ≤ 2^w; omega
    · exact (Nat.add_le_add_left q _).trans dst.le
    · omega
    · left; change r.task.cell.externalBase+r.supplied.length+r.claims.length ≤ r.task.cell.scratchBase; omega

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

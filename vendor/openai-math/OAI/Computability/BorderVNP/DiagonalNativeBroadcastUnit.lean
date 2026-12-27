-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.TransmissionISA
import OAI.Computability.BorderVNP.PackedDirectoryLoop
import OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
import OAI.Computability.BorderVNP.TransmissionPinsIdentity
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import Mathlib.SetTheory.Cardinal.Finite
import OAI.Computability.BorderVNP.ParseBatchScalarExtension

-- OAI/Computability/BorderVNP/RoutingISAEvaluator.lean
section

/-! # Linking the signed diagonal evaluator's word instructions

The header reader leaves the saved branch bit at the address in register 9.
The unit branch tests all exterior words and the advised distinguished pin.
The evaluation branch performs the public placement, delivery and routing
passes before preparing owned-cell arguments and tallying their exponents.
The residue entry circuit is invoked once by team zero.

The assembler takes static finite instruction fragments for the description
transforms. Each one is inserted into the single instruction table. The
lemmas in this file concern this linkage and its native branch semantics.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM

/-- Only the team holding the matrix pins evaluates the final entry. -/
def leadEntry : Code := .block [
  readFrame 59 62 63 0, .constant 58 0, .ifEq 59 58 DiagonalResidueRAM.stagedReader .nop]

/-- The unit has no private choices. The whole exterior assignment is zero
and the distinguished team's column pin must equal the advised column. -/
def unit : Code := .seq unitLinks checkIdentityPins

/-- Public intervals become physical table entries; each team checks its
unused positions and both relay legs before receiving its local bit inputs. -/
def route : Code := .block [scheduleTable, checkPadding, checkRelays, transmitRanges]

/-- The evaluation path, in order of the concrete read and write dependencies.
The instruction fragments compute epoch placements, cube groups and transmission
intervals, local packet and cell arguments, and the verified occurrence records. -/
def evaluate (epochs groups arguments occurrences : Code) : Code := .block [
  preparePins, epochs, Packing.Directory.ISA.program, groups, route, arguments,
  callOwnedCells, occurrences, DiagonalTallyRAM.complete, leadEntry]

/-- Load the branch word saved by the broadcast scan, then take its unique
branch. The preceding reference scan has already checked the word is Boolean. -/
def select (eval : Code) : Code := .seq (.load 10 9) (.ifEq 10 0 unit eval)

/-- Assemble all fixed code and the public initialization into one word program. -/
def assemble (frame epochs groups arguments occurrences : Code) : Code := .block [
  bootFrame, readLiteralAdvice, frame, readBroadcast, select (evaluate epochs groups arguments occurrences)]

/-- The one physical memory read preceding the branch, including its actual value. -/
def branchRead {w : ℕ} (addr : ℕ) (m : Memory w) : TeamRAM.Event w :=
  ⟨.ordinary (some (addr,none)), [m addr], [], .plus⟩

/-- On the saved broadcast, running the selector amounts to two fixed unsigned
ticks followed by precisely the selected branch. This preserves the full trace,
including every private choice made in the evaluation branch. -/
theorem select_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (eval : Code) (s : Bank w) (m : Memory w)
    (stable : f.Stable (readings s)) {es t mt} :
    Runs pub macros (select eval) s m es t mt ↔
      ∃ rest, es = branchRead f.dst m :: tick w :: rest ∧
        Runs pub macros (if (m f.dst).val = 0 then unit else eval)
          (Function.update s 10 (m f.dst)) m rest t mt := by
  have dst : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have zero : (s 0).val = 0 := stable.1
  have first := Runs.load pub macros 10 9 s m
  rw [dst] at first
  let z := Function.update s 10 (m f.dst)
  have guard : z 10 = z 0 ↔ (m f.dst).val = 0 := by
    simp only [z,Function.update_self,Function.update_of_ne (by decide : (0 : Reg) ≠ 10)]
    rw [←Fin.val_inj,zero]
  constructor
  · intro run
    obtain ⟨u,mu,fs,gs,rfl,load,branch⟩ := Runs.seq_iff.mp run
    obtain ⟨rfl,rfl,rfl⟩ := load.unique_of_deterministic rfl first
    obtain ⟨rest,rfl,body⟩ := CellDispatch.eq_split branch
    exact ⟨rest,rfl,by simpa only [←guard] using body⟩
  · rintro ⟨rest,rfl,run⟩
    exact first.seq (Runs.ifEq (by simpa only [←guard] using run))

/-- The linked table has no early accept instruction if all its static
description-transform fragments return normally. -/
theorem assemble_withoutAccept {frame epochs groups arguments occurrences : Code}
    (hf : frame.withoutAccept = true) (he : epochs.withoutAccept = true)
    (hg : groups.withoutAccept = true) (ha : arguments.withoutAccept = true)
    (ho : occurrences.withoutAccept = true) :
    (assemble frame epochs groups arguments occurrences).withoutAccept = true := by
  have boot : bootFrame.withoutAccept = true := by decide
  have advice : readLiteralAdvice.withoutAccept = true := by decide
  have broadcast : readBroadcast.withoutAccept = true := by decide
  have pin : preparePins.withoutAccept = true := by decide
  have dirs : Packing.Directory.ISA.program.withoutAccept = true := by decide
  have routed : route.withoutAccept = true := by decide
  have cells : callOwnedCells.withoutAccept = true := by decide
  have tally : DiagonalTallyRAM.complete.withoutAccept = true := by decide
  have lead : leadEntry.withoutAccept = true := by decide
  have one : unit.withoutAccept = true := by decide
  simp only [assemble, select, evaluate, Code.block, Code.withoutAccept,
    boot,advice,broadcast,pin,dirs,routed,cells,tally,lead,one,hf,he,hg,ha,ho,Bool.and_self]

/-- Every accepting execution of the assembled fixed opcode table follows its
prescribed stages from program counter zero, with its exact choice tape. -/
theorem execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {frame epochs groups arguments occurrences : Code}
    (hf : frame.withoutAccept = true) (he : epochs.withoutAccept = true)
    (hg : groups.withoutAccept = true) (ha : arguments.withoutAccept = true)
    (ho : occurrences.withoutAccept = true) {s : Bank w} {m bits es} :
    let c := assemble frame epochs groups arguments occurrences
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits :=
  Code.execute_iff_runs (assemble_withoutAccept hf he hg ha ho)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeUnit.lean
section

/-! # The unit branch of the native diagonal evaluator

The branch first checks every incident exterior word and then, on team zero, compares
the true secondary pin with the advised distinguished column. It contributes one
positive accepting trace precisely when both physical tests hold.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Compose two actual read-only checks. The second starts in the registers returned
by the first and sees the same complete physical memory. -/
theorem NativeLinkCheck.seq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {ca cb : ℕ} {A B : Prop}
    (ha : NativeLinkCheck pub macros a s m ca A)
    (hb : ∀ t, NativeLinkCheck pub macros b t m cb B) :
    NativeLinkCheck pub macros (.seq a b) s m (ca+cb) (A ∧ B) := by
  constructor
  · rintro ⟨hA,hB⟩
    obtain ⟨fs,u,r,ct⟩ := ha.complete hA
    obtain ⟨gs,v,r',ct'⟩ := (hb u).complete hB
    exact ⟨_,v,r.seq r', (Transmission.cost_append fs gs).trans_le (Nat.add_le_add ct ct')⟩
  · intro es t mt r
    obtain ⟨u,mu,fs,gs,_,first,next⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,hA⟩ := ha.sound first
    obtain ⟨hm,hB⟩ := (hb u).sound next
    exact ⟨hm,hA,hB⟩

namespace Evaluator

open Pins

/-- The actual physical condition checked on the unit branch. -/
def UnitTest (f : BroadcastFrame) (L : Layout) (m : Memory w) : Prop :=
  (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) ∧ IdentityMatches L m

/-- Charged ticks for the exterior scan and the pin comparison. -/
def unitBudget (f : BroadcastFrame) (L : Layout) : ℕ :=
  f.linkCheckTicks (headerSetup.slots+1) 1 + (pinSetup.slots + 2 + L.width*(1+identityPinStep.slots))

/-- The entire unit branch validates the incident link blocks and the advised H* test in
the actual RAM image, with a concrete tick budget and exact memory preservation. -/
theorem unit_check (f : BroadcastFrame) (L : Layout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (frame : Frame L (readings pub) (readings m)) (hframe : readings pub 0 + 24 < 2^w)
    (ht : 0 < L.teams) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (pins : L.team = 0 → IdentityFits L w) :
    NativeLinkCheck pub macros unit s m (unitBudget f L) (UnitTest f L m) := by
  apply (unitLinks_check f pub macros s m image fit).seq
  intro t
  constructor
  · exact checkIdentityPins_run L pub macros m t frame hframe ht hs hc pins
  · intro fs u mu r
    exact ⟨(checkIdentityPins_effects L pub macros m t frame hframe ht hs hc pins r).1,
      (checkIdentityPins_iff L pub macros m t frame hframe ht hs hc pins).mp ⟨fs,u,mu,r⟩⟩

/-- Actual accepting native paths, including the chronological word used by each fetch. -/
def NativeAccepts (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (List Bool) × List (TeamRAM.Event w) //
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m z.1 = some z.2}

/-- A deterministic table with a single final accepting continuation has at most
one actual accepting tape and event list at fixed input registers and memory. -/
theorem nativeAccepts_subsingleton {c : Code} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (det : c.deterministic = true) (ha : c.withoutAccept = true) :
    Subsingleton (NativeAccepts c pub macros s m) := by
  constructor
  rintro ⟨⟨b,fs⟩,hb⟩ ⟨⟨b',fs'⟩,hb'⟩
  obtain ⟨⟨u,mu,rr⟩,be⟩ := (Code.execute_iff_runs ha).mp hb
  change fs.map TeamRAM.Event.choices = b at be
  obtain ⟨⟨v,mv,rr'⟩,be'⟩ := (Code.execute_iff_runs ha).mp hb'
  change fs'.map TeamRAM.Event.choices = b' at be'
  subst b; subst b'
  have same : fs = fs' := (rr.unique_of_deterministic det rr').1
  exact Subtype.ext (by simp only [same])

/-- The cardinality of a deterministic native check is its zero-one acceptance indicator. -/
theorem native_check_card {c : Code} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {bound : ℕ} {test : Prop} [Decidable test]
    (chk : NativeLinkCheck pub macros c s m bound test)
    (det : c.deterministic = true) (ha : c.withoutAccept = true) :
    Nat.card (NativeAccepts c pub macros s m) = if test then 1 else 0 := by
  have sub : Subsingleton (NativeAccepts c pub macros s m) := nativeAccepts_subsingleton det ha
  by_cases ht : test
  · rw [ite_eq_left ht, Nat.card_eq_one_iff_unique]
    obtain ⟨bs,es,run⟩ := (chk.execute_iff ha).mpr ht
    exact ⟨sub, ⟨⟨⟨bs,es⟩,run⟩⟩⟩
  · rw [ite_eq_right ht]
    have : IsEmpty (NativeAccepts c pub macros s m) :=
      ⟨fun z => ht ((chk.execute_iff ha).mp ⟨z.val.1,z.val.2,z.property⟩)⟩
    simp

/-- The returning unit trace carries no private choices and every event has positive sign. -/
theorem unit_trace {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros unit s m es t mt) :
    es.flatMap TeamRAM.Event.choices = [] ∧ ∀ e ∈ es, e.sign = .plus :=
  ⟨Pins.noChoices r (by decide),r.positive (by decide)⟩

/-- The native selector on a saved zero tag has exactly the returns of the unit branch.
The selected evaluation code is arbitrary. -/
theorem select_zero_check (f : BroadcastFrame) (eval : Code) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (stable : f.Stable (readings s))
    (zero : (m f.dst).val = 0) {b : ℕ} {ok : Prop}
    (h : NativeLinkCheck pub macros unit (Function.update s 10 (m f.dst)) m b ok) :
    NativeLinkCheck pub macros (select eval) s m (2+b) ok := by
  constructor
  · intro yes
    obtain ⟨es,t,r,ct⟩ := h.complete yes
    refine ⟨_,t,(select_iff f eval s m stable).mpr ⟨es,rfl, by simpa [zero] using r⟩,?_⟩
    change 1+(1+traceCost es) ≤ 2+b
    omega
  · intro es t mt r
    obtain ⟨fs,_,rr⟩ := (select_iff f eval s m stable).mp r
    simp only [zero, ite_true] at rr
    exact h.sound rr

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSelection.lean
section

/-! # The signed path value of the native evaluator selector

The saved broadcast bit determines one branch. The selector preserves every accepted
choice tape, final outcome and path sign, charging only its load and conditional jump.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM TeamContraction
open scoped BigOperators Classical

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem tape_eq {c : Code} {s : Bank w} {m : Memory w} (z : NativeAccepts c pub macros s m) :
    z.val.2.map TeamRAM.Event.choices = z.val.1 := (TeamRAM.execute_spec z.property).2.2

private theorem eq_of_events {c : Code} {s : Bank w} {m : Memory w}
    {a b : NativeAccepts c pub macros s m} (h : a.val.2 = b.val.2) : a = b :=
  Subtype.ext (Prod.ext ((tape_eq a).symm.trans (by rw [h, tape_eq b])) h)

/-- The body selected by the word actually read at the first position of the saved prefix. -/
def selected (f : BroadcastFrame) (eval : Code) (m : Memory w) : Code :=
  if (m f.dst).val = 0 then unit else eval

private theorem selected_fallsThrough (f : BroadcastFrame) {eval : Code} (m : Memory w)
    (he : eval.withoutAccept = true) : (selected f eval m).withoutAccept = true := by
  unfold selected
  split <;> first | decide | exact he

private theorem select_fallsThrough {eval : Code} (he : eval.withoutAccept = true) :
    (select eval).withoutAccept = true := by
  simp only [select,Code.withoutAccept,show unit.withoutAccept = true by decide,he,Bool.and_self]

/-- The actual two unsigned dispatch events followed by the original branch history. -/
def dispatchEvents (f : BroadcastFrame) (m : Memory w) (es : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) := branchRead f.dst m :: tick w :: es

private def enterSelector (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    (z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m) :
    NativeAccepts (select eval) pub macros s m := by
  let es := dispatchEvents f m z.val.2
  refine ⟨⟨es.map TeamRAM.Event.choices,es⟩,?_⟩
  obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (selected_fallsThrough f m he)).mp z.property
  exact ((select_iff f eval s m h).mpr ⟨_,rfl,r⟩).execute

/-- The complete selector and its genuinely chosen branch have the same accepting paths
including all private choice blocks. Only two initial deterministic events are added. -/
noncomputable def selectorEquiv (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true) :
    NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m ≃
      NativeAccepts (select eval) pub macros s m := by
  refine Equiv.ofBijective (enterSelector f h he) ⟨?_,?_⟩
  · intro a b eq
    apply eq_of_events
    have same : dispatchEvents f m a.val.2 = dispatchEvents f m b.val.2 :=
      congrArg (fun z => z.val.2) eq
    simpa only [dispatchEvents,List.cons.injEq,true_and] using same
  · intro z
    obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (select_fallsThrough he)).mp z.property
    obtain ⟨fs,eq,next⟩ := (select_iff f eval s m h).mp r
    exact ⟨⟨⟨_,fs⟩,next.execute⟩,eq_of_events eq.symm⟩

/-- The event-list projection of the dispatch bijection. -/
theorem selectorEquiv_events (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    (z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m) :
    ((selectorEquiv f h he) z).val.2 = dispatchEvents f m z.val.2 := rfl

/-- Dispatch preserves all per-path signs even if the selected branch contains private calls. -/
theorem selector_signed (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    [Fintype (NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m)]
    [Fintype (NativeAccepts (select eval) pub macros s m)] :
    (∑ z : NativeAccepts (select eval) pub macros s m, pathWeight z.val.2) =
      ∑ z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m, pathWeight z.val.2 := by
  rw [← (selectorEquiv f h he).sum_comp (fun z => pathWeight z.val.2)]
  apply Finset.sum_congr rfl
  intro z _
  rw [selectorEquiv_events]
  simp [dispatchEvents,pathWeight,branchRead,tick,TeamRAM.Sign.value]

/-- Every actually accepted unit history has path weight one. -/
theorem unit_weight {s : Bank w} {m : Memory w} (z : NativeAccepts unit pub macros s m) :
    pathWeight z.val.2 = 1 := by
  obtain ⟨⟨_,_,r⟩,_⟩ := (Code.execute_iff_runs (c := unit) (by decide)).mp z.property
  have plus := (unit_trace r).2
  generalize he : z.val.2 = es at plus ⊢
  clear he
  induction es with
  | nil => rfl
  | cons a es ih =>
    change (a.sign.value * pathWeight es) = 1
    rw [plus a (by simp)]
    exact (one_mul _).trans (ih (fun e h => plus e (by simp [h])))

/-- The total signed unit contribution is the Boolean indicator of the physical test. -/
theorem unit_signed {s : Bank w} {m : Memory w} {bound : ℕ} {test : Prop} [Decidable test]
    (h : NativeLinkCheck pub macros unit s m bound test) [Fintype (NativeAccepts unit pub macros s m)] :
    (∑ z : NativeAccepts unit pub macros s m, pathWeight z.val.2) = if test then 1 else 0 := by
  simp only [unit_weight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [← Nat.card_eq_fintype_card,native_check_card h (by decide) (by decide)]
  split <;> rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeBroadcastUnit.lean
section

/-! # Actual broadcast dispatch on the unit branch

The branch bit is read from the reference incident block and copied into scratch.
Both the exterior zero test and the live-column comparison refer to the original
physical input. The only array which may be after the copy is the advised column.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Pins
variable {w : ℕ}

private theorem copied_pinFrame (f : BroadcastFrame) (L : Layout) {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (p : Frame L pub m) : Frame L pub (f.copied m f.header) := by
  have before (j : ℕ) (hj : j ≤ 24) : frameField pub (f.copied m f.header) j = frameField pub m j :=
    f.copied_before m _ _ (by have := fit.frame; omega)
  exact ⟨(before _ (by decide)).trans p.team,(before _ (by decide)).trans p.teams,
    (before _ (by decide)).trans p.processors,(before _ (by decide)).trans p.literal,
    (before _ (by decide)).trans p.link,(before _ (by decide)).trans p.ibase,
    (before _ (by decide)).trans p.hbase,(before _ (by decide)).trans p.width,
    (before _ (by decide)).trans p.starbase⟩

private theorem copied_unit_iff (f : BroadcastFrame) (L : Layout) {base : ℕ} (fit : f.Fits w base)
    (m mu : Memory w) (copied : readings mu = f.copied (readings m) f.header)
    (live : L.processors*L.stride ≤ f.dst) (room : L.width ≤ L.count)
    (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) :
    UnitTest f L mu ↔ UnitTest f L m := by
  have atAddr (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.capacity) :
      readings mu (f.addr v j) = readings m (f.addr v j) := by
    rw [copied]
    exact f.copied_before _ _ _ ((f.addr_lt_input fit hv hd hj).trans_le (fit.input.trans
      (by have := fit.frame; omega)))
  have match_iff (i : ℕ) (hi : i < L.width) : pinMatch L mu i ↔ pinMatch L m i := by
    unfold pinMatch
    rw [←Fin.val_inj,←Fin.val_inj]
    change (readings mu _ = readings mu _) ↔ (readings m _ = readings m _)
    rw [copied, f.copied_before _ _ _ ((livePinAddress_lt L (hi.trans_le room)).trans_le live)]
    have preserved : f.copied (readings m) f.header (L.starbase+i) = readings m (L.starbase+i) := by
      unfold BroadcastFrame.copied
      split_ifs with h <;> first | rfl | omega
    rw [preserved]
  exact and_congr (forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hd =>
    forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => by rw [atAddr v hv hd j hj])
    (forall_congr' fun _ => forall_congr' fun i => forall_congr' fun hi => match_iff i hi)

private theorem agrees_of_unit (f : BroadcastFrame) {w base} (fit : f.Fits w base) {L : Layout} {m : Memory w}
    (yes : UnitTest f L m) : f.Agrees (readings m) := by
  intro v hv hd j hj
  have partner := f.partner_spec fit.three
  rw [yes.1 _ hv hd j (Nat.zero_le _) (hj.trans_le fit.cap),
    yes.1 _ partner.2 partner.1 j (Nat.zero_le _) (hj.trans_le fit.cap)]

/-- On the physical reference tag zero, the broadcast and full selector accept precisely
the original all-zero incident blocks and the original distinguished column. Both
tests use the actual input bank, and the only memory effect is the public header copy. -/
theorem broadcast_unit (f : BroadcastFrame) (L : Layout) (eval : Code)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (zero : readings m (f.addr f.partner 0) = 0)
    (frame : Frame L (readings pub) (readings m)) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (room : L.width ≤ L.count) (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase)
    (pins : L.team = 0 → IdentityFits L w) :
    TestRun pub macros (.seq readBroadcast (select eval)) s m (f.readTicks+(2+unitBudget f L))
      (UnitTest f L m) (fun z => z.mem = f.copied (readings m) f.header) := by
  have ht : 0 < L.teams := by
    have e := frame.teams.symm.trans image.2.1
    rw [e]; exact (by have := fit.three; omega)
  have live : L.processors*L.stride ≤ f.dst := by
    have np := frame.processors.symm.trans image.2.2.1
    have nl := frame.literal.symm.trans image.2.2.2.1
    have nt := frame.teams.symm.trans image.2.1
    have nk := frame.link.symm.trans image.2.2.2.2.1
    have stride : L.stride = f.stride := by simp [Layout.stride,Layout.offset,BroadcastFrame.stride,nl,nt,nk]; omega
    rw [np,stride]
    exact fit.input.trans (by have := fit.frame; omega)
  have hf : readings pub 0 + 24 < 2^w := by have h := fit.frame; have ho := fit.out; change (pub 0).val + 24 < _; omega
  have bcast := readBroadcast_test f pub macros s m image fit bits
  have stage (t : Bank w) (mu : Memory w)
      (post : f.Stable (readings t) ∧ readings mu = f.copied (readings m) f.header) :
      TestRun pub macros (select eval) t mu (2+unitBudget f L) (UnitTest f L m)
        (fun z => z.mem = f.copied (readings m) f.header) := by
    have at0 : (mu f.dst).val = 0 := by
      change readings mu f.dst = _
      rw [post.2,←Nat.add_zero f.dst,f.copied_at _ fit.branch,zero]
    have check := unit_check f L pub macros (Function.update t 10 (mu f.dst)) mu
      (post.2 ▸ f.copied_image fit image _) fit (post.2 ▸ copied_pinFrame f L fit frame) hf ht hs hc pins
    have selected := select_zero_check f eval pub macros t mu post.1 at0 check
    have same := copied_unit_iff f L fit m mu post.2 live room apart
    constructor
    · intro yes
      obtain ⟨fs,z,r,cap⟩ := selected.complete (same.mpr yes)
      exact ⟨fs,z,mu,r,cap,post.2⟩
    · intro fs z mz r
      obtain ⟨rfl,test⟩ := selected.sound r
      exact ⟨same.mp test,post.2⟩
  have full := bcast.seq stage
  exact ⟨fun yes => full.complete ⟨agrees_of_unit f fit yes,yes⟩,
    fun r => ⟨(full.sound r).1.2,(full.sound r).2⟩⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

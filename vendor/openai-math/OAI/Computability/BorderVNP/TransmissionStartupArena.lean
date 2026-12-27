-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.RoutingISATransmissionTicks
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.TeamSiteSupplyGuard
import OAI.Computability.BorderVNP.BranchIncidenceCount
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.TransmissionPinsIdentity

-- OAI/Computability/BorderVNP/DiagonalNativeUnitStartup.lean
section

/-! # Joining the actual startup, broadcast and unit selector

The finite table boots its public frame, gathers the processor advice, installs the
extended frame and checks the common header. On a zero tag every returning path
then runs the unit check. Even when the other branch calls private machines, each
return here has empty choice tapes, zero burst charges and positive sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The three fixed startup fragments preceding the first exterior broadcast. -/
def unitStartup : Code := .block [bootFrame,readLiteralAdvice,ExtendedFrame.install]

/-- The true startup and broadcast followed by the selected body. Instantiating
the evaluation body with the static evaluator gives its assembled program. -/
def withStartup (eval : Code) : Code :=
  .block [bootFrame,readLiteralAdvice,ExtendedFrame.install,readBroadcast,select eval]

/-- The generic evaluation body uses the exact assembler order. -/
theorem withStartup_evaluate (epochs groups arguments occurrences : Code) :
    withStartup (evaluate epochs groups arguments occurrences) =
      assemble ExtendedFrame.install epochs groups arguments occurrences := rfl

private theorem linked_iff {eval : Code} {s m es t mt} :
    Runs pub mac (withStartup eval) s m es t mt ↔
      Runs pub mac (.seq unitStartup (.seq readBroadcast (select eval))) s m es t mt :=
  Runs.block_append_iff (a := [bootFrame,readLiteralAdvice,ExtendedFrame.install])
    (b := [readBroadcast,select eval]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private theorem withoutAccept {eval : Code} (he : eval.withoutAccept = true) :
    (withStartup eval).withoutAccept = true := by
  have h : (withStartup unit).withoutAccept = true := by decide
  simpa only [withStartup,select,Code.block,Code.withoutAccept,he,
    show unit.withoutAccept = true by decide] using h

/-- An actual completed startup followed by the physical broadcast and unit test has
the indicated bounded successful run exactly on that test. -/
theorem startup_unit_test (f : BroadcastFrame) (L : Layout) (eval : Code)
    {s m fs a ma} (startRun : Runs pub mac unitStartup s m fs a ma) {ct : ℕ} (cost : traceCost fs ≤ ct)
    (image : f.At (readings pub) (readings ma)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings ma)) (zero : readings ma (f.addr f.partner 0) = 0)
    (frame : Frame L (readings pub) (readings ma)) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (room : L.width ≤ L.count) (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase)
    (pins : L.team = 0 → IdentityFits L w) :
    TestRun pub mac (withStartup eval) s m (ct+(f.readTicks+(2+unitBudget f L)))
      (UnitTest f L ma) (fun z => z.mem = f.copied (readings ma) f.header) := by
  have tail := broadcast_unit f L eval pub mac a ma image fit bits zero frame hs hc room apart pins
  constructor
  · intro ok
    obtain ⟨gs,z,mz,body,bc,image'⟩ := tail.complete ok
    exact ⟨fs++gs,z,mz,linked_iff.mpr (startRun.seq body),
      (Transmission.cost_append fs gs).trans_le (Nat.add_le_add cost bc),image'⟩
  · intro es z mz r
    obtain ⟨t,mt,_,_,_,start,body⟩ := Runs.seq_iff.mp (linked_iff.mp r)
    obtain ⟨_,rfl,rfl⟩ := start.unique_of_deterministic (by decide) startRun
    exact tail.sound body

/-- For the zero reference tag the complete assembled table has exactly the same
returns as replacing its unused evaluation branch by the unit check. -/
theorem startup_zero_runs_iff (f : BroadcastFrame) (eval : Code)
    {s m fs a ma} (startRun : Runs pub mac unitStartup s m fs a ma)
    (image : f.At (readings pub) (readings ma)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings ma)) (zero : readings ma (f.addr f.partner 0) = 0)
    {es z mz} :
    Runs pub mac (withStartup eval) s m es z mz ↔ Runs pub mac (withStartup unit) s m es z mz := by
  have pass (e e' : Code) (run : Runs pub mac (withStartup e) s m es z mz) :
      Runs pub mac (withStartup e') s m es z mz := by
    obtain ⟨t,mt,xs,ys,joined,first,tail⟩ := Runs.seq_iff.mp (linked_iff.mp run)
    obtain ⟨_,ht,hm⟩ := first.unique_of_deterministic (by decide) startRun
    subst t
    subst mt
    obtain ⟨u,mu,bs,qs,tails,bc,branch⟩ := Runs.seq_iff.mp tail
    obtain ⟨_,stable,copy⟩ := (readBroadcast_test f pub mac a ma image fit bits).sound bc
    have at0 : (mu f.dst).val = 0 := by
      change readings mu f.dst = _
      change readings mu = f.copied (readings ma) f.header at copy
      rw [copy,←Nat.add_zero f.dst,f.copied_at _ fit.branch,zero]
    obtain ⟨gs,eq,inside⟩ := (select_iff f e u mu stable).mp branch
    have same : Runs pub mac (select e') u mu qs z mz :=
      (select_iff f e' u mu stable).mpr ⟨gs,eq,by simpa only [at0,ite_true] using inside⟩
    exact linked_iff.mpr (Runs.seq_iff.mpr ⟨_,_,xs,ys,joined,first,
      Runs.seq_iff.mpr ⟨_,_,bs,qs,tails,bc,same⟩⟩)
  exact ⟨pass eval unit,pass unit eval⟩

private theorem noBurst {es : List (TeamRAM.Event w)} (h : traceCost es = es.length) :
    ∀ e ∈ es, e.action.extra = 0 := by
  change RAMBuckets.cost _ es = es.length at h
  rw [RAMBuckets.cost_eq_length_add_probes] at h
  have zero : RAMBuckets.probeCount (fun e : TeamRAM.Event w => e.action.extra) es = 0 := by omega
  clear h
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [RAMBuckets.probeCount,Nat.add_eq_zero_iff] at zero
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact zero.1
    · exact ih zero.2 f hf

private theorem positiveWeight {es : List (TeamRAM.Event w)} (h : ∀ e ∈ es, e.sign = .plus) :
    pathWeight es = 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e.sign.value * pathWeight es = 1
    rw [h e (by simp),ih (fun e he => h e (by simp [he]))]
    rfl

/-- Every accepting trace of the zero-tag unit path obeys the genuine native cutoffs:
the proved tick bound, no external bursts, and zero private choice bits. Its integer
weight is one. -/
theorem startup_unit_effects (eval : Code) {s m ct} {ok : Prop} {P : NatState → Prop}
    (test : TestRun pub mac (withStartup eval) s m ct ok P)
    (zero : ∀ {es z mz}, Runs pub mac (withStartup eval) s m es z mz →
      Runs pub mac (withStartup unit) s m es z mz)
    (x : Returns (withStartup eval) pub mac s m) : Within ct 0 0 x.val.1 ∧ pathWeight x.val.1 = 1 := by
  have r := zero x.property
  obtain ⟨ys,t,mt,run,cap,_⟩ := test.complete (test.sound x.property).1
  have same := (r.unique_of_deterministic (by decide) (zero run)).1
  have unsigned := r.unsigned_events (by decide)
  refine ⟨⟨same ▸ cap,fun e he => ?_,fun e he => ?_⟩,positiveWeight (fun e he => (unsigned e he).2)⟩
  · exact (noBurst (r.deterministic_cost (by decide)) e he).le
  · rw [(unsigned e he).1]; rfl

/-- With a genuine zero-tag dispatch, the signed charged machine value on its actual
processor-header initialization is the zero-one indicator of its complete test. -/
theorem startup_unit_nativeValue {L : Layout} (fields : ProcessorFields L) (eval : Code)
    (hc : eval.withoutAccept = true) (s : Bank w) {ct ticks burst clock : ℕ} (tickFit : ct ≤ ticks) {ok : Prop} [Decidable ok]
    {P : NatState → Prop}
    (test : TestRun pub mac (withStartup eval) s (processorMemory fields w) ct ok P)
    (zero : ∀ {es z mz}, Runs pub mac (withStartup eval) s (processorMemory fields w) es z mz →
      Runs pub mac (withStartup unit) s (processorMemory fields w) es z mz) :
    nativeValue (processorMachine (withStartup eval) pub mac s fields) ticks burst clock =
      if ok then 1 else 0 := by
  let T := Returns (withStartup eval) pub mac s (processorMemory fields w)
  have lim (x : T) : Within ticks burst clock x.val.1 := by
    have h := (startup_unit_effects eval test zero x).1
    exact ⟨h.cost.trans tickFit,fun e he => (h.length e he).trans (Nat.zero_le _),
      fun e he => (h.choices e he).trans (Nat.zero_le _)⟩
  have sub : Subsingleton T := by
    constructor
    intro x y
    obtain ⟨he,ht,hm⟩ := (zero x.property).unique_of_deterministic (by decide) (zero y.property)
    exact Subtype.ext (Prod.ext he (Prod.ext ht hm))
  let := Fintype.ofFinite T
  rw [nativeValue_eq_return_sum (withStartup eval) pub mac s fields ticks burst clock (withoutAccept hc) lim]
  change (∑ x : T, pathWeight x.val.1) = _
  simp only [(fun x : T => (startup_unit_effects eval test zero x).2),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  by_cases yes : ok
  · obtain ⟨es,t,mt,r,_,_⟩ := test.complete yes
    let : Unique T := ⟨⟨⟨(es,t,mt),r⟩⟩,fun _ => Subsingleton.elim _ _⟩
    simp [yes,Fintype.card_unique]
  · have : IsEmpty T := ⟨fun x => yes (test.sound x.property).1⟩
    simp [yes]

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w R r t d link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)

/-- On a genuine wired processor input whose reference branch tag is zero, a returning
concrete startup that installed H* and retained the input and frame suffices to compute
the charged value of the complete table. The surviving path tests every incident wire and
the true secondary pin. All counts are at the indicated physical word and clock widths. -/
theorem Wiring.startup_unit_value (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ct ticks burst clock : ℕ) :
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
      nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
        if LocalUnit u pin advised ext then 1 else 0 := by
  intro f L F initial es a ma startRun cost physical reference image frame fit initZero hs hc room apart pins tickFit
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
  exact startup_unit_nativeValue F eval fallsThrough s tickFit logical
    (fun run => (startup_zero_runs_iff f eval startRun image fit bits zero).mp run)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionJointPacket.lean
section

/-! # Boot, physical packet gather and extended-frame installation before the signed selector -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The actual signed-entry verifier, its query-address list, the 81 extended-frame
words, and its selected H* index in one canonical packet. -/
def ReferencePacket.ofCircuit {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) : ReferencePacket w d :=
  ⟨DiagonalResidueRAM.payload w base start c src, extension, star⟩

/-- The certificate charge counts six header words, three words per shared gate, one
word per public query address, 81 extension words, and one bit per reference position. -/
theorem ReferencePacket.certificate_charge {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    (ReferencePacket.ofCircuit base start c src extension star).bits.length =
      w*(6+3*gates+q+81)+d := by
  rw [ReferencePacket.bits_length, ReferencePacket.offset]
  change w*((DiagonalResidueRAM.payload w base start c src).length+81)+d = _
  rw [DiagonalResidueRAM.payload_length]

/-- A word-space budget for all three fixed startup fragments, in actual charged ticks. -/
def jointBudget (count w : ℕ) : ℕ :=
  126+(literalAdviceSetup.slots+count*(literalAdviceBit.slots+1)+1)+(ExtendedFrame.setup.slots+8*81*(w+1)+8)

/-- Both the literal bits and the real boot/gather/install ticks have one common
explicit charge, linear in gate count, query arity and pin width at a fixed RAM width. -/
theorem ReferencePacket.joint_charge_le {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    let bits := (ReferencePacket.ofCircuit base start c src extension star).bits.length
    jointBudget bits w + bits ≤ 4096*(w+1)*(gates+q+d+1) := by
  intro bits
  have count : bits = w*(6+3*gates+q+81)+d := ReferencePacket.certificate_charge ..
  have setup : literalAdviceSetup.slots ≤ 100 := by decide
  have copy : literalAdviceBit.slots+1 ≤ 16 := by decide
  have frame : ExtendedFrame.setup.slots ≤ 64 := by decide
  have ht := Nat.mul_le_mul_left bits copy
  unfold jointBudget
  rw [count] at ht ⊢
  nlinarith

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3500 in
/-- Starting in the actual RAM initialized by the contracted processor tapes, the three
native fragments install the public scalar frame, preserve the original processor inputs,
deliver the packed residue certificate, and keep the true reference H* available.
Only the specified scalar operands and numeric memory bounds are assumed at entry. -/
theorem jointPacket_run_coreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      (∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
      ∀ i : Fin 31, mt ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) := by
  intro G L F p initial scalar physicalRoom adviceRoom frameRoom offset count star
  let mb := bootMemory pub initial 31
  obtain ⟨bs,b,boot,bc⟩ := bootFrame_run pub mac s initial (by have := frameRoom.frameBound; omega)
  have bootFields : PacketFrame L f A p.entry.length w (readings pub) (readings mb) :=
    scalar.congr (boot_field pub initial)
  have inputRoom : F.header.length ≤ (pub 0).val := by
    rw [F.header_length, scalar.input_extent]
    exact physicalRoom.input
  have bootInput : F.ContainsInput mb := (F.containsInput_initial w).boot pub 31 inputRoom
  have gather := gather_adviceWith physical P (S.withPacket pack) d link n e fit u pin ext ibase hbase starbase pub mac b mb f A
    bootFields.broadcast bootFields.pins bootInput bootFields.advice physicalRoom adviceRoom offset
  obtain ⟨gs,z,mz,gatherRun,gc,image,readSite⟩ := gather.complete trivial
  change readings mz = A.copied f (readings mb) A.count at image
  have gatheredFields : PacketFrame L f A p.entry.length w (readings pub) (readings mz) := by
    apply bootFields.congr
    intro i hi
    exact (congrFun image _).trans (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i hi))
  have gatheredInput : F.ContainsInput mz := by
    intro j hj
    apply Fin.ext
    exact (congrFun image j).trans ((A.copied_outside f (readings mb)
      (adviceRoom.sourceDisjoint j (by rwa [← scalar.input_extent,←F.header_length]))).trans
        (congrArg Fin.val (bootInput j hj)))
  have procs : f.processors = r := bootFields.broadcast.2.2.1.symm.trans bootFields.pins.processors
  have all (i : ℕ) (hi : i < p.bits.length) : (mz (A.dst+i)).val = (p.bits[i]?.getD false).toNat := by
    have hi' := hi.trans_le count
    let j : Fin r := ⟨i,procs ▸ hi'.trans_le adviceRoom.count⟩
    have h := readSite j hi'
    change (mz (A.dst+i)).val = (TeamTapeInputEmit.word w (p.bits[i]?.getD false).toNat).val at h
    have small : (p.bits[i]?.getD false).toNat < 2^w :=
      (Bool.toNat_le _).trans_lt (by have := frameRoom.frameBound; omega)
    exact h.trans (Nat.mod_eq_of_lt small)
  obtain ⟨entryBits,extBits,refBits⟩ := p.word_banks mz A.dst all
  obtain ⟨is,y,install,ic,_⟩ := ExtendedFrame.install_run pub mac z mz A.dst p.entry.length p.extension
    gatheredFields.extension frameRoom extBits
  let mt := ExtendedFrame.installed mz (pub 0).val p.extension
  have outside (j : ℕ) (h : j < (pub 0).val+31 ∨ (pub 0).val+112 ≤ j) : mt j = mz j :=
    ExtendedFrame.installed_outside mz (pub 0).val p.extension j h
  have run : Runs pub mac Evaluator.unitStartup s initial (bs++(gs++is)) y mt := boot.seq (gatherRun.seq install)
  refine ⟨_,_,_,run,?_,run.unsigned_events (by decide),?_,?_,ExtendedFrame.installed_at mz (pub 0).val p.extension,?_,?_,?_⟩
  · rw [show traceCost (bs++(gs++is)) = traceCost bs + traceCost (gs++is) from RAMBuckets.cost_append ..,
      show traceCost (gs++is) = traceCost gs + traceCost is from RAMBuckets.cost_append ..]
    unfold jointBudget
    omega
  · intro j hj
    exact (outside j (.inl (by omega))).trans (gatheredInput j hj)
  · apply gatheredFields.congr
    intro i hi
    exact congrArg Fin.val (outside ((pub 0).val+i) (.inl (by omega)))
  · apply DiagonalTallyBits.words_congr mz mt A.dst w _ entryBits
    · intro bs h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact length_wordBits x
    · intro j hj _
      exact outside j (.inr (frameRoom.separate.trans hj))
  · intro i
    rw [star,outside _ (.inr (by have := frameRoom.separate; omega))]
    apply Fin.ext
    exact (refBits i).trans (Nat.mod_eq_of_lt ((Bool.toNat_le _).trans_lt
      (by have := frameRoom.frameBound; omega))).symm
  · intro i
    rw [outside _ (.inl (Nat.add_lt_add_left i.isLt _))]
    apply Fin.ext
    have gatherKept := (congrFun image ((pub 0).val+i.val)).trans
      (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i.val i.isLt))
    have orig := boot_field pub initial i.val i.isLt
    simpa only [frameField,zero_add,operand,readings] using gatherKept.trans orig

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_run_core (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      (∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
      ∀ i : Fin 31, mt ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) :=
  jointPacket_run_coreWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A

set_option maxRecDepth 3500 in
/-- The startup interface used by the unit and residue evaluators, with the pin,
certificate, extension and scalar fields needed by their native continuations. -/
theorem jointPacket_runWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      ∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat := by
  intro G L F p initial scalar room advice extended offset count star
  obtain ⟨es,t,mt,run,cost,events,input,fields,extension,entry,reference,_⟩ :=
    jointPacket_run_coreWith physical P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A
      scalar room advice extended offset count star
  exact ⟨es,t,mt,run,cost,events,input,fields,extension,entry,reference⟩

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_run (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      ∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat :=
  jointPacket_runWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAEvalCoreTicks.lean
section

/-! # Combined physical clock for startup, pins, and actual transmissions

These passes run on every signed evaluation path. Their sum includes the
original register-frame stores, all true advice and pin reads, the physical
branch, the native route tables, both validators and the per-team payload
scans. Only the group-local data and the public geometry remain to be charged
when applying equation (8.3).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Finset Filter
open TeamContraction.ProcessorSlots

/-- The concrete clock allowances of the linked startup, branch, pin and
transmission instructions on one evaluating team. -/
def coreTicks {w : ℕ} (count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    (actual : ℕ → Transmission.Range w) (self : Word w) : ℕ :=
  jointBudget count w + 2 + (pinSetup.slots+17*(f.processors*f.literal)+1) +
  routingCheckTicks f l row +
  (Transmission.setup.slots + (20+Transmission.decision.depth)*l.count +
    (∑ i ∈ range l.count, (actual i).teamCost self) + 1)

/-- At the paper's scales the physical instruction allowances use at most a
fixed multiple of the exterior budget, the public cubic table, the number of
records and processors. This includes every co-located copy or guess. -/
theorem eventually_coreTicks {α ξ : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in atTop, ∀ (w base count : ℕ) (f : BroadcastFrame) (l : TableLayout)
      (row : ℕ → TableRow) (actual : ℕ → Transmission.Range w) (self : Word w) (u : Fin l.teams)
      (src dst : Fin l.count → Fin l.teams) (data : Fin l.count → Bool),
      f.Fits w base → f.teams = l.teams → f.link = TeamScales.link ξ f.teams n →
      f.literal ≤ TeamScales.literal α n → w ≤ count → count ≤ f.processors →
      (∀ v, ∑ j, Routing.demand (l.widthMatrix row) v j ≤ TeamScales.exterior ξ f.processors n/64) →
      (∀ i : Fin l.count, (self = (actual i).teamA ↔ src i = u) ∧ (self = (actual i).teamB ↔ dst i = u)) →
      256*(Routing.teamBits src (fun i ↦ (actual i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (actual i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (actual i).width.val) data u) ≤ TeamScales.exterior ξ f.processors n →
      Routing.teamBits src (fun i ↦ (actual i).width.val) data u ≤ 3*f.processors*TeamScales.literal α n →
      coreTicks count f l row actual self ≤
        2048*(TeamScales.exterior ξ f.processors n+(l.teams+1)^3+l.count+f.processors+1) := by
  filter_upwards [TeamScales.eventually_literals_le gap 17] with n hl
  intro w base count f l row actual self u src dst data fit same link lit wc cr traffic ends assigned outgoing
  let X := TeamScales.exterior ξ f.processors n
  have router := routingCheckTicks_le f l row fit same ξ n link traffic
  have bits := Transmission.sum_teamCost_le actual self u src dst data ends
  have ho : 17*(f.processors*f.literal) ≤ X := by
    have hh := (Nat.mul_le_mul_left (17*f.processors) lit).trans (hl f.processors)
    rwa [Nat.mul_assoc] at hh
  have out := Nat.mul_le_mul_left 17 outgoing
  have litOut := hl f.processors
  have factor : 17*(3*f.processors*TeamScales.literal α n) =
      3*(17*f.processors*TeamScales.literal α n) := by ring
  rw [factor] at out
  unfold coreTicks jointBudget
  change 126+(41+count*10+1)+(19+8*81*(w+1)+8)+2+(44+17*(f.processors*f.literal)+1)+
    routingCheckTicks f l row+(19+24*l.count+(∑ i ∈ range l.count, (actual i).teamCost self)+1) ≤ _
  change 17*f.processors*TeamScales.literal α n ≤ X at litOut
  change routingCheckTicks f l row ≤ 768*(X+(l.teams+1)^3+l.count+1) at router
  change _ ≤ X at assigned
  change _ ≤ 2048*(X+(l.teams+1)^3+l.count+f.processors+1)
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAEvalClock.lean
section

/-! # Applying the team clock to the linked native passes

The core runs in the explicitly checked routing allowance. Public descriptors
are charged at the public-work scale plus the label/owner tables; local packet,
cell and entry work is charged at the exterior scale times a fixed polynomial
in the address length. The resulting cap has one threshold independent of
the batch size and of the contents of the directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Filter TeamScales

/-- Public descriptor/geometry work at the chosen alphabet size. -/
noncomputable def publicWork (a : ℕ) (α : ℝ) (r n R : ℕ) : ℝ :=
  r*(n:ℝ)^(19/20:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10

/-- Per-team individual bit work and the finite-dimensional tables, with
their polynomial word-length overhead as in (8.3). -/
noncomputable def localWork (a D : ℕ) (α ξ : ℝ) (r n R : ℕ) : ℝ :=
  ((exterior ξ r n:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10) * (logWidth r n:ℝ)^D

/-- Once the public record and local bit counts of an evaluator have been
bounded at their respective scales, its measured core and both kinds of work
fit the actual rounded tick limit, uniformly over the stretched-exponential
range of processors. -/
theorem eventually_eval_clock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*(a:ℝ)<1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ᶠ n : ℕ in atTop, ∀ r R N core publicSteps localSteps : ℕ, 1 ≤ r → 1 ≤ R →
        (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
        core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) →
        (N:ℝ) ≤ A*publicWork a α r n R →
        (publicSteps:ℝ) ≤ B*publicWork a α r n R →
        (localSteps:ℝ) ≤ B*localWork a D α ξ r n R →
        core+publicSteps+localSteps ≤ ticks ξ r n := by
  obtain ⟨ω,hω,rate⟩ := Routing.eventually_team_ticks a D ha hα small hξ hξ'
  refine ⟨ω,hω,?_⟩
  intro A B hA hB
  let C := 2048*(11+A)+2*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [rate C hC,eventually_ge_atTop 1] with n bound hn
  intro r R N core pubN locN hr hR batch teams hcore hrows hp hl
  let X : ℝ := exterior ξ r n
  let z : ℝ := Routing.labelCount a α n
  let g : ℝ := (z+R)^10
  let b : ℝ := r*(n:ℝ)^(19/20:ℝ)
  let p : ℝ := (logWidth r n:ℝ)^D
  let E : ℝ := b+(X+g)*p
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have zpos : 0 ≤ z := by dsimp [z]; positivity
  have Xpos : 0 ≤ X := by dsimp [X]; positivity
  have gpos : 0 ≤ g := by dsimp [g]; positivity
  have bR : (r:ℝ) ≤ b := by
    exact (mul_one (r:ℝ)) ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0 ≤ (19/20:ℝ))) (by positivity)
  have ppos : 1 ≤ p := by
    apply one_le_pow₀
    exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have gX : X+g ≤ (X+g)*p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ppos (show 0 ≤ X+g by positivity)
  have bpos := rpos.trans bR
  have rb : (r:ℝ) ≤ E := by dsimp [E]; linarith
  have one : 1 ≤ E := rpos.trans rb
  have xb : X ≤ E := by dsimp [E]; linarith
  have gb : g ≤ E := by dsimp [E]; linarith
  have cubes : ((R:ℝ)+1)^3 ≤ 8*g := by
    have c : (R:ℝ)+1 ≤ 2*(z+R) := by linarith
    have a := pow_le_pow_left₀ (by positivity) c 3
    have hi := pow_le_pow_right₀ (show 1 ≤ z+(R:ℝ) by linarith) (show 3 ≤ 10 by decide)
    dsimp [g]
    nlinarith only [a,hi]
  have publicLe : publicWork a α r n R ≤ E := by change b+g ≤ b+(X+g)*p; linarith
  have localLe : localWork a D α ξ r n R ≤ E := by change (X+g)*p ≤ b+(X+g)*p; linarith
  have nr := hrows.trans (mul_le_mul_of_nonneg_left publicLe hA)
  have pp := hp.trans (mul_le_mul_of_nonneg_left publicLe hB)
  have ll := hl.trans (mul_le_mul_of_nonneg_left localLe hB)
  have hc : (core:ℝ) ≤ 2048*(X+((R:ℝ)+1)^3+N+r+1) := by dsimp [X]; exact_mod_cast hcore
  have finish := bound r R hr batch teams
  change C*E < (r:ℝ)*(n:ℝ)^(1-ξ/2) at finish
  apply Nat.le_floor
  push_cast
  apply le_trans _ finish.le
  dsimp only [C]
  linarith only [hc,xb,cubes,gb,nr,rb,one,pp,ll]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPacketOperands.lean
section

/-! # Constructing the actual 32-operand boot bank for the signed site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- Ordinary boot operands reserved by the physical input, packet and broadcast routines.
The caller supplies the public words of every other evaluator stage independently. -/
structure PacketOperands where
  /-- Physical dimensions and pin-array bases. -/
  layout : Layout
  /-- Base of the common scalar frame. -/
  frameBase : ℕ
  /-- Common header width. -/
  header : ℕ
  /-- Address of the team's common-broadcast copy. -/
  broadcastBase : ℕ
  /-- Source offset, count, and destination of the one-bit-per-processor copy. -/
  advice : AdviceLayout
  /-- Number of residue-entry words preceding the 81 extended-frame words. -/
  entryWords : ℕ

/-- Shared physical geometry as used by the common-header reader. -/
def PacketOperands.broadcast (B : PacketOperands) : BroadcastFrame :=
  ⟨B.layout.team,B.layout.teams,B.layout.processors,B.layout.literal,B.layout.link,B.header,B.broadcastBase⟩

/-- Operand zero is the frame base. Operand `i+1` initializes frame word `i`.
Unclaimed operands preserve their supplied caller values. -/
def PacketOperands.value (B : PacketOperands) (w : ℕ) : ℕ → Option ℕ
  | 0 => some B.frameBase
  | 1 => some B.layout.team
  | 2 => some B.layout.teams
  | 3 => some B.layout.processors
  | 4 => some B.layout.literal
  | 5 => some B.layout.link
  | 6 => some B.header
  | 22 => some B.layout.ibase
  | 23 => some B.layout.hbase
  | 24 => some B.layout.width
  | 25 => some B.layout.starbase
  | 26 => some B.broadcastBase
  | 27 => some B.advice.offset
  | 28 => some B.advice.count
  | 29 => some B.advice.dst
  | 30 => some B.entryWords
  | 31 => some w
  | _ => none

/-- The finite list of scalars encoded by the packet allocator. -/
def PacketOperands.values (B : PacketOperands) (w : ℕ) : List ℕ :=
  [B.frameBase,B.layout.team,B.layout.teams,B.layout.processors,B.layout.literal,B.layout.link,B.header,
    B.layout.ibase,B.layout.hbase,B.layout.width,B.layout.starbase,B.broadcastBase,
    B.advice.offset,B.advice.count,B.advice.dst,B.entryWords,w]

/-- A single word-fit condition on the ordinary scalar values is sufficient for the encoder. -/
def PacketOperands.Fits (B : PacketOperands) (w : ℕ) : Prop := ∀ x ∈ B.values w, x < 2^w

/-- Actual finite bank read by the native processor's public operand decoder. -/
def PacketOperands.bank {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg) : Word w :=
  (B.value w i.val).elim (other i) (TeamTapeInputEmit.word w)

/-- Every unclaimed operand retains the exact original word, even if its contents happen
to equal one of the packet values. -/
theorem PacketOperands.bank_other {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg)
    (unclaimed : B.value w i.val = none) : B.bank other i = other i := by
  simp [PacketOperands.bank,unclaimed]

/-- Scalar operands 7 through 21 belong entirely to the independent routing stages. -/
theorem PacketOperands.bank_passthrough {w : ℕ} (B : PacketOperands) (other : Arg → Word w)
    (i : Arg) (lo : 7 ≤ i.val) (hi : i.val ≤ 21) : B.bank other i = other i := by
  apply B.bank_other
  generalize he : i.val = j at lo hi ⊢
  interval_cases j <;> rfl

private theorem read_claim {w x : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg)
    (claim : B.value w i.val = some x) (hx : x < 2^w) : readings (B.bank other) i = x := by
  simp [readings,PacketOperands.bank,claim,TeamTapeInputEmit.word, Nat.mod_eq_of_lt hx]

/-- The concrete bank supplies the true frame-base address. -/
theorem PacketOperands.frameBase_word {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    readings (B.bank other) 0 = B.frameBase :=
  read_claim B other 0 rfl (room _ (by simp [PacketOperands.values]))

/-- The concrete encoding of all required scalar values discharges the pure public-frame
premise of the boot/gather/install theorem. -/
theorem PacketOperands.packetFrame {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    PacketFrame B.layout B.broadcast B.advice B.entryWords w (fun _ => 0) (operand (B.bank other)) := by
  have h (i : Arg) (x : ℕ) (claim : B.value w i.val = some x) (mem : x ∈ B.values w) :
      readings (B.bank other) i = x := read_claim B other i claim (room _ mem)
  constructor
  · unfold BroadcastFrame.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values,PacketOperands.broadcast])
  · constructor
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold AdviceLayout.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold ExtendedFrame.Loaded
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])

variable {R r reg w a : ℕ}

/-- Install the allocator on the ordinary 32 public operands of each real team's
site literal. The logical caps, prescribed initial registers and advice stay available. -/
def SiteData.withOperands (S : SiteData R r reg 32 w a) (B : Fin (R+1) → PacketOperands) :
    SiteData R r reg 32 w a :=
  { S with publicWords := fun u => (B u).bank (S.publicWords u) }

/-- Choosing the public operands and the separate distributed literal bit commutes exactly. -/
theorem SiteData.withOperands_withPacket {d : ℕ} (S : SiteData R r reg 32 w a)
    (B : Fin (R+1) → PacketOperands) (pack : Fin (R+1) → ReferencePacket w d) :
    (S.withOperands B).withPacket pack = (S.withPacket pack).withOperands B := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeUnitPacket.lean
section

/-! # The charged unit contribution on the fully initialized, advised processor table

The literals determine the native advice packet and H*. The reference tag in the
original processor input determines the branch. All execution and memory facts needed
by the value theorem are supplied by the actual boot, literal gather and decoder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The total charged tick allowance of the real packet reader, broadcast, selector
and physical unit test. -/
def packetUnitBudget (count w : ℕ) (f : BroadcastFrame) (L : Layout) : ℕ :=
  jointBudget count w + (f.readTicks+(2+unitBudget f L))

/-- The native value of the complete assembled table, on the unit tag of the wired
processor input, is one precisely for a zero incident exterior assignment with the
correct live column on its owner. All other traces contribute zero. -/
theorem jointPacket_unit_valueWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings (processorMemory F w) (f.addr f.partner 0) = 0 →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
    packetUnitBudget A.count w f L ≤ ticks →
    nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
      if LocalUnit u pin p.reference ext then 1 else 0 := by
  intro G L F f p scalar physRoom advice extended off count star zero stride cap room apart pins allowance
  obtain ⟨es,b,mb,run,cost,_,input,frame,_,_,ref⟩ := jointPacket_runWith physical P S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar physRoom advice extended off count star
  exact G.startup_unit_value u pin p.reference ext header dst ibase hbase starbase pub mac s eval
    fallsThrough (jointBudget A.count w) ticks burst clock run cost input ref frame.broadcast frame.pins
    physRoom zero stride cap room apart (fun eq => pins (Fin.ext eq)) allowance

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_unit_value (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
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
    nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
      if LocalUnit u pin p.reference ext then 1 else 0 :=
  jointPacket_unit_valueWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval fallsThrough ticks burst clock

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeUnitRate.lean
section

/-! # Tick budget for the real unit branch of the signed diagonal evaluator

All 81 extended frame words and the live-column test fit inside the processor
advice-bit count. The two exterior scans visit at most the exterior bit budget,
up to a fixed cost for each team. The resulting bound fits the rounded team clock
at every sufficiently large processor length, uniformly in the batch size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter

/-- The physically placed reference packet includes every bit of every frame word,
and all the bits of the distinguished index. -/
theorem ReferencePacket.dimensions_le {w d count : ℕ} (p : ReferencePacket w d)
    (room : p.bits.length ≤ count) : w ≤ count ∧ d ≤ count := by
  rw [ReferencePacket.bits_length,ReferencePacket.offset,Nat.mul_add] at room
  omega

/-- Uniform numerical bound for the complete native unit path. The bit allowance of
the physical packet controls the word width and the entire pin comparison. -/
theorem packetUnitBudget_le {w d base : ℕ} (p : ReferencePacket w d) (A : AdviceLayout)
    (f : BroadcastFrame) (L : Layout) (ξ : ℝ) (n : ℕ)
    (fit : f.Fits w base) (hlink : f.link = link ξ f.teams n)
    (room : p.bits.length ≤ A.count) (count : A.count ≤ f.processors) (width : L.width = d) :
    packetUnitBudget A.count w f L ≤ 2048*(exterior ξ f.processors n + f.teams + f.processors + 1) := by
  obtain ⟨hw,hd⟩ := p.dimensions_le room
  have b := f.readTicks_le_exterior fit ξ n hlink
  have u := f.linkCheckTicks_le_exterior ξ n (headerSetup.slots+1) 1 hlink
  change f.linkCheckTicks (headerSetup.slots+1) 1 ≤ 97*(exterior ξ f.processors n + f.teams + 1) at u
  unfold packetUnitBudget jointBudget unitBudget
  rw [width]
  change 126+(41+A.count*10+1)+(19+8*81*(w+1)+8) +
    (f.readTicks+(2+(f.linkCheckTicks (headerSetup.slots+1) 1 + (44+2+d*13)))) ≤ _
  omega

/-- At the manuscript scales the measured unit path fits Lemma 7.1's tick cap.
The threshold is independent of the processor count, chosen packet, column, register
width, public scratch locations, and field characteristic. -/
theorem eventually_packetUnitBudget_le_ticks {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (w d base : ℕ) (p : ReferencePacket w d) (A : AdviceLayout)
      (f : BroadcastFrame) (L : Layout), f.Fits w base → f.link = link ξ f.teams n →
      (f.teams:ℝ) ≤ (n:ℝ)^η → p.bits.length ≤ A.count → A.count ≤ f.processors → L.width = d →
      packetUnitBudget A.count w f L ≤ ticks ξ f.processors n := by
  have gap := Packing.eventually_le_rounded_width (show 1-ξ < 1-ξ/2 by linarith)
    (show 0 < 1-ξ/2 by linarith) (by norm_num : (0:ℝ) < 1) 8192
  filter_upwards [gap,eventually_ge_atTop 1] with n gapN hn
  intro w d base p A f L fit hlink teams room count hd
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ f.processors := fit.procs
  have bits : 1 ≤ width n (1-ξ) := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hn' (sub_nonneg.mpr hξ'))
  have teams' : f.teams ≤ width n (1-ξ) :=
    Nat.le_floor (teams.trans (Real.rpow_le_rpow_of_exponent_le hn' hη))
  have hX : width n (1-ξ) ≤ exterior ξ f.processors n :=
    Nat.le_mul_of_pos_left _ rpos
  have hr : f.processors ≤ exterior ξ f.processors n := Nat.le_mul_of_pos_right _ bits
  have roomX := (packetUnitBudget_le p A f L ξ n fit hlink room count hd).trans
    (show 2048*(exterior ξ f.processors n+f.teams+f.processors+1) ≤ 8192*exterior ξ f.processors n by omega)
  have rounded : 8192 * width n (1-ξ) ≤ width n (1-ξ/2) := by
    have floor := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn') (1-ξ))
    change (width n (1-ξ):ℝ) ≤ _ at floor
    rw [one_mul] at gapN
    exact_mod_cast (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 8192)).trans gapN
  apply roomX.trans
  unfold exterior ticks
  rw [Nat.mul_left_comm]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  gcongr
  exact (Nat.cast_le.mpr rounded).trans (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn') _))

open VPVNP BurstRAM
open scoped Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- At the rounded team clock of Lemma 7.1, the actual unit-tagged computation on the
distributed packet gives the local unit column. The threshold comes before all physical
inputs, teams, layouts and packet choices. -/
theorem eventually_jointPacket_unit_value {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d e : ℕ) (S : SiteData R r reg k w a)
      (pack : Fin (R+1) → ReferencePacket w d) (fit : Fits P lib r w a R (link ξ (R+1) n) n e)
      (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r (link ξ (R+1) n) → Bool)
      (header dst ibase hbase starbase : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (s : Bank w) (A : AdviceLayout) (eval : Code), eval.withoutAccept = true →
      ∀ burst clock : ℕ, let G := wiring P lib (S.withPacket pack) d (link ξ (R+1) n) n e fit
        let L := G.pinLayout u ibase hbase starbase
        let F := G.processorFields u pin ext ibase hbase starbase
        let f := G.transferFrame u header dst
        let p := pack u
        (R+1:ℕ) ≤ width n η →
        PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
        f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
        ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
        A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
        readings (processorMemory F w) (f.addr f.partner 0) = 0 →
        L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
        (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
        nativeValue (processorMachine (withStartup eval) pub mac s F) (ticks ξ r n) burst clock =
          if LocalUnit u pin p.reference ext then 1 else 0 := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ hξ' hη] with n budget
  intro R r w a d e S pack fit u pin ext header dst ibase hbase starbase pub mac s A eval hc
    burst clock G L F f p teamBound scalar physical advice extended off packet star zero stride cap room apart pins
  have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
    (Nat.cast_le.mpr teamBound).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have time := budget w d (pub 0).val p A f L physical rfl team packet advice.count rfl
  exact jointPacket_unit_value P lib S pack _ n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval hc _ burst clock scalar physical advice extended off packet star zero stride cap
    room apart pins time

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativePacketColumn.lean
section

/-! # The assembled, clocked processor tables give the complete unit column

A local unit contribution is selected by the true bit at the reference address of
the original processor input. The complete machine in each term uses the very same
table, public parameters, register state and private routines as its physical literal.
The product and sum share a single exterior assignment for every pair of endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open TeamScales Filter Diagonal.Layout
open scoped BigOperators Classical

/-- Public scratch intervals and the number of saved broadcast bits. -/
structure UnitAddresses where
  /-- Common prefix length. -/
  header : ℕ
  /-- Destination of the common broadcast. -/
  dst : ℕ
  /-- Substituted-column base. -/
  ibase : ℕ
  /-- Live-column base. -/
  hbase : ℕ
  /-- Reference-column base in the gathered advice. -/
  starbase : ℕ
  /-- Processor-literal gather parameters. -/
  advice : AdviceLayout

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The advertised operands and disjoint, word-sized physical ranges at a single
team. These conditions do not depend on the exterior assignment or the chosen live pin. -/
structure UnitAddresses.Fitted (a : UnitAddresses) (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (p : ReferencePacket w d) (pub : Arg → Word w) (offset : ℕ) : Prop where
  /-- Broadcast, pin and packet fields in the pinned public arguments. -/
  operands : PacketFrame (G.pinLayout u a.ibase a.hbase a.starbase) (G.transferFrame u a.header a.dst)
    a.advice p.entry.length w (fun _ => 0) (operand pub)
  /-- Physical inputs precede the broadcast frame. -/
  physical : (G.transferFrame u a.header a.dst).Fits w (pub 0).val
  /-- The designated literal position and advice output fit the physical allocation. -/
  gather : a.advice.Fits (G.transferFrame u a.header a.dst) w (pub 0).val
  /-- The 81-word suffix can be decoded into the extended frame. -/
  extended : ExtendedFrame.Fits w (pub 0).val a.advice.dst p.entry.length
  /-- The gather reads the actual prescribed advice position in each literal. -/
  literalOffset : a.advice.offset = offset
  /-- The full encoded packet fits the literal advice-bit gather. -/
  packet : p.bits.length ≤ a.advice.count
  /-- H* begins immediately after the packed words. -/
  reference : a.starbase = a.advice.dst+p.offset
  /-- Broadcast scratch and the reference slice are disjoint. -/
  apart : a.starbase+d ≤ a.dst ∨ a.dst+a.header ≤ a.starbase

/-- The live secondary positions, literal divisions and reference reads all fit
at the real word width. The ordinary packet and gather allocation implies these bounds. -/
theorem UnitAddresses.Fitted.pinRoom {a : UnitAddresses} {G : Wiring R r t d link inner n Edge}
    {u : Fin (R+1)} {p : ReferencePacket w d} {pub : Arg → Word w} {off : ℕ}
    (h : a.Fitted G u p pub off) :
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    L.stride < 2^w ∧ L.count < 2^w ∧ L.width ≤ L.count ∧ IdentityFits L w := by
  intro L
  let f := G.transferFrame u a.header a.dst
  have physical : f.Fits w (pub 0).val := h.physical
  have stride : L.stride = f.stride := by
    simp [L,f,Wiring.pinLayout,Wiring.transferFrame,Layout.stride,Layout.offset,BroadcastFrame.stride]
    omega
  have procs : 0 < L.processors := physical.procs
  have total : L.processors*L.stride ≤ (pub 0).val := stride ▸ physical.input
  have hs := ((Nat.le_mul_of_pos_left L.stride procs).trans total).trans_lt (pub 0).isLt
  have lit : 0 < L.literal := (Nat.zero_le _).trans_lt h.gather.literal
  have hc : L.count ≤ L.processors*L.stride :=
    Nat.mul_le_mul_left _ (show L.literal ≤ L.stride by simp [Layout.stride])
  have hd : L.width ≤ L.count := (p.dimensions_le h.packet).2.trans
    (h.gather.count.trans (Nat.le_mul_of_pos_right _ lit))
  have hp := h.packet
  rw [ReferencePacket.bits_length] at hp
  have endStar : a.starbase+d ≤ 2^w := by
    have out := h.gather.dest
    rw [h.reference,Nat.add_assoc]
    exact (Nat.add_le_add_left hp a.advice.dst).trans out
  exact ⟨hs,(hc.trans total).trans_lt (pub 0).isLt,hd,lit,fun i hi =>
    ((livePinAddress_lt L (hi.trans_le hd)).trans_le total).trans (pub 0).isLt,
    fun i hi => (Nat.add_lt_add_left hi a.starbase).trans_le endStar⟩

/-- A successful logical unit assignment gives the zero tag at the reference address
in the original, unbooted physical processor memory. -/
theorem UnitAddresses.tag_zero_of_local {a : UnitAddresses} (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    {base : ℕ} (fit : (G.transferFrame u a.header a.dst).Fits w base) (ok : LocalUnit u pin advised ext) :
    let f := G.transferFrame u a.header a.dst
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    readings (processorMemory F w) (f.addr f.partner 0) = 0 := by
  intro f F
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun he => partner.1 (congrArg Fin.val he.symm)
  let pos : Fin (r*link) := ⟨0,Nat.mul_pos fit.procs fit.width⟩
  have read := G.read_exterior_val hw u v ne pin ext a.ibase a.hbase a.starbase
    (processorMemory F w) (F.containsInput_initial w) pos
  exact read.trans (by rw [ok.1 v ne _ _]; rfl)

variable {m g a : ℕ} {Q Γ : Type} [Fintype Q]

/-- The unit-tag part of one local native value. The tag is read from the genuine
exterior input of the machine before startup. -/
noncomputable def wiredUnitValueWith (physical : UniversalMachine.Program) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : fitsWith physical 64 32 r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (args : UnitAddresses) : ℤ :=
  let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d link n e fit
  let f := G.transferFrame u args.header args.dst
  let F := G.processorFields u pin ext args.ibase args.hbase args.starbase
  if readings (processorMemory F w) (f.addr f.partner 0) = 0 then
    nativeValue (processorMachine (withStartup eval) (S.publicWords u) mac
      (S.registers u) F) S.limit.val S.burst.val (n^25)
  else 0

/-- Unit-tag value specialized to the ordinary signed processor. -/
noncomputable def wiredUnitValue (eval : Code) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : Fits (withStartup eval).program lib r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (args : UnitAddresses) (fuel : ℕ) : ℤ :=
  wiredUnitValueWith (TeamSite.Processor.machine (withStartup eval).program lib) eval (TeamSiteEvents.macros lib fuel)
    S pack link n e fit pin ext u args

/-- For every sufficiently large processor length, summing the full initialized native
tables on the unit branch over the one shared exterior assignment gives the basis column
at the advised H* of team zero. Both program and macro library are the ones encoded in
the processor literals; the clock and burst parameters are read from those same literals. -/
theorem eventually_wired_unit_columnWith {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code) (mac : TeamOpcode.Macros w 8)
      (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      (let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
       ∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool, ∏ u : Fin (R+1),
        wiredUnitValueWith physical eval mac S pack _ n e fit pin ext u (args u)) =
        if pin = (pack 0).reference then 1 else 0 := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ hξ' hη] with n budget
  intro physical R r w a d e eval mac S pack fit args pin hc hteams hlimit ready
  let P := (withStartup eval).program
  let l := TeamScales.link ξ (R+1) n
  let G := wiringWith physical P (S.withPacket pack) d l n e fit
  have localValue (ext : Exterior R r l → Bool) (u : Fin (R+1)) :
      wiredUnitValueWith physical eval mac S pack l n e fit pin ext u (args u) =
        if LocalUnit u pin (pack 0).reference ext then 1 else 0 := by
    let a := args u
    let p := pack u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    have h : a.Fitted G u p (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) := ready u
    have same : LocalUnit u pin p.reference ext ↔ LocalUnit u pin (pack 0).reference ext := by
      by_cases hu : u = 0
      · subst u; rfl
      · simp [LocalUnit,hu]
    by_cases zero : readings (processorMemory F w) (f.addr f.partner 0) = 0
    · unfold wiredUnitValueWith
      rw [ite_eq_left zero,←propext same]
      have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
        (Nat.cast_le.mpr hteams).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have time := budget w d ((S.publicWords u) 0).val p a.advice f L h.physical rfl team h.packet h.gather.count rfl
      obtain ⟨hs,hn,hd,ids⟩ := h.pinRoom
      exact jointPacket_unit_valueWith physical P S pack l n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
        (S.publicWords u) mac (S.registers u) a.advice eval hc
        S.limit.val S.burst.val (n^25) h.operands h.physical h.gather h.extended h.literalOffset
        h.packet h.reference zero hs hn hd h.apart (fun _ => ids) (time.trans hlimit)
    · have fail : ¬ LocalUnit u pin (pack 0).reference ext := fun ok =>
        zero (UnitAddresses.tag_zero_of_local G u pin _ ext h.physical (same.mpr ok))
      unfold wiredUnitValueWith
      rw [ite_eq_right zero,ite_eq_right fail]
  refine Eq.trans ?_ (unit_column (R := R) (r := r) (link := l) pin (pack 0).reference)
  apply Finset.sum_congr rfl
  intro ext _
  exact Finset.prod_congr rfl (fun u _ => localValue ext u)

/-- Complete unit column for the ordinary signed processor literal. -/
theorem eventually_wired_unit_column {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d e : ℕ) (eval : Code) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
      (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : Fits (withStartup eval).program lib r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (fuel : ℕ), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      (let G := wiring (withStartup eval).program lib (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
       ∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffset (withStartup eval).program lib r w n)) →
      (∑ ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool, ∏ u : Fin (R+1),
        wiredUnitValue eval lib S pack _ n e fit pin ext u (args u) fuel) =
        if pin = (pack 0).reference then 1 else 0 := by
  filter_upwards [eventually_wired_unit_columnWith hξ hξ' hη] with n uniform
  intro R r w a d e eval lib S pack fit args pin fuel
  exact uniform (TeamSite.Processor.machine (withStartup eval).program lib) R r w a d e eval
    (TeamSiteEvents.macros lib fuel) S pack fit args pin

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSiteOperands.lean
section

/-! # The assembled signed site decodes its actual packet operand bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Processor RoutingISA RoutingISA.Pins

/-- Construct the ordinary scalar tuple from the *same* physical geometry as the
signed wiring and the separate allocations for frame, broadcast, packet and pin arrays. -/
def operandsAtSite {R r t d link inner n w : ℕ} {E : Type}
    (G : Wiring R r t d link inner n E) (u : Fin (R+1)) (ibase hbase starbase : ℕ)
    (frame header copy : ℕ) (A : AdviceLayout) (packet : ReferencePacket w d) : PacketOperands :=
  ⟨G.pinLayout u ibase hbase starbase,frame,header,copy,A,packet.entry.length⟩

private theorem startup_public {reg k w : ℕ} (pub : Fin k → Word w) (H limit burst : Word w)
    (ing : List Bool) (i : Fin k) :
    (TeamLocalClock.Startup.input (r := reg) pub H limit burst ing) (.clock (.isa (.pub i))) =
      wordBits (pub i) := by
  have view := Bank.startup_view (r := reg) (d := 0) (fun _ => []) pub H limit burst [] [] [] ing []
  exact (congrFun view (.clock (.isa (.pub i)))).symm

variable {pc reg routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg 32 w a)

/-- After actual raw-tape startup, each of the 32 architectural public register stacks
contains exactly the encoded scalar from the allocator. Every independent stage operand
travels through the same real public word decoder. The same bank supplies the ordinary
frame hypothesis used by `jointPacket_run`. -/
theorem site_operands_loaded (B : Fin (R+1) → PacketOperands) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : Fits P lib r w a R link n e) (hw : 0 < w) (hH : 2^e ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (ibase hbase starbase : ℕ) :
    let T := (S.withOperands B).withPacket pack
    let G := wiring P lib T d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r 32 reg w n+1+a) R link
    let base := j.val*stride
    (B u).Fits w → 2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks bank, ticks ≤ preludeTime (entryBudget w n e data.length) reg 32 w (last j) ∧
      StackRuns (Processor.code P lib) ticks Processor.start
        (StackCompiler.labeledInput TeamSite.Layout.input (List.ofFn (G.word pin ext int u j)))
        (beginBlock (last j)) bank ∧
      (∀ i : Arg, bank (TeamSite.Layout.site (.clock (.isa (.pub i)))) =
        wordBits ((B u).bank (S.publicWords u) i)) ∧
      PacketFrame (B u).layout (B u).broadcast (B u).advice (B u).entryWords w
        (fun _ => 0) (operand (T.publicWords u)) := by
  intro T G F data stride base scalar room cap
  obtain ⟨ticks,bank,hcost,run,hstartup,_⟩ :=
    sitePrelude P lib T d link n e fit hw hH u j pin ext int ibase hbase starbase room cap
  refine ⟨ticks,bank,hcost,run,?_,(B u).packetFrame (S.publicWords u) scalar⟩
  intro i
  exact (congrFun hstartup (.clock (.isa (.pub i)))).trans (startup_public ..)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionStartupArena.lean
section

/-! # A contiguous physical allocation for the signed processor startup

The native input is followed by the 112 scalar frame cells, the gathered advice
(including the reference index), the copied common header, the guessed substitution
array, and the saved live pin array. Subsequent directory and geometry allocations
start at the first word beyond these regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- Sizes of actual physical input rows and the two variable-size startup copies. -/
structure StartupArena where
  /-- Number of teams, including the distinguished team. -/
  teams : ℕ
  /-- Physical processors per team. -/
  processors : ℕ
  /-- Width of both the literal and the extra pin field. -/
  literal : ℕ
  /-- Bits per direct peer field per processor. -/
  link : ℕ
  /-- Complete broadcast width (including mode and all proposed counts). -/
  header : ℕ
  /-- Number of distributed literal bits copied to the dense advice region. -/
  copied : ℕ

namespace StartupArena

variable (A : StartupArena)

/-- Whole RAM input width per physical processor. -/
def stride : ℕ := 2*A.literal+(A.teams-1)*A.link
/-- The first writable address, immediately after all physical input words. -/
def frame : ℕ := A.processors*A.stride
/-- First bit word of the residue, extension and H* packet. -/
def dense : ℕ := A.frame+112
/-- Saved header from the exterior block reference scan. -/
def broadcastBase : ℕ := A.dense+A.copied
/-- First substituted pin bit. -/
def ibase : ℕ := A.broadcastBase+A.header
/-- Total width of one full pin field across the team. -/
def count : ℕ := A.processors*A.literal
/-- First saved live pin bit. -/
def hbase : ℕ := A.ibase+A.count
/-- First available scratch address for the demand directory and later stages. -/
def next : ℕ := A.hbase+A.count

/-- Actual scalar operands installed by the packet encoder. Unclaimed fields are
supplied by the subsequent native stages through the public-operand bank. -/
def operands {w d : ℕ} (u : Fin A.teams) (off : ℕ) (p : ReferencePacket w d) : PacketOperands :=
  ⟨⟨u.val,A.teams,A.processors,A.literal,A.link,d,A.ibase,A.hbase,A.dense+p.offset⟩,
    A.frame,A.header,A.broadcastBase,⟨off,A.copied,A.dense⟩,p.entry.length⟩

/-- The complete one-team allocation, used to bound the machine's word width. -/
theorem next_eq : A.next = A.processors*(2*A.literal+(A.teams-1)*A.link)+112+
    A.copied+A.header+2*(A.processors*A.literal) := by
  unfold next hbase ibase broadcastBase dense frame stride count; omega

/-- The wired layout and operand tuple agree whenever the arena dimensions are taken
from the very same processor. Thus the operands enter via ordinary site literal bits. -/
theorem operandsAtSite_eq {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (header copied off : ℕ) (p : ReferencePacket w d) :
    let arena : StartupArena := ⟨R+1,r,G.program.length+t,link,header,copied⟩
    arena.operands u off p = operandsAtSite G u arena.ibase arena.hbase (arena.dense+p.offset)
      arena.frame header arena.broadcastBase ⟨off,copied,arena.dense⟩ p := rfl

set_option maxHeartbeats 600000 in
/-- All scalar operands, both pin scans and both native advice/header copies fit
simultaneously, including the extension decoder's sentinel. Only the physical counts,
the source slot, and the ceiling of the single contiguous allocation enter the proof. -/
theorem fits {w d : ℕ} (u : Fin A.teams) (off : ℕ) (p : ReferencePacket w d)
    (three : 2 < A.teams) (procs : 0 < A.processors) (lit : 0 < A.literal) (link : 0 < A.link)
    (hdr : 0 < A.header) (block : A.header ≤ A.link*A.processors) (slot : off < A.literal)
    (packet : p.bits.length ≤ A.copied) (copies : A.copied ≤ A.processors) (ceiling : A.next < 2^w) :
    let B := A.operands u off p
    B.Fits w ∧ B.broadcast.Fits w B.frameBase ∧ B.advice.Fits B.broadcast w B.frameBase ∧
      ExtendedFrame.Fits w B.frameBase B.advice.dst B.entryWords ∧
      LoopFits w B.layout ∧ IdentityFits B.layout w ∧ B.layout.width ≤ B.layout.count := by
  intro B
  have hp : p.offset+d ≤ A.copied := p.bits_length ▸ packet
  have stack : A.frame+112+A.copied+A.header+2*A.count = A.next := by
    dsimp only [next,hbase,ibase,broadcastBase,dense]; omega
  have pos : 0 < w := by
    by_contra! hz
    have eq : w=0 := by omega
    rw [eq,pow_zero] at ceiling
    omega
  have entries : p.entry.length ≤ p.offset := (Nat.le_add_right p.entry.length 81).trans
    (Nat.le_mul_of_pos_left _ pos)
  have lstride : B.layout.stride = A.stride := by
    change A.literal+(A.teams-1)*A.link+A.literal = 2*A.literal+(A.teams-1)*A.link
    omega
  have input := Nat.le_mul_of_pos_left A.stride procs
  change A.stride ≤ A.frame at input
  have slit : A.literal ≤ A.stride := by dsimp [stride]; omega
  have teamlt : A.teams ≤ A.stride := by
    have m := Nat.le_mul_of_pos_right (A.teams-1) link
    dsimp [stride]; omega
  have linklt : A.link ≤ A.stride := by
    have h := Nat.le_mul_of_pos_left A.link (by omega : 0 < A.teams-1)
    dsimp [stride]; omega
  have procnt : A.processors ≤ A.count := Nat.le_mul_of_pos_right _ lit
  have dw : d ≤ A.count := by omega
  have slarge : A.frame+112+A.copied+A.header+2*A.count < 2^w := stack ▸ ceiling
  have ib : A.ibase = A.frame+112+A.copied+A.header := rfl
  have hb : A.hbase = A.frame+112+A.copied+A.header+A.count := rfl
  have strideFit : B.layout.processors*B.layout.stride = A.frame := by rw [lstride]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_,dw⟩
  · intro x hx
    change x ∈ [A.frame,u.val,A.teams,A.processors,A.literal,A.link,A.header,A.ibase,A.hbase,d,
      A.dense+p.offset,A.broadcastBase,off,A.copied,A.dense,p.entry.length,w] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have own := u.isLt
    have hw : w < 2^w := Nat.lt_two_pow_self
    rcases hx with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst x <;>
      first | omega | (dsimp only [dense,broadcastBase]; omega)
  · exact ⟨three,u.isLt,procs,link,hdr,block,le_rfl,by change A.frame+31 ≤ A.frame+112+A.copied; omega,
      by change A.frame+112+A.copied+A.header < 2^w; omega⟩
  · refine ⟨slot,copies,by change A.frame+112+A.copied ≤ 2^w; omega,?_,?_⟩
    · intro x hx
      change x < A.frame at hx
      change ¬ (A.frame+112 ≤ x ∧ _); omega
    · intro j hj
      change ¬ (A.frame+112 ≤ A.frame+j ∧ _); omega
  · refine ⟨by change A.frame+112 < 2^w; omega,le_rfl,?_⟩
    change A.frame+112+p.entry.length*w+81*w < 2^w
    have e : p.entry.length*w+81*w = p.offset := by unfold ReferencePacket.offset; ring
    omega
  · refine ⟨lit, fun x hx => (livePinAddress_lt B.layout hx).trans_le ?_, ?_, ?_⟩
    · rw [strideFit]; omega
    · intro x hx
      change x < A.count at hx
      change A.ibase+x < 2^w
      omega
    · intro x hx _
      change x < A.count at hx
      change A.hbase+x < 2^w
      omega
  · refine ⟨lit,?_,?_⟩
    · intro i hi
      exact (livePinAddress_lt B.layout (show i < B.layout.count from hi.trans_le dw)).trans_le (by rw [strideFit]; omega)
    · intro i hi
      change i < d at hi
      change A.frame+112+p.offset+i < 2^w
      omega

end StartupArena
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

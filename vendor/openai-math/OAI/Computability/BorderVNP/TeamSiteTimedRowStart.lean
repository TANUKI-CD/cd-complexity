-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.TeamSiteChunkRun
import OAI.Computability.BorderVNP.TeamSiteTimedSupply
import OAI.Computability.BorderVNP.TransmissionISA
import OAI.Computability.BorderVNP.FiniteProcessorFrames
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.TeamBurstCallbackReplay
import OAI.Computability.BorderVNP.BranchIncidenceCount

-- OAI/Computability/BorderVNP/TeamSiteTimedRegular.lean
section

/-! # Replaying ordinary loop segments inside the trusted-clock processor

At the private loader boundary an ordinary segment stops. The next segment is
the separately installed, metered native call. All ordinary registers, record
ports and program counters retain their existing physical embeddings.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- Actual location of a local RAM work port, including the shared physical record buffer. -/
abbrev loopPort (q : TeamSite.Port r k ((m+1)*g)) : TeamClocked.Port (Layout.Port r k ((m+1)*g)) :=
  .user (Layout.site q)

theorem loopPort_injective : Function.Injective (loopPort (r:=r) (k:=k) (m:=m) (g:=g)) :=
  (fun _ _ h => Layout.site_injective (TeamClocked.Port.user.inj h))

/-- Genuine outer site label for a local RAM instruction. -/
abbrev loopLabel {P : TeamOpcode.Program p r k a} (last : Bool) (q : Loop.Label P Q (m+1) g) : Label P Q m g :=
  .site (.block (.loop last q))

/-- Elementary loop fragments are cut at entry to the separately metered macro. -/
noncomputable def regular (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) :
    StackCode (TeamSite.Port r k ((m+1)*g)) (Loop.Label P Q (m+1) g)
  | .privateCall _ _ _ (.load .start) => .halt false
  | q => Loop.code P (fun j => extend (lib j) (mark j)) q

variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)

private theorem regular_row (last : Bool) (q : Loop.Label P Q (m+1) g)
    (h : (regular P lib mark q).returns = false) :
    code P lib mark (loopLabel last q) = (regular P lib mark q).rename loopPort (loopLabel last) := by
  have away : ∀ sg j pc, q ≠ .privateCall sg j pc (.load .start) := by
    rintro sg j pc rfl
    contradiction
  rw [site_row P lib mark _ (fun _ _ _ _ eq => by
    cases eq
    exact away _ _ _ rfl)]
  have mount (op : StackOp (TeamSite.Port r k ((m+1)*g)) (Loop.Label P Q (m+1) g)) :
      (((op.rename Endpoint.Port.site (.loop last)).rename Processor.endpoint .block).rename
        TeamClocked.Port.user Label.site) = op.rename loopPort (loopLabel last) := by
    cases op <;> rfl
  cases q with
  | close sg live | reject => contradiction
  | privateCall sg j pc q =>
    cases q with
    | load t =>
      cases t <;> first | exact (away sg j pc rfl).elim | (simp only [Processor.code,Endpoint.code,regular]; exact mount _)
    | run _ | result _ => simp only [Processor.code,Endpoint.code,regular]; exact mount _
  | _ => simp only [Processor.code,Endpoint.code,regular]; exact mount _

/-- An ordinary loop segment replays on the actual larger processor, preserving
all external ports, including the independent reusable timer. -/
theorem regular_lift (last : Bool) {t q bs q' rest out}
    (base : Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g))))
    (h : StackRuns (replay (regular P lib mark)) t (q,bs) (base ∘ loopPort) (q',rest) out) :
    StackRuns (replay (code P lib mark)) t (loopLabel last q,bs) base
      (loopLabel last q',rest) (installStacks loopPort base out) := by
  have x := TeamLink.replay_lift h (code P lib mark) loopPort loopPort_injective (loopLabel last) base
    (regular_row P lib mark last)
  rwa [installStacks_eq loopPort_injective base (base ∘ loopPort) (fun _ => rfl)] at x

/-- The guarded opcode fetch, charge, and transition to its callback are entirely
outside private invocation and consume no branch bits. -/
theorem regular_clock (sg : Option Bool) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (block left elapsed max : Word w) (safe : elapsed.val+left.val < 2^w)
    (base : Stacks (TeamSite.Port r k ((m+1)*g)))
    (hc : base ∘ TeamSite.Port.clock = TeamLocalClock.bank pub s block left elapsed max) (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (replay (regular P lib mark)) n (.clock sg (.enter s.pc),bits) base
      (.clock sg (.exit x.1),bits) (installStacks TeamSite.Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,run⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  have lift := run.lift TeamSite.Port.clock (fun _ _ h => TeamSite.Port.clock.inj h) (Loop.Label.clock sg) base
    (target := regular P lib mark) (by intro q h; cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at h)
  have he := installStacks_eq (fun _ _ h => TeamSite.Port.clock.inj h) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment lift bits⟩

/-- The shared timestamp clear runs after every admitted callback, including private zero. -/
theorem regular_reset (sg : Option Bool) (pc : Fin p) (s : Stacks (TeamSite.Port r k ((m+1)*g))) (bs : List Bool) :
    StackRuns (replay (regular P lib mark)) ((s (.clock .stamp)).length+1)
      (Loop.resume sg pc,bs) s (.clock sg (.enter pc),bs) (Function.update s (.clock .stamp) []) :=
  replay_segment (TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (regular P lib mark)
    (.reset sg pc) (.clock sg (.enter pc)) (fun _ => rfl)) bs

/-- An ordinary adaptive read or write uses its actual old-word bits and emits the
canonical record pair while preserving the timer boundary. -/
theorem regular_memory (sg : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r)
    (old : Word w) (suffix : List Bool) {rs : List (WordRecord (w+1))}
    {s : Stacks (TeamSite.Port r k ((m+1)*g))} (h : Ready hw H rs s) (pub : Fin k → Word w)
    (state : TeamOpcode.State w p r) (meter : Fin 6 → Word w) (tick cap : Word w)
    (clock : s ∘ TeamSite.Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*w+227 ∧ StackRuns (replay (regular P lib mark)) t
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (Loop.resume sg pc,suffix) out ∧ Ready hw H (rs ++ TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ TeamSite.Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have ready := h.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix ready free
  let label := Loop.Label.memory (P := P) (Q := Q) (m := m+1) (g := g) sg pc op
  have path := TeamLink.replay_lift run (regular P lib mark) memory memory_injective label s (by
    intro j hj; cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj)
  have first : StackRuns (replay (regular P lib mark)) 1
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (label (TeamMemoryCallback.entry op), (wordBits old).reverse ++ suffix) s := by
    cases op <;> exact .cons (.goto rfl) (.nil ..)
  have last : StackRuns (replay (regular P lib mark)) 1 (label .done,suffix) (withMemory s b)
      (Loop.resume sg pc,suffix) (withMemory s b) := .cons (.goto rfl) (.nil ..)
  rw [installStacks_eq memory_injective s (s ∘ memory) (fun _ => rfl), installMemory] at path
  refine ⟨_,_,by omega,(first.trans path).trans last,h.withMemory out,?_⟩
  funext j
  cases j with
  | isa j => exact congrFun out.registers j
  | stamp => exact out.time
  | copyScratch => exact out.tmp
  | meter j => exact congrFun clock (.meter j)
  | maxBurst => exact congrFun clock .maxBurst

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedOrdinary.lean
section

/-! # Ordinary RAM callbacks in the clocked team interpreter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)
open private ordinary_budget slots_empty encode_negative from OAI.Computability.BorderVNP.TeamSiteChunkRun

variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

/-- Every signed continuation, binary guess and ordinary memory action executes
entirely on the regular loop portion and produces its prescribed record suffix.
This uses no bound on any private tape program. -/
theorem ordinary_callback (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (mark : Fin a → Γ) (M : TeamOpcode.Macros w a) (fuel : ℕ)
    (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {s : Stacks (Port r k ((m+1)*g))}
    (work : Ready hw H rs s) (clock : s ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (ordinary : ∀ j addr len pc, out ≠ .call j addr len pc)
    (action : (out.action M bank).action = some e.action)
    (advance : (out.action M bank).advance e.choices e.old = some (next,e.sign))
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g fuel e.action.extra ∧
      StackRuns (replay (regular P lib mark)) t
        (.clock sg (.exit (.callback out)),eventBits e ++ suffix) s
        (Loop.resume (Loop.times sg (signBit e.sign)) next.pc,suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) b ∧ b ∘ Port.clock = win.callbackBank pub next.reg tick := by
  simp only [eventBits,List.append_assoc]
  rcases e with ⟨ac,vs,bits,weight⟩
  have simpleTime : 1 ≤ eventBudget w m g fuel 0 := le_trans (by omega) (ordinary_budget w m g fuel)
  cases out with
  | sign negative pc =>
    change some (.ordinary none) = some ac at action
    cases action
    cases bits <;> cases vs <;> try contradiction
    change some (⟨pc,bank.reg⟩, if negative then .minus else .plus) = some (next,weight) at advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
    simp only [slots_empty,List.append_nil,encode_negative]
    exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
  | native cb =>
    cases cb with
    | accept | reject | returnState => contradiction
    | next pc =>
      change some (.ordinary none) = some ac at action
      cases action
      cases bits <;> cases vs <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
    | choose yes no =>
      change some (.ordinary none) = some ac at action
      cases action
      rcases bits with _ | ⟨b,_ | ⟨_,tail⟩⟩ <;> cases vs <;> try contradiction
      change some (⟨if b then yes else no,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,by cases b <;> exact .cons (.goto rfl) (.nil ..),work,clock⟩
    | read dst addr pc =>
      change some (.ordinary (some ((bank.reg addr).val,none))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc, Function.update bank.reg dst v⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := regular_memory P lib mark sg pc (.load dst addr) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.load dst addr) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.load dst addr) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
    | write addr src pc =>
      change some (.ordinary (some ((bank.reg addr).val,some (bank.reg src)))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := regular_memory P lib mark sg pc (.store addr src) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.store addr src) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.store addr src) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
  | call j addr len pc => exact (ordinary j addr len pc rfl).elim

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedBurst.lean
section

/-! # Reading the real burst argument before a trusted native private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open RAMSerialization (WordRecord)
open private burstClock from OAI.Computability.BorderVNP.TeamSiteChunkRun

variable {Q Γ : Type} {p reg k routines m g w H : ℕ}
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (mark : Fin routines → Γ)
local notation "SitePort" => TeamSite.Port reg k ((m+1)*g)
local notation "FullPort" => TeamClocked.Port (Layout.Port reg k ((m+1)*g))

/-- The guarded word-gather fragment on the regular work bank, cut exactly at
the private machine entry and reusable by both the integer and field processors. -/
theorem regular_burst_gather (sg : Option Bool) (j : Fin routines) (addr len : Fin reg) (pc : Fin p)
    {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))} {base : Stacks SitePort}
    (h : Work.Ready hw H rs base)
    (start length tick cap : Word w)
    (address : base (isa (.reg addr)) = wordBits start)
    (count : base (isa (.reg len)) = wordBits length)
    (stamp : base (.clock .stamp) = wordBits tick)
    (maxBurst : base (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    (suffix : List Bool) :
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (regular P lib mark)) t
        (.clock sg (.exit (.callback (.call j addr len pc))),TeamBurstProbe.choices vs++suffix)
        base (.privateCall sg j pc (.load .start),suffix) out ∧
      Work.Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs) out ∧
      out ∘ Port.clock = base ∘ Port.clock := by
  let s := base
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m+1) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m+1) (g := g) sg j pc (.load .start)
  have ready := h.burstReady addr len address count stamp maxBurst
  obtain ⟨t,u,ht,run,step,raw,marks,width,saved,regs,st,cap',guard,high⟩ :=
    TeamBurstCallback.replay_callback (regular P lib mark) Loop.burstPort Loop.burstPort_injective label resume
      (fun _ => rfl) s ready legal free vs hv suffix
  rw [installStacks_eq Loop.burstPort_injective s (s ∘ Loop.burstPort) (fun _ => rfl), Work.installBurst] at run
  refine ⟨t+1,Work.withBurst s u,by omega,.cons (.goto rfl) run,?_,burstClock s u regs st cap'⟩
  refine ⟨?_,step.scratch,step.lifted,step.buffer,step.fields,?_,
    raw.trans (TeamBurstProbe.bytes_eq_inputBits _),h.temp,h.tracks⟩
  · intro i
    cases i with
    | address => rw [show Work.withBurst s u (probe (.operand .address)) = _ from step.address,length_wordBits]
    | tick => rw [show Work.withBurst s u (probe (.operand .tick)) = _ from step.time,length_wordBits]
    | before => rw [show Work.withBurst s u (probe (.operand .before)) = [] from step.before]; simp
    | after => rw [show Work.withBurst s u (probe (.operand .after)) = [] from step.after]; simp
  · intro aux
    cases aux with
    | reverse => change (u (.step .privateReverse)).length ≤ w; rw [show u (.step .privateReverse) = [] from step.bytes]; simp
    | marks => change (u (.step .marks)).length ≤ w; simp [marks]
    | width => change (u (.step .width)).length ≤ w; simp [width]
    | saved => change (u (.step .saved)).length ≤ w; simp [saved]
    | high => change (u .high).length ≤ w; simp [high]
    | guard i =>
      change (u (.guard i)).length ≤ w
      rw [guard]
      cases i with
      | length => change (base (isa (.reg len))).length ≤ w; simp [count]
      | address => exact h.aux (.guard .address)
      | cap => exact h.aux (.guard .cap)
      | _ => exact Nat.zero_le _

/-- The true timed site gathers every old-word bit in order and reaches its genuine
private entry. The checked record suffix, registers, and stacks outside the site
work bank are all determined at this point. -/
theorem burst_gather (last : Bool) (sg : Option Bool) (j : Fin routines) (addr len : Fin reg) (pc : Fin p)
    {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))} {base : Stacks FullPort}
    (h : Work.Ready hw H rs (base ∘ TeamClocked.Port.user ∘ Layout.site))
    (start length tick cap : Word w)
    (address : base (.user (Layout.site (isa (.reg addr)))) = wordBits start)
    (count : base (.user (Layout.site (isa (.reg len)))) = wordBits length)
    (stamp : base (.user (Layout.site (.clock .stamp))) = wordBits tick)
    (maxBurst : base (.user (Layout.site (.clock .maxBurst))) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    (suffix : List Bool) :
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (code P lib mark)) t
        (.site (.block (.loop last (.clock sg (.exit (.callback (.call j addr len pc)))))),TeamBurstProbe.choices vs++suffix)
        base (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),suffix) out ∧
      Work.Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs)
        (out ∘ TeamClocked.Port.user ∘ Layout.site) ∧
      out ∘ TeamClocked.Port.user ∘ Layout.site ∘ Port.clock = base ∘ TeamClocked.Port.user ∘ Layout.site ∘ Port.clock ∧
      ∀ x, (∀ a : SitePort, TeamClocked.Port.user (Layout.site a) ≠ x) → out x = base x := by
  obtain ⟨t,out,cost,run,bank,clock⟩ := regular_burst_gather P lib mark sg j addr len pc h
    start length tick cap address count stamp maxBurst legal free vs hv suffix
  let bank' := installStacks loopPort base out
  have image : bank' ∘ TeamClocked.Port.user ∘ Layout.site = out := funext (installStacks_at loopPort_injective base out)
  refine ⟨t,bank',cost,regular_lift P lib mark last base run,image ▸ bank,?_,fun x hx => installStacks_outside _ _ hx⟩
  change (bank' ∘ TeamClocked.Port.user ∘ Layout.site) ∘ Port.clock = _
  rw [image]
  exact clock

/-- A failed range guard halts at the real timed site's rejecting label without consuming choices. -/
theorem burst_reject (last : Bool) (sg : Option Bool) (j : Fin routines) (addr len : Fin reg) (pc : Fin p)
    {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))} {base : Stacks FullPort}
    (h : Work.Ready hw H rs (base ∘ TeamClocked.Port.user ∘ Layout.site))
    (start length tick cap : Word w)
    (address : base (.user (Layout.site (isa (.reg addr)))) = wordBits start)
    (count : base (.user (Layout.site (isa (.reg len)))) = wordBits length)
    (stamp : base (.user (Layout.site (.clock .stamp))) = wordBits tick)
    (maxBurst : base (.user (Layout.site (.clock .maxBurst))) = wordBits cap)
    (bad : ¬ (length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)) (suffix : List Bool) :
    ∃ t ≤ 1+TeamBurstCallback.rejectCost w, ∃ out,
      let q : Label P Q m g := .site (.block (.loop last (.burst sg j addr len pc (.entry TeamBurstEntry.rejection))))
      StackRuns (replay (code P lib mark)) t
        (.site (.block (.loop last (.clock sg (.exit (.callback (.call j addr len pc)))))),suffix)
        base (q,suffix) out ∧ code P lib mark q = .halt false := by
  let s := base ∘ loopPort
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m+1) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m+1) (g := g) sg j pc (.load .start)
  obtain ⟨t,ht,b,run,halt⟩ := TeamBurstCallback.start_invalid_label (regular P lib mark) Loop.burstPort
    Loop.burstPort_injective label resume (fun _ => rfl) s (h.burstReady addr len address count stamp maxBurst) bad
  rw [installStacks_eq Loop.burstPort_injective s ((base ∘ TeamClocked.Port.user ∘ Layout.site) ∘ Loop.burstPort) (fun _ => rfl)] at run
  have lift := regular_lift P lib mark last base (replay_segment run suffix)
  refine ⟨t+1,by omega,_,.cons (.goto rfl) lift,?_⟩
  change ((((regular P lib mark (label (.entry TeamBurstEntry.rejection))).rename Endpoint.Port.site
    (Endpoint.Label.loop last)).rename Processor.endpoint Processor.Label.block).rename TeamClocked.Port.user Label.site) =
    .halt false
  rw [halt]; rfl

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedFrame.lean
section

/-! # Framing the repeated timed callback in the physical site bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape TeamPrivateFragment
variable {r k m g : ℕ}
private abbrev Full := Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every stack outside the RAM work ports agrees after a complete callback. -/
def Framed (a b : Full (r:=r) (k:=k) (m:=m) (g:=g)) : Prop :=
  ∀ p, (∀ j, loopPort (m:=m) (g:=g) j ≠ p) → b p = a p

theorem Framed.refl (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) : Framed b b := fun _ _ => rfl

theorem Framed.trans {x y z : Full (r:=r) (k:=k) (m:=m) (g:=g)} (h : Framed x y) (j : Framed y z) :
    Framed x z := fun p outside => (j p outside).trans (h p outside)

theorem Framed.meter {x y : Full (r:=r) (k:=k) (m:=m) (g:=g)} {N : ℕ} (h : Framed x y)
    (meter : MeterReady x N) : MeterReady y N :=
  ⟨(h _ (by simp [loopPort])).trans meter.1, (h _ (by simp [loopPort])).trans meter.2.1,
    (h _ (by simp [loopPort])).trans meter.2.2.1, (h _ (by simp [loopPort])).trans meter.2.2.2⟩

/-- Every deterministic phase that touches only RAM ports preserves the same frame. -/
theorem framed_install (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) (s : Stacks (Port r k ((m+1)*g))) :
    Framed b (installStacks loopPort b s) := fun _ absent => installStacks_outside b s absent

/-- Read back the exact RAM work bank at the end of an ordinary installed phase. -/
theorem loop_install (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) (s : Stacks (Port r k ((m+1)*g))) :
    installStacks loopPort b s ∘ loopPort = s := funext (installStacks_at loopPort_injective b s)

/-- The timed native cleanup erases the private burst and all tracks of the RAM work
bank, retaining its previously constructed records and all remaining registers. -/
theorem returned_loop (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) (N : ℕ) :
    installStacks (TeamPrivateMeterCall.wired r k m g) b (TeamPrivateMeterCall.finished N) ∘ loopPort =
      Work.clearPrivate (b ∘ loopPort) := by
  rw [← Work.installPrivate (m:=m+1) (g:=g)]
  funext p
  by_cases present : ∃ j : TeamPrivateInput.NativePort (m+1) g, privateTape j = p
  · obtain ⟨j,rfl⟩ := present
    exact (installStacks_at (TeamPrivateMeterCall.wired_injective r k m g) b
      (TeamPrivateMeterCall.finished N) (.native j)).trans
      (installStacks_at privateTape_injective (b ∘ loopPort) (fun _ => []) j).symm
  · have absent : ∀ j, TeamPrivateMeterCall.wired r k m g j ≠ loopPort p := by
      rintro (_ | _ | _ | _ | j) eq <;> first | cases eq |
        exact present ⟨j,loopPort_injective eq⟩
    exact (installStacks_outside _ _ absent).trans (installStacks_outside (b ∘ loopPort) (fun _ => []) (not_exists.mp present)).symm

/-- The physically restored unary template and empty reset scratch make the completed
native call preserve the entire external caller frame. -/
theorem returned_frame {b : Full (r:=r) (k:=k) (m:=m) (g:=g)} {N : ℕ} (h : MeterReady b N) :
    Framed b (installStacks (TeamPrivateMeterCall.wired r k m g) b (TeamPrivateMeterCall.finished N)) := by
  intro p outside
  by_cases seen : ∃ j, TeamPrivateMeterCall.wired r k m g j = p
  · obtain ⟨j,rfl⟩ := seen
    rw [installStacks_at (TeamPrivateMeterCall.wired_injective r k m g)]
    cases j with
    | template => exact h.1.symm
    | copyScratch => exact h.2.1.symm
    | meterRaw => exact h.2.2.1.symm
    | meterScratch => exact h.2.2.2.symm
    | native j => exact (outside (privateTape j) rfl).elim
  · exact installStacks_outside _ _ (not_exists.mp seen)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedStop.lean
section

/-! # Physical stopping cases for the trusted-clock team loop

An accepted or deferred instruction reaches its true endpoint without touching the
remaining supply. A rejected guard or bad range reaches a physical rejecting row
outside the sorter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteEvents TeamSiteChoices SupplyRun
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- The physically reached label distinguishes a good live or halted close from
a rejected instruction, even when an earlier valid private return had weight zero. -/
def outcome (last : Bool) (sg : Option Bool) (pc : Fin p) (q : Label P Q m g) : Verdict → Prop
  | .accepted => q = loopLabel last (.close sg none)
  | .handoff => q = loopLabel last (.close sg (some pc))
  | .reject => (∃ z : Endpoint.Label P Q (m+1) g, q = .site (.block z)) ∧ code P lib mark q = .halt false

private theorem noncallback (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (c : Window w)
    (last : Bool) (sg : Option Bool) (ex : TeamLocalClock.Loop.Exit p r a) (q : Loop.Label P Q (m+1) g)
    (guard : exit P pub s c = ex) (terminal : ∀ out, ex ≠ .callback out)
    (row : regular P lib mark (.clock sg (.exit ex)) = .goto q)
    (base : FullBank) (suffix : List Bool) (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) :
    ∃ t ≤ 1050*(w+1)^2+1, StackRuns (replay (code P lib mark)) t
      (loopLabel last (.clock sg (.enter s.pc)),suffix) base (loopLabel last q,suffix) base := by
  let b := base ∘ loopPort (m:=m) (g:=g)
  obtain ⟨t,ht,run⟩ := regular_clock P lib mark sg pub s c.block c.global c.elapsed c.cap safe b clock suffix
  change StackRuns (replay (regular P lib mark)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix)
    (installStacks Port.clock b (outputBank P pub s c)) at run
  rw [guard,noncallback_bank P pub s c (fun o => guard ▸ terminal o),
    installStacks_eq (fun _ _ he => Port.clock.inj he) b _ (congrFun clock)] at run
  have go : StackRuns (replay (regular P lib mark)) 1 (.clock sg (.exit ex),suffix) b (q,suffix) b :=
    replay_segment (.cons (.goto row) (.nil ..)) suffix
  have lift := regular_lift P lib mark last base (run.trans go)
  rw [installStacks_eq loopPort_injective base b (fun _ => rfl)] at lift
  exact ⟨t+1,by omega,lift⟩

private theorem bad_callback (last : Bool) (sg : Option Bool) (pc : Fin p) (bank : PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bad : Invalid bank out) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) (rs : List (WordRecord (w+1))) (base : FullBank)
    (ready : Work.Ready hw H rs (base ∘ loopPort)) (clock : base ∘ loopPort ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (suffix : List Bool) :
    ∃ t q b, t ≤ 1+TeamBurstCallback.rejectCost w ∧ StackRuns (replay (code P lib mark)) t
      (loopLabel last (.clock sg (.exit (.callback out))),suffix) base (q,suffix) b ∧ outcome P lib mark last sg pc q .reject := by
  cases bad with
  | nativeReject | nativeReturn =>
    exact ⟨2,.site (.block .invalid),base,by unfold TeamBurstCallback.rejectCost; omega,
      .cons (.goto rfl) (.cons (.goto rfl) (.nil ..)),⟨.invalid,rfl⟩,rfl⟩
  | badAddress j addr len next overflow =>
    obtain ⟨t,ht,b,run,halt⟩ := burst_reject P lib mark last sg j addr len next ready
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr)))
      (congrFun clock (.isa (.reg len))) (congrFun clock .stamp) (congrFun clock .maxBurst)
      (fun h => Nat.not_le_of_lt overflow h.2) suffix
    exact ⟨t,_,b,ht,run,⟨_,rfl⟩,halt⟩

/-- The finite native supply description's terminal case always gives a real physical
terminal or the precise handoff label. The accepting and deferred cases preserve the
full caller bank. -/
theorem stop_run (pub : Fin k → Word w) (N : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (u : Supply) (v : Verdict) (halt : SupplyRun.Run P pub (fun j => TimedSupply.shadow N (lib j)) (N+1) s c u [] s c v)
    (last : Bool) (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort)) :
    ∃ t q b, t ≤ Work.closeBudget w ∧ StackRuns (replay (code P lib mark)) t
      (loopLabel last (.clock sg (.enter s.pc)),suffix) base (q,suffix) b ∧
      outcome P lib mark last sg s.pc q v ∧ (v ≠ .reject → b = base) := by
  cases halt with
  | accept h =>
    obtain ⟨t,ht,run⟩ := noncallback P lib mark pub s c last sg _ (.close sg none) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,by unfold Work.closeBudget; omega,run,rfl,fun _ => rfl⟩
  | handoff h =>
    obtain ⟨t,ht,run⟩ := noncallback P lib mark pub s c last sg _ (.close sg (some s.pc)) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,by unfold Work.closeBudget; omega,run,rfl,fun _ => rfl⟩
  | rejectGuard h =>
    obtain ⟨t,ht,run⟩ := noncallback P lib mark pub s c last sg _ .reject h (fun _ => by simp) rfl base suffix safe clock
    have endStep : StackRuns (replay (code P lib mark)) 1 (loopLabel last .reject,suffix) base
        (.site (.block .invalid),suffix) base := .cons (.goto rfl) (.nil ..)
    exact ⟨t+1,_,base,by unfold Work.closeBudget TeamBurstCallback.rejectCost; omega,
      run.trans endStep,⟨⟨.invalid,rfl⟩,rfl⟩,fun _ => rfl⟩
  | rejectCallback admit _ reason =>
    let b := base ∘ loopPort (m:=m) (g:=g)
    let win := c.charge (opcodeBurst P s).val
    let cb := win.callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
    let mid := installStacks Port.clock b cb
    obtain ⟨t,ht,guard⟩ := regular_clock P lib mark sg pub s c.block c.global c.elapsed c.cap safe b clock suffix
    change StackRuns (replay (regular P lib mark)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix)
      (installStacks Port.clock b (outputBank P pub s c)) at guard
    rw [admit,callback_bank P pub s c _ admit] at guard
    have lift := regular_lift P lib mark last base guard
    let full := installStacks loopPort base mid
    have back : full ∘ loopPort = mid := loop_install base mid
    have hb : (full ∘ loopPort) ∘ Port.clock = cb := by
      rw [back]; exact funext fun j => installStacks_at (fun _ _ he => Port.clock.inj he) ..
    have wr : Work.Ready hw H rs (full ∘ loopPort) := back ▸ ready.installClock cb
    obtain ⟨z,q,out,hz,path,reject⟩ := bad_callback P lib mark last sg s.pc _ _ reason win c.first pub rs full wr hb suffix
    exact ⟨t+z,q,out,by unfold Work.closeBudget; omega,lift.trans path,reject,fun h => (h rfl).elim⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedBudget.lean
section

/-! # Physical site time with per-call trusted clock reset and cleanup

A private call pays for its actual bit string, its independently reset timer,
the physical tape interpreter and cleanup. The sum of these charges is covered
by the local logical block time. The site pays the clock-generation startup once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedBudget

open VPVNP TeamPrivateTape TeamSite.Processor TeamPrivateMeterCall Filter

/-- Fixed constant for the concrete timed macro and its two dispatch jumps. -/
def meterCoefficient (m g : ℕ) := (2*g+4)+(2*g+9)+(3*((m+1)*g)+2)+(2*((m+1)*g)+12)

/-- The actual clocked stack run, including the two outer jumps, is bounded in its
original input size and the inclusive source timer. -/
theorem meter_steps {Q Γ : Type} {m g : ℕ} (M : Macro Q Γ m g) (mark : Γ) (bs : List Bool)
    (N : ℕ) {steps choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      steps M.start (timedInput M mark bs N) choices out u) (cap : steps ≤ N+1) :
    TeamPrivateMeterCall.steps bs N steps u+2 ≤ meterCoefficient m g*(N+1+bs.length) := by
  let total := N+1+bs.length
  have data : bs.length ≤ total := by dsimp [total]; omega
  have reset : N ≤ total := by dsimp [total]; omega
  have exec : steps ≤ total := cap.trans (Nat.le_add_right ..)
  have unit : 1 ≤ total := by dsimp [total]; omega
  have head := TeamPrivateMeterCall.steps_le M mark bs N native
  calc
    _ ≤ (2*g+4)*bs.length+(2*g+9)*N+steps*(3*((m+1)*g)+2)+(2*((m+1)*g)+12) := by omega
    _ ≤ (2*g+4)*total+(2*g+9)*total+(3*((m+1)*g)+2)*total+(2*((m+1)*g)+12)*total := by
      apply Nat.add_le_add
      · apply Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ data) (Nat.mul_le_mul_left _ reset))
        rw [Nat.mul_comm steps]
        exact Nat.mul_le_mul_left _ exec
      · simpa using Nat.mul_le_mul_left (2*((m+1)*g)+12) unit
    _ = _ := by simp [meterCoefficient,Nat.add_mul,total]

/-- At most one timed call is charged per source instruction. A burst of `q` words
contributes exactly `q*w` input bits in the physical word spelling. -/
def calls {w : ℕ} (K N : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  (es.map fun z => K*(N+1+z.action.extra*w)).sum

/-- All private resets and burst moves are covered by the same logical charge used by the scheduler. -/
theorem calls_le {w : ℕ} (K N : ℕ) (es : List (TeamRAM.Event w)) :
    calls K N es ≤ TeamTapeHandoff.cost es * (K*(N+1+w)) := by
  induction es with
  | nil => simp [calls,TeamTapeHandoff.cost,RAMBuckets.cost]
  | cons z es ih =>
    change K*(N+1+z.action.extra*w)+calls K N es ≤ (1+z.action.extra+TeamTapeHandoff.cost es)*_
    rw [Nat.add_mul]
    apply Nat.add_le_add _ ih
    rw [Nat.mul_left_comm (1+z.action.extra) K]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

/-- The clock for the actual instruction block with metered private callbacks.
Charging the original instruction loop as well includes all register guards,
record emission, finite-PC handoffs and the terminal fetch. -/
def body {w : ℕ} (m g K N : ℕ) (es : List (TeamRAM.Event w)) :=
  Row.nativeCost w m g (N+1) es + calls K N es

/-- A pointwise bound at the paper's exact per-private-call cutoff, independent of
the number or placement of the calls within the block. -/
theorem body_le {w n : ℕ} (m g K : ℕ) (es : List (TeamRAM.Event w)) (hn : 1 ≤ n)
    (width : w ≤ n) (charge : TeamTapeHandoff.cost es ≤ n) :
    body m g K (n^25) es ≤ (Work.coefficient m g+4500+3*K)*n^26 := by
  have p : n ≤ n^25 := Nat.le_self_pow (by decide) n
  have c : n^25+1+w ≤ 3*n^25 := by omega
  have overhead := (calls_le K (n^25) es).trans (Nat.mul_le_mul charge (Nat.mul_le_mul_left K c))
  have coef : n*(K*(3*n^25)) = (3*K)*n^26 := by ring
  exact (Nat.add_le_add (Work.chunk_budget_le m g es hn width le_rfl charge)
    (overhead.trans_eq coef)).trans_eq (Nat.add_mul _ _ _).symm

/-- The entire concrete row fits under the inner site clock, leaving room for the
trusted input-dependent `n^25`-timer preparation within the outer `n^36` horizon. -/
theorem eventually_row (r k m g K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w d e dataLength : ℕ} (es : List (TeamRAM.Event w)) (rowCount : ℕ) (last : Bool),
      w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n → TeamTapeHandoff.cost es ≤ n →
      let t := Budget.total r k n d e w dataLength (body m g K (n^25) es) rowCount last
      t ≤ n^35 ∧ t+TeamClocked.prepSteps 25 n ≤ n^36 := by
  filter_upwards [eventually_ge_atTop 4000010,eventually_ge_atTop (r+2),eventually_ge_atTop (k+8),
    eventually_ge_atTop (Work.coefficient m g+4500+3*K),TrustedClock.eventually_prep_room] with n big hr hk coeff prep
  intro w d e dataLength es rowCount last hw capacity dim data charge t
  have positive : 1 ≤ n := by omega
  have inner := (body_le m g K es positive (by omega) charge).trans (Nat.mul_le_mul_right (n^26) coeff)
  have fit : body m g K (n^25) es ≤ n^28 := by
    apply inner.trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right positive (by decide)
  have spent : t ≤ n^35 := (Budget.total_le rowCount last big hr hk hw capacity dim data fit).trans
    (Nat.pow_le_pow_right positive (by decide))
  exact ⟨spent,(Nat.add_le_add_right spent _).trans prep⟩

end TeamSite.TimedBudget

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedPrivateCallback.lean
section

/-! # The complete metered physical burst callback, including signed resumption -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {p reg k routines m g w H N : ℕ}

/-- The real processor gathers the declared interval, executes its trusted metered routine,
multiplies the sign, and resumes with the new record suffix and restored external frame. -/
theorem private_callback (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (mark : Fin routines → Γ) (last : Bool) (sg : Option Bool) (j : Fin routines) (addr len : Fin reg)
    (pc : Fin p) {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))}
    {base : Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))}
    (work : Work.Ready hw H rs (base ∘ loopPort)) (meter : MeterReady base N)
    (start length tick cap : Word w)
    (address : base (loopPort (isa (.reg addr))) = wordBits start)
    (count : base (loopPort (isa (.reg len))) = wordBits length)
    (stamp : base (loopPort (.clock .stamp)) = wordBits tick)
    (maxBurst : base (loopPort (.clock .maxBurst)) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    {steps bits sign tracks}
    (native : Run ((lib j).timedTable (mark j)) steps (lib j).start ((lib j).timedInitial (mark j) N vs)
      bits sign tracks) (hn : steps ≤ N) (suffix : List Bool) :
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0+
      TimedBudget.meterCoefficient m g*(N+1+vs.length*w)+1 ∧
      StackRuns (replay (code P lib mark)) t
        (loopLabel last (.clock sg (.exit (.callback (.call j addr len pc)))),TeamBurstProbe.choices vs++bits++suffix) base
        (loopLabel last (Loop.resume (Loop.times sg sign) pc),suffix) out ∧
      Work.Ready hw H (rs++TeamBurstProbe.records start tick vs) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = base ∘ loopPort ∘ Port.clock ∧ Framed base out := by
  obtain ⟨t,stage,ht,gather,hbank,hclock,hframe⟩ := burst_gather P lib mark last sg j addr len pc work
    start length tick cap address count stamp maxBurst legal free vs hv (bits++suffix)
  have frame : Framed base stage := hframe
  let bs := TeamPrivateCall.inputBits vs
  have inputs := ready_of_site bs (frame.meter meter) hbank.privateInput
  have call := run_call P lib mark last sg j pc bs N native suffix stage inputs
  let out := installStacks (TeamPrivateMeterCall.wired reg k m g) stage (TeamPrivateMeterCall.finished N)
  have back : StackRuns (replay (code P lib mark)) 1
      (loopLabel last (.privateCall sg j pc (.result sign)),suffix) out
      (loopLabel last (Loop.resume (Loop.times sg sign) pc),suffix) out := .cons (.goto rfl) (.nil ..)
  have cost := TimedBudget.meter_steps (lib j) (mark j) bs N native (by omega)
  rw [show bs.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at cost
  refine ⟨t+(TeamPrivateMeterCall.steps bs N steps tracks+2)+1,out,?_,?_,?_,?_,frame.trans (returned_frame (frame.meter meter))⟩
  · exact Nat.add_le_add_right (Nat.add_le_add ht cost) 1
  · simpa only [List.append_assoc] using (gather.trans call).trans back
  · rw [show out ∘ loopPort = Work.clearPrivate (stage ∘ loopPort) from returned_loop stage N]
    exact hbank.clearPrivate
  · change (out ∘ loopPort) ∘ Port.clock = _
    rw [show out ∘ loopPort = Work.clearPrivate (stage ∘ loopPort) from returned_loop stage N]
    exact hclock

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedCallback.lean
section

/-! # Complete charged callbacks at the true native timeout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)
variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

private theorem collect_budget (w m g N q : ℕ) :
    1 + TeamBurstCallback.entryCost w q + TeamBurstProbe.loopTime w q 0 + 1 ≤
      eventBudget w m g (N+1) q := by
  unfold eventBudget TeamBurstCallback.entryCost TeamBurstProbe.loopTime
  ring_nf
  omega

/-- The actual fixed clocked processor implements every successful native event, including
a zero-weight timeout on a malformed private input. It charges one reset per private
call and leaves the template, the enclosing frame and its exact records ready. -/
theorem callback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
    (N : ℕ) (last : Bool) (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {base : FullBank}
    (work : Ready hw H rs (base ∘ loopPort)) (meter : MeterReady base N)
    (clock : base ∘ loopPort ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (action : (out.action (fun j => (lib j).timedEval (mark j) N) bank).action = some e.action)
    (advance : (out.action (fun j => (lib j).timedEval (mark j) N) bank).advance e.choices e.old = some (next,e.sign))
    (cap : e.action.extra ≤ win.cap.val) (time : tick.val+e.action.extra ≤ 2^w)
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g (N+1) e.action.extra + TimedBudget.meterCoefficient m g*(N+1+e.action.extra*w) ∧
      StackRuns (replay (code P lib mark)) t
        (loopLabel last (.clock sg (.exit (.callback out))),eventBits e ++ suffix) base
        (loopLabel last (Loop.resume (Loop.times sg (signBit e.sign)) next.pc),suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) (b ∘ loopPort) ∧
      b ∘ loopPort ∘ Port.clock = win.callbackBank pub next.reg tick ∧ Framed base b := by
  by_cases ord : ∀ j addr len pc, out ≠ .call j addr len pc
  · obtain ⟨t,b,ht,run,wr,cb⟩ := ordinary_callback P lib mark (fun j => (lib j).timedEval (mark j) N)
      (N+1) sg out bank e next win tick pub work clock ord action advance free suffix
    have lift := regular_lift P lib mark last base run
    let z := installStacks loopPort base b
    have hz : z ∘ loopPort = b := loop_install base b
    exact ⟨t,z,ht.trans (Nat.le_add_right ..),lift,hz ▸ wr,
      (congrArg (· ∘ Port.clock) hz).trans cb,framed_install base b⟩
  · push Not at ord
    obtain ⟨j,addr,len,pc,rfl⟩ := ord
    rcases e with ⟨ac,vs,bits,weight⟩
    change (if (bank.reg addr).val+(bank.reg len).val ≤ 2^w
      then some (.burst (bank.reg addr).val (bank.reg len).val) else none) = some ac at action
    split at action <;> try contradiction
    rename_i legal
    obtain rfl := Option.some.inj action
    change (if vs.length = (bank.reg len).val then ((lib j).timedEval (mark j) N vs bits).map
      (fun z => (⟨pc,bank.reg⟩,z)) else none) = some (next,weight) at advance
    split at advance <;> try contradiction
    rename_i length
    obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,hn,sign,u,native,rfl⟩ := ((lib j).timedEval_iff ..).mp he
    have range : (bank.reg addr).val+vs.length ≤ 2^w := length.symm ▸ legal
    have ticks : tick.val+vs.length ≤ 2^w := length.symm ▸ time
    obtain ⟨t,b,ht,run,wr,cb,fr⟩ := private_callback P lib mark last sg j addr len pc work meter
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr))) (congrFun clock (.isa (.reg len)))
      (congrFun clock .stamp) (congrFun clock .maxBurst) ⟨cap,legal⟩ (length ▸ free) vs length native hn suffix
    have eqSlots := TeamEventRecords.burst_slots (bank.reg addr) tick vs bits (TeamPrivateCall.sign sign) range ticks
    rw [length] at eqSlots
    rw [eqSlots] at wr
    have init := collect_budget w m g N (bank.reg len).val
    simp only [eventBits,List.append_assoc,signBit_sign,TeamTranscript.Action.extra]
    refine ⟨t,b,?_,by simpa only [List.append_assoc] using run,wr,cb.trans clock,fr⟩
    rw [length] at ht
    omega

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedEvent.lean
section

/-! # One full timed native RAM instruction on the installed physical site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)
open private charged_result old_length_le from OAI.Computability.BorderVNP.TeamSiteChunkRun

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- The true guarded RAM fetch, its actual native callback, and its timestamp reset
form one replay at the physical site. All burst and private choices occur exactly in
the native event's bit string. -/
theorem event_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
    (N : ℕ) (pub : Fin k → Word w) (last : Bool) (s next : TeamOpcode.State w p r) (c : Window w)
    (sg : Option Bool) (e : TeamRAM.Event w) (rs : List (WordRecord (w+1))) (base : FullBank) (rest : List Bool)
    (safe : c.Safe) (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
    (act : (P.fetch pub (fun j => (lib j).timedEval (mark j) N) s).action = some e.action)
    (go : (P.fetch pub (fun j => (lib j).timedEval (mark j) N) s).advance e.choices e.old = some (next,e.sign))
    (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t out, t ≤ instructionBudget w m g (N+1) e.action.extra + TimedBudget.meterCoefficient m g*(N+1+e.action.extra*w) ∧
      StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),eventBits e++rest) base
        (loopLabel last (.clock (Loop.times sg (signBit e.sign)) (.enter next.pc)),rest) out ∧
      Work.Ready hw H (rs++physicalSlots (c.elapsed.val+1) e) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = (c.charge e.action.extra).bank pub next ∧
      (rs++physicalSlots (c.elapsed.val+1) e).length + 2*(c.charge e.action.extra).block.val ≤ 4*H ∧
      Framed base out := by
  let M : TeamOpcode.Macros w a := fun j => (lib j).timedEval (mark j) N
  let prep := TeamOpcode.prepare P pub s
  let win := c.charge e.action.extra
  let tick := c.first
  let cb := win.callbackBank pub prep.2.reg tick
  let mid := installStacks Port.clock (base ∘ loopPort (m:=m) (g:=g)) cb
  let full := installStacks loopPort base mid
  have cr := charged_result P pub M s c e act cap fits
  obtain ⟨n,hn,guard⟩ := regular_clock P lib mark sg pub s c.block c.global c.elapsed c.cap safe (base ∘ loopPort)
    clock (eventBits e++rest)
  rw [cr] at guard
  have staged := regular_lift P lib mark last base guard
  have back : full ∘ loopPort = mid := loop_install base mid
  have cm : (full ∘ loopPort) ∘ Port.clock = cb := by
    rw [back]; exact funext fun u => installStacks_at (fun _ _ he => Port.clock.inj he) ..
  have frame := framed_install base mid
  have wr : Work.Ready hw H rs (full ∘ loopPort) := back ▸ ready.installClock cb
  rw [← TeamOpcode.prepare_action] at act go
  have first := c.first_val safe fits
  obtain ⟨hblock,_,htime,_⟩ := c.charged_values e.action.extra safe fits
  have tickBound : tick.val+e.action.extra ≤ 2^w := by
    have he := (c.charge e.action.extra).elapsed.isLt
    change c.first.val + _ ≤ _; rw [first]; omega
  have count := old_length_le _ _ _ act go
  have room := fits.1
  obtain ⟨t,b,ht,call,hr,cbank,fr⟩ := callback_run P lib mark N last sg prep.1 prep.2 e next win tick pub
    wr (frame.meter meter) cm act go cap tickBound (by omega) rest
  let clean := Function.update (b ∘ loopPort (m:=m) (g:=g)) (.clock .stamp) []
  let out := installStacks loopPort b clean
  have hc : out ∘ loopPort = clean := loop_install b clean
  have reset := regular_lift P lib mark last b
    (regular_reset P lib mark (Loop.times sg (signBit e.sign)) next.pc (b ∘ loopPort) rest)
  have tickLen : ((b ∘ loopPort) (.clock .stamp)).length = w :=
    (congrArg List.length (congrFun cbank .stamp)).trans (BurstRAM.length_wordBits _)
  rw [tickLen] at reset
  rw [show tick.val = c.elapsed.val+1 from first] at hr
  refine ⟨_,out,?_,(staged.trans call).trans reset,hc ▸ hr.reset,?_,?_,frame.trans (fr.trans (framed_install b clean))⟩
  · unfold instructionBudget
    omega
  · change (out ∘ loopPort) ∘ Port.clock = _
    rw [hc]
    exact reset_clock win pub next tick (b ∘ loopPort) cbank
  · rw [List.length_append,hblock]
    have hlen := slots_length_le (c.elapsed.val+1) e
    omega

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedChunk.lean
section

/-! # Exact full-loop replay of the timed site on every physical choice supply -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteEvents TeamSiteChoices SupplyRun
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every typed charged chunk executes on the installed time-limited physical processor.
The restored template suffices for the next burst, even after a zero-weight timeout. -/
theorem chunk_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
    (N : ℕ) (pub : Fin k → Word w) (last : Bool) {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (TeamRAM.Event w)} (chunk : Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t out, t ≤ Work.chunkBudget w m g (N+1) es + TimedBudget.calls (TimedBudget.meterCoefficient m g) N es ∧
      StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),chunkBits es++rest) base
        (loopLabel last (.clock (chunkSign sg es) (.enter z.pc)),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = fin.bank pub z ∧
      (rs++chunkSlots (c.elapsed.val+1) es).length+2*fin.block.val ≤ 4*H ∧ Framed base out := by
  induction chunk generalizing sg rs base with
  | nil =>
    refine ⟨0,base,by simp [TimedBudget.calls],.nil ..,?_,clock,?_,Framed.refl base⟩ <;>
      simpa only [chunkSlots,TeamEventRecords.historySlots,List.append_nil]
  | @cons s c e next es z fin act go fits cap later ih =>
    obtain ⟨t,mid,ht,first,wr,cb,room,fr⟩ := event_run P lib mark N pub last s next c sg e rs base
      (chunkBits es++rest) safe fits cap act go clock ready meter space
    obtain ⟨_,_,time,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨u,out,hu,path,wr',cb',room',fr'⟩ := ih (Loop.times sg (signBit e.sign)) _ mid hs cb wr (fr.meter meter) room
    have stamp : (c.charge e.action.extra).elapsed.val+1 = c.elapsed.val+1+(1+e.action.extra) := by omega
    refine ⟨t+u,out,?_,?_,?_,cb',?_,fr.trans fr'⟩
    · simp only [Work.chunkBudget_cons,TimedBudget.calls,List.map_cons,List.sum_cons] at hu ⊢
      omega
    · simpa only [chunkBits,List.flatMap_cons,List.append_assoc,chunkSign,List.foldl_cons] using first.trans path
    · simpa only [chunkSlots,TeamEventRecords.historySlots,stamp,List.append_assoc] using wr'
    · simpa only [chunkSlots,TeamEventRecords.historySlots,stamp,List.append_assoc] using room'

/-- A complete accepting or deferred native chunk reaches precisely the designated
physical local close with its canonical final bank, at the timed-site budget. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (N : ℕ) (last : Bool)
    {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (chunk : Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin)
    (live : Option (Fin p)) (closed : Closed P pub z fin live)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t out, t ≤ TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es ∧
      StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),chunkBits es++rest) base
        (loopLabel last (.close (chunkSign sg es) live),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = fin.bank pub z ∧ Framed base out := by
  obtain ⟨t,mid,ht,run,wr,cb,_,fr⟩ := chunk_run P lib mark N pub last chunk sg rs base rest safe clock ready meter space
  let sup : Supply := fun _ => false
  have hfin := (chunk.clock safe).2.2.1
  rcases closed with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain ⟨u,q,b,hu,endRun,qeq,beq⟩ := stop_run P lib mark pub N z fin sup .accepted (.accept h) last
      (chunkSign sg es) _ mid rest hfin cb wr
    have same := beq (by decide)
    subst b
    change q = _ at qeq
    subst q
    refine ⟨t+u,mid,?_,run.trans endRun,wr,cb,fr⟩
    unfold TimedBudget.body Processor.Row.nativeCost; omega
  · obtain ⟨u,q,b,hu,endRun,qeq,beq⟩ := stop_run P lib mark pub N z fin sup .handoff (.handoff h) last
      (chunkSign sg es) _ mid rest hfin cb wr
    have same := beq (by decide)
    subst b
    change q = _ at qeq
    subst q
    refine ⟨t+u,mid,?_,run.trans endRun,wr,cb,fr⟩
    unfold TimedBudget.body Processor.Row.nativeCost; omega

/-- On every branch supply, the true processor has a complete finite block path.
No termination assumption is made on the unmetered private program. Accepted and
deferred paths expose the actual canonical records and registers; rejection reaches
the genuine pre-sort zero terminal. -/
theorem supplied_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (hm : ∀ j, (lib j).alphabet.blank ≠ mark j)
    (N : ℕ) (last : Bool) (s : TeamOpcode.State w p r) (c : Window w) (u : Supply)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ es z fin v, Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin ∧
      Prefix u (chunkBits es) ∧ SupplyRun.Run P pub (fun j => TimedSupply.shadow N (lib j)) (N+1)
        z fin (drop u (chunkBits es).length) [] z fin v ∧
      ∃ t q out, t ≤ TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es ∧
        StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),chunkBits es++suffix) base
          (q,suffix) out ∧ outcome P lib mark last (chunkSign sg es) z.pc q v ∧ (v ≠ .reject →
        Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) (out ∘ loopPort) ∧
        out ∘ loopPort ∘ Port.clock = fin.bank pub z ∧ Framed base out) := by
  obtain ⟨es,z,fin,v,ch,pre,h⟩ := TimedSupply.exists_history P pub lib mark hm N s c u safe
  obtain ⟨t,mid,ht,run,wr,cb,_,fr⟩ := chunk_run P lib mark N pub last ch sg rs base suffix safe clock ready meter space
  obtain ⟨u',q,out,hu,endRun,ok,eq⟩ := stop_run P lib mark pub N z fin _ v h last (chunkSign sg es) _ mid suffix
    (ch.clock safe).2.2.1 cb wr
  refine ⟨es,z,fin,v,ch,pre,h,t+u',q,out,?_,run.trans endRun,ok,fun hgood => eq hgood ▸ ⟨wr,cb,fr⟩⟩
  unfold TimedBudget.body Processor.Row.nativeCost; omega

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedRowModel.lean
section

/-! # Reading a true timed RAM certificate from a physical site terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamTapeHandoff TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (leaves mem_leaves_iff)
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
/-- The parsed site context uses the ordinary physical port layout widened by the trusted timer tape. -/
abbrev Site (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (n d e w : ℕ) :=
  Processor.Row.Context P (fun j => extend (lib j) (mark j)) n d e w

variable (X : Site P lib mark n d e w)

/-- The genuine unmasked sorter terminal, including valid zero-weight rows. -/
def Checked (q : Label P Q m g) (sg : Option Bool) : Prop :=
  ∃ z, q = .site (.sort sg (some z)) ∧ TeamTapeInputRoute.Verify.processor.body.code z = .halt true

/-- The physical prelude and whole row start at the bank with its trusted native template.
The enclosing source clock has already charged its generation. -/
def Model (bits : List Bool) (sg : Option Bool) (pass : Prop) (T : ℕ) : Prop :=
  ∃ t < T, ∃ q out b, StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
    (TrustedClock.installed Layout.input X.raw) (q,[]) out ∧ code P lib mark q = .halt b ∧
    (b = true ↔ pass ∧ sg.isSome = true) ∧
    (∀ z, Checked q z ↔ pass ∧ z = sg) ∧ (b = true → negative P q = sg.getD false)

/-- The clock envelope includes the actual timed reset cost for each call. -/
noncomputable def budget (N : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  X.cost (TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es) es

/-- A chronological row with the genuine metered native semantics. -/
abbrev Endpoint (N : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r) : Prop :=
  EndpointRow P X.pub (fun j => (lib j).timedEval (mark j) N) X.block X.limit X.cap X.frame es out

/-- A row certifies the exact branch string after validating its transmitted
frame and all occupied sorter lanes. -/
def certified (N : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ es out, Endpoint X N es out ∧ X.guard out = true ∧ X.sorted es ∧ bits = chunkBits es ∧ chunkSign (some false) es = sg

/-- All accepted timed rows reach their exact physical terminal. -/
def forward (N : ℕ) : Prop := ∀ es out, Endpoint X N es out →
  Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es)

/-- Every physical supply gives a rejected row or the checked run of a timed native endpoint. -/
def supplied (N : ℕ) : Prop := ∀ u : Supply,
  (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
  ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
    Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es)

/-- The elapsed clock of an unmasked checked timed row. -/
def checkedRun (T : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ t < T, ∃ q bank, StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
    (TrustedClock.installed Layout.input X.raw) (q,[]) bank ∧ Checked q sg

theorem checked_halt {q : Label P Q m g} {sg : Option Bool} (h : Checked q sg) :
    code P lib mark q = .halt sg.isSome ∧ negative P q = sg.getD false := by
  obtain ⟨z,rfl,row⟩ := h
  have old := Processor.Row.checked_halt (lib:=fun j => extend (lib j) (mark j))
    (q:=Processor.Label.sort (P:=P) (Q:=Q) (m:=m+1) (g:=g) sg (some z)) ⟨z,rfl,row⟩
  change (Processor.code P _ (.sort sg (some z))).rename TeamClocked.Port.user Label.site = _ ∧ _
  rw [old.1]
  exact ⟨rfl,rfl⟩

private theorem compare {u : Supply} {bits bs : List Bool} {weight : Option Bool} {pass : Prop} {T t : ℕ}
    (h : Model X bs weight pass T) (hbits : Prefix u bits) (hbs : Prefix u bs)
    {q bank b} (run : StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
      (TrustedClock.installed Layout.input X.raw) (q,[]) bank) (halt : code P lib mark q = .halt b) :
    bits = bs ∧ (b = true ↔ pass ∧ weight.isSome = true) ∧
      (∀ z, Checked q z ↔ pass ∧ z = weight) ∧ (b = true → negative P q = weight.getD false) := by
  obtain ⟨t',_,q',bank',b',replay,terminal,accepted,checked,sign⟩ := h
  obtain ⟨spelling,_,rfl,_⟩ := TeamSiteWitness.prefix_unique u hbits hbs run replay halt terminal
  obtain rfl := StackOp.halt.inj (halt.symm.trans terminal)
  exact ⟨spelling,accepted,checked,sign⟩

private theorem terminal {N : ℕ} (all : supplied X N) {bits : List Bool} {t q bank b}
    (run : StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
      (TrustedClock.installed Layout.input X.raw) (q,[]) bank) (halt : code P lib mark q = .halt b) :
    (b = true → certified X N bits (some (negative P q))) ∧ (∀ sg, Checked q sg → certified X N bits sg) := by
  let u := TeamSiteChoices.extend bits
  have hb : Prefix u bits := prefix_extend _
  rcases all u with ⟨bs,weight,T,pre,model⟩ | ⟨es,out,pre,row,model⟩
  · obtain ⟨_,accept,check,_⟩ := compare X model hb pre run halt
    exact ⟨fun h => ((accept.mp h).1).elim,fun sg h => (((check sg).mp h).1).elim⟩
  · obtain ⟨eq,accept,check,sign⟩ := compare X model hb pre run halt
    constructor
    · intro h
      obtain ⟨⟨guard,sort⟩,live⟩ := accept.mp h
      refine ⟨es,out,row,guard,sort,eq,?_⟩
      rw [sign h]
      cases eq : chunkSign (some false) es <;> simp_all
    · intro sg h
      obtain ⟨⟨guard,sort⟩,weight⟩ := (check sg).mp h
      exact ⟨es,out,row,guard,sort,eq,weight.symm⟩

/-- True finite leaves coincide with certified chronological spellings and their
nonzero signs at any clock covering the admitted rows. -/
theorem leaf_iff {N T : ℕ} (emit : forward X N) (all : supplied X N)
    (clock : ∀ es out, Endpoint X N es out → budget X N es ≤ T) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ leaves (code P lib mark) (negative P) T (.site Processor.start) (TrustedClock.installed Layout.input X.raw) ↔
      certified X N bits (some z) := by
  rw [mem_leaves_iff]
  constructor
  · rintro ⟨t,_,q,b,run,halt,sg⟩
    exact sg ▸ (terminal X all run halt).1 rfl
  · rintro ⟨es,out,row,guard,sort,rfl,sg⟩
    obtain ⟨t,ht,q,b,ok,run,halt,valid,_,sign⟩ := emit es out row
    have yes := valid.mpr ⟨⟨guard,sort⟩,sg ▸ rfl⟩
    exact ⟨t,ht.trans_le (clock es out row),q,b,run,yes ▸ halt,(sign yes).trans (by rw [sg]; rfl)⟩

/-- Unmasked physical checks also retain zero-weight native paths. -/
theorem checked_iff {N T : ℕ} (emit : forward X N) (all : supplied X N)
    (clock : ∀ es out, Endpoint X N es out → budget X N es ≤ T) (bits : List Bool) (sg : Option Bool) :
    checkedRun X T bits sg ↔ certified X N bits sg := by
  constructor
  · rintro ⟨t,_,q,b,run,check⟩
    exact (terminal X all run (checked_halt (lib:=lib) (mark:=mark) check).1).2 sg check
  · rintro ⟨es,out,row,guard,sort,rfl,rfl⟩
    obtain ⟨t,ht,q,b,_,run,_,_,check,_⟩ := emit es out row
    exact ⟨t,ht.trans_le (clock es out row),q,b,run,(check _).mpr ⟨⟨guard,sort⟩,rfl⟩⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedRowBudget.lean
section

/-! # Uniform clock for the installed timed endpoint and sorter row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamTapeHandoff Filter
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}

/-- Each real timed endpoint respects the same local logical charge, including
a halted predecessor whose row is empty. -/
theorem charge_le (X : Site P lib mark n d e w) (N : ℕ) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (row : Endpoint X N es out) : TeamTapeHandoff.cost es ≤ X.block.val := by
  change EndpointRow P X.pub _ X.block X.limit X.cap X.frame es out at row
  cases hf : X.frame with
  | accepted elapsed =>
    rw [hf] at row
    obtain ⟨rfl,_,_⟩ := row
    exact Nat.zero_le _
  | live pc regs elapsed =>
    rw [hf] at row
    obtain ⟨safe,pc,z,fin,_,chunk,_⟩ := row
    exact (chunk.clock (X.windowSafe elapsed safe)).1

/-- The actual complete physical row fits the remaining source clock after
the fixed input-measured private timer has been constructed. -/
theorem eventually_budget (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w : ℕ} (X : Site P lib mark n d e w) (dataLength : ℕ),
      X.block.val ≤ n → 2+e+d ≤ n → dataLength ≤ n →
      X.preludeTicks ≤ Processor.Budget.inputCost n w (2^e) dataLength + Processor.Budget.prefixCost r k w X.last →
      ∀ es out, Endpoint X (n^25) es out → budget X (n^25) es ≤ n^36-TeamClocked.prepSteps 25 n := by
  filter_upwards [TimedBudget.eventually_row r k m g (TimedBudget.meterCoefficient m g)] with n bound
  intro d e w X dataLength block dim data pre es out row
  have cost := (charge_le X _ row).trans block
  have step := bound es (X.slots es).length X.last X.hw X.hB dim data cost
  have total := X.cost_le_total dataLength pre (TimedBudget.body m g (TimedBudget.meterCoefficient m g) (n^25) es) es
  change budget X (n^25) es ≤ _ at total
  omega

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedPostlude.lean
section

/-! # Transport of the physical frame checks and sorter after a timed RAM block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TrustedClock
open private all_successors successor_rename step_next step_lift_row from OAI.Computability.BorderVNP.RoutingISACallInversion

variable {Q Γ : Type} {p r k a m g : ℕ}
variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "Full" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every processor phase reachable after the RAM exits to its outgoing frame. -/
def postlude : Processor.Label P Q (m+1) g → Prop
  | .block (.loop _ (.close ..)) | .block (.finish ..) | .block (.done _) | .block .invalid |
    .close .. | .sort .. | .reject => True
  | _ => False

private theorem finish_post (sg : Option Bool) (ok : Bool) :
    postlude (m:=m) (g:=g) P (.block (Endpoint.finishLabel (Q:=Q) sg ok)) := by
  cases ok <;> trivial

private theorem post_step (q : Processor.Label P Q (m+1) g) (post : postlude P q) :
    successors (postlude P) (old q) := by
  cases q with
  | block ep =>
    cases ep with
    | loop last x => cases x <;> first | contradiction | trivial
    | finish sg x =>
      rw [Processor.code,successor_rename] <;> try (intro z eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | apply finish_post | exact all_successors _ _ (fun _ => by trivial) _
    | done | invalid => trivial
    | startup => contradiction
  | close sg x =>
    apply all_successors
    rintro (_|_) <;> trivial
  | sort sg x => apply all_successors; intro; trivial
  | reject => trivial
  | _ => contradiction

private theorem replay_successors {K S : Type} (good : S → Prop) (op : StackOp K S) (bits : List Bool)
    (h : successors good op) :
    successors (fun z : S × List Bool => good z.1)
      (match op with
       | .choose l r => match bits with | [] => .halt false | b::bs => .goto ((if b then r else l),bs)
       | instr => instr.rename id (fun s => (s,bits))) := by
  cases op <;> first | exact h | (cases bits with | nil => trivial | cons b bs => cases b <;> first | exact h.1 | exact h.2)

/-- The real frame comparison, record closure and both virtual sort lanes can run
unchanged after a native timeout. The enclosing template and clock are preserved. -/
theorem postlude_run {t q bits s q' rest s'} (path : StackRuns (replay old) t (q,bits) s (q',rest) s')
    (start : postlude P q) (outer : Full) :
    StackRuns (replay (code P lib mark)) t (.site q,bits) (installStacks TeamClocked.Port.user outer s)
      (.site q',rest) (installStacks TeamClocked.Port.user outer s') := by
  let ports := TeamClocked.Port.user (K := Layout.Port r k ((m+1)*g))
  have inj : Function.Injective ports := fun _ _ => TeamClocked.Port.user.inj
  let labels := fun z : Processor.Label P Q (m+1) g × List Bool => (Label.site (m:=m) z.1,z.2)
  have all {t : ℕ} {z z' : Processor.Label P Q (m+1) g × List Bool} {b b'}
      (run : StackRuns (replay old) t z b z' b') (late : postlude P z.1) :
      StackRuns (replay (code P lib mark)) t (labels z) (installStacks ports outer b)
        (labels z') (installStacks ports outer b') := by
    induction run with
    | nil => exact .nil ..
    | @cons z b u v z' b' t step tail ih =>
      have nxt := step_next step (replay_successors (postlude P) (old z.1) z.2 (post_step P lib mark z.1 late))
      apply StackRuns.cons _ (ih nxt)
      apply step_lift_row step ports inj labels outer
      obtain ⟨q,bs⟩ := z
      have row := site_row P lib mark q fun last sg j pc eq => by subst q; exact late
      dsimp only [labels]
      rw [replay,row,replay]
      cases h : old q <;> simp only [StackOp.rename,Function.comp_def,id_eq,ports]
      cases bs <;> simp; split <;> rfl
  exact all path start

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedRowStart.lean
section

/-! # Actual trusted-clock row startup on every predecessor frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw
local notation "result" => Startup.result p X.frame X.limit
local notation "decoded" => Startup.decoded X.pub X.frame X.block (Startup.remaining p X.frame X.limit) X.cap []

/-- The physically installed ordinary site after the incoming frame is decoded. -/
noncomputable def decodedSite :=
  installStacks Processor.endpoint X.base (installStacks Endpoint.startup (X.base ∘ Processor.endpoint) decoded)

/-- The installed trusted timer and the physically decoded incoming frame. -/
noncomputable def startBank := installStacks TeamClocked.Port.user initial (decodedSite X)

/-- The deterministic prefix up to the decoded predecessor, just before the
ordinary and timed machines leave startup. No private callback can occur here. -/
theorem decoded_before :
    ∃ t ≤ X.preludeTicks+Startup.budget r w,
      StackRuns old t Processor.start (StackCompiler.labeledInput Layout.input X.raw)
        (.block (.startup X.last (.done result))) (decodedSite X) := by
  let lib' := fun j => extend (lib j) (mark j)
  obtain ⟨t,ht,run⟩ := Startup.run p X.fits X.pub X.frame X.block X.limit X.cap []
  rw [List.append_nil] at run
  let base := X.base ∘ Processor.endpoint
  have hr := run.lift Endpoint.startup Endpoint.startup_injective (Endpoint.Label.startup (P:=P) X.last) base
    (target:=Endpoint.code P lib') (by intro q h; cases q with | done res => cases res <;> contradiction | _ => rfl)
  rw [installStacks_eq Endpoint.startup_injective base _ (congrFun X.startup)] at hr
  have hp := hr.lift Processor.endpoint Processor.endpoint_injective Processor.Label.block X.base (target:=old)
    (by intro q h; cases q <;> first | rfl | simp [Endpoint.code] at h)
  rw [installStacks_eq Processor.endpoint_injective X.base base (fun _ => rfl)] at hp
  exact ⟨_,by omega,X.prelude.trans hp⟩

/-- The ordinary and metered tables have the same deterministic execution up to the
decoded incoming frame. Only the metered table carries the trusted template. -/
theorem decoded_start (bits : List Bool) :
    ∃ t ≤ X.preludeTicks+Startup.budget r w+1,
      StackRuns (replay old) t (Processor.start,bits) (StackCompiler.labeledInput Layout.input X.raw)
        (.block (Endpoint.afterStartup X.last result),bits) (decodedSite X) ∧
      StackRuns (replay (code P lib mark)) t (.site Processor.start,bits) initial
        (.site (.block (Endpoint.afterStartup X.last result)),bits) (startBank X) := by
  obtain ⟨t,ht,oldPrefix⟩ := decoded_before X
  have earlier : ¬ TrustedClock.afterStartup P (.block (.startup X.last (.done result)) : Processor.Label P Q (m+1) g) :=
    not_false
  have newPrefix := prelude_run P lib mark X.raw oldPrefix earlier
  have lastOld : StackRuns old 1 (.block (.startup X.last (.done result))) (decodedSite X)
      (.block (Endpoint.afterStartup X.last result)) (decodedSite X) := .cons (.goto rfl) (.nil ..)
  have lastNew : StackRuns (code P lib mark) 1 (.site (.block (.startup X.last (.done result)))) (startBank X)
      (.site (.block (Endpoint.afterStartup X.last result))) (startBank X) := .cons (.goto rfl) (.nil ..)
  exact ⟨_,by omega,replay_segment (oldPrefix.trans lastOld) bits,replay_segment (newPrefix.trans lastNew) bits⟩

/-- Out-of-range predecessor counters and clocks reject at the actual invalid label. -/
theorem invalid_startup (bad : result = .reject) : ∃ T, Model X [] none False T := by
  obtain ⟨t,_,_,run⟩ := decoded_start X []
  rw [bad] at run
  exact ⟨t+1,t,by omega,_,_,false,run,rfl,by simp,fun z => by simp [Checked,Endpoint.afterStartup],by simp⟩

/-- A genuine live predecessor installs its true clock and registers in the
same work bank as the initialized time-zero records. -/
theorem start_live (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (bits : List Bool) :
    ∃ t ≤ X.preludeTicks+Startup.budget r w+1,
      StackRuns (replay (code P lib mark)) t (.site Processor.start,bits) initial
        (loopLabel X.last (.clock (some false) (.enter s.pc)),bits) (startBank X) ∧
      startBank X ∘ loopPort = X.loopBank s elapsed ∧ MeterReady (startBank X) (X.raw.length^25) := by
  obtain ⟨t,ht,_,run⟩ := decoded_start X bits
  have hv : (packed w s.pc.val).val = s.pc.val := packed_val (lt_of_lt_of_le s.pc.isLt X.fits)
  have hl : TeamLocalClockPC.lookup p s.pc.val = .live s.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed s.pc X.fits
  simp only [frame,Startup.result,Frame.elapsed,safe,ite_true,hv,hl] at run
  refine ⟨t,ht,run,?_,(installed_ready X.raw).install _⟩
  have hremaining : Startup.remaining p X.frame X.limit = packed w (X.limit.val-elapsed.val) := by
    simp only [frame,Startup.remaining,hv,s.pc.isLt,safe,and_self,ite_true]
  have read (j : TeamSite.Port r k ((m+1)*g)) :
      startBank X (loopPort j) = installStacks Endpoint.startup (X.base ∘ Processor.endpoint) decoded (.site j) :=
    (installStacks_at (fun _ _ => TeamClocked.Port.user.inj) initial (decodedSite X) (Layout.site j)).trans
      (installStacks_at Processor.endpoint_injective X.base _ (.site j))
  have he := Endpoint.startup_site (X.base ∘ Processor.endpoint) X.pub s.pc (packed w s.pc.val) s.reg X.block
    (packed w (X.limit.val-elapsed.val)) elapsed X.cap []
  funext j
  rw [Function.comp_apply,read,hremaining,frame]
  exact congrFun he j

/-- A physical rejected chunk before sorting determines a zero terminal on its
complete consumed spelling, regardless of any earlier signed private result. -/
theorem rejected_loop_model (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (bits : List Bool) (sg : Option Bool) {steps q out}
    (run : StackRuns (replay (code P lib mark)) steps
      (loopLabel X.last (.clock (some false) (.enter s.pc)),bits) (startBank X) (q,[]) out)
    (bad : outcome P lib mark X.last sg z.pc q .reject) : ∃ T, Model X bits none False T := by
  obtain ⟨t,_,pre,_,_⟩ := start_live X s elapsed frame safe bits
  obtain ⟨⟨q,rfl⟩,halt⟩ := bad
  exact ⟨t+steps+1,_,by omega,_,_,false,pre.trans run,halt,by simp,fun z => by simp [Checked],by simp⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

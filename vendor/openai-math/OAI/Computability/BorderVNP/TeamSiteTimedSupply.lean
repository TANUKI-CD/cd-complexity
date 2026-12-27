-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TeamSiteSupplyDeterminism
import OAI.Computability.BorderVNP.TeamSiteChunkRun
import OAI.Computability.BorderVNP.TeamSiteSupplyBank
import OAI.Computability.BorderVNP.TeamSiteSupplyGuard
import OAI.Computability.BorderVNP.TeamBurstCallbackReplay

-- OAI/Computability/BorderVNP/TeamSiteSupplyChunk.lean
section

/-! # Equivalence of supplied executions and guarded native chunks

The local native path conditions suffice to recover the actual supplied execution
when its finite spelling and terminal guard agree. A native private choice count
is bounded by its continuing transition count; an ordinary binary branch uses
one bit. Both bounds include paths of zero signed contribution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ} {P : TeamOpcode.Program p r k a}
  {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g} {fuel : ℕ}
  {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- Source action and countdown admission imply exactly the physical callback exit. -/
theorem admits_action (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (M : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w) (act : TeamTranscript.Action (Word w))
    (action : (P.fetch pub M s).action = some act) (cap : act.extra ≤ c.cap.val) (fits : c.Fits act.extra) :
    exit P pub s c = .callback (TeamOpcode.prepare P pub s).1 := by
  have charged : decision c.block.val c.global.val (opcodeBurst P s).val = .execute := by
    rw [opcodeBurst_eq P pub M s act action]
    exact (decision_execute_iff ..).mpr fits
  rw [exit, result_action P pub M s c act action cap, TeamLocalClock.Loop.afterGuard,charged]

/-- The terminal check on the remaining supply follows all complete event spellings. -/
theorem Run.stopped (h : Run P pub lib fuel s c supply es last fin verdict) :
    Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict := by
  induction h with
  | accept t => exact .accept t
  | handoff t => exact .handoff t
  | rejectGuard t => exact .rejectGuard t
  | rejectCallback t failed reason =>
    simpa only [chunkBits,List.flatMap_nil,List.length_nil,drop_zero] using
      Run.rejectCallback (lib := lib) (fuel := fuel) t failed reason
  | @cons s c sup z es last fin verdict _ _ _ _ ih =>
    rw [drop_drop] at ih
    simpa only [chunkBits,List.flatMap_cons,List.length_append,Next.bits,eventBits] using ih

/-- Replay a locally valid chunk on any supply spelling all its events, with the
verified terminal check on the unread suffix. No extra RAM word guess is introduced. -/
theorem of_chunk (h : Chunk (P.fetch pub (macros lib fuel)) s c es last fin)
    (hp : Prefix supply (chunkBits es))
    (endRun : Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict) :
    Run P pub lib fuel s c supply es last fin verdict := by
  induction h generalizing supply with
  | nil => simpa only [chunkBits,List.flatMap_nil,List.length_nil,drop_zero] using endRun
  | @cons s c e next es last fin action advance fits cap _ ih =>
    let z : Next w p r := ⟨e,next⟩
    obtain ⟨he,ht⟩ := (prefix_append supply z.bits (chunkBits es)).mp hp
    refine .cons (admits_action P pub _ s c _ action cap fits) ((decode_iff ..).mpr ⟨action,advance,cap,he⟩)
      fits (ih ht ?_)
    rw [drop_drop]
    simpa only [chunkBits,List.flatMap_cons,List.length_append,Next.bits,eventBits,z] using endRun

/-- Exact source description of every stopped processor execution, including rejection. -/
theorem run_iff_chunk : Run P pub lib fuel s c supply es last fin verdict ↔
    Chunk (P.fetch pub (macros lib fuel)) s c es last fin ∧ Prefix supply (chunkBits es) ∧
      Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict :=
  ⟨fun h => ⟨h.chunk,h.prefix,h.stopped⟩, fun ⟨h,hp,terminal⟩ => of_chunk h hp terminal⟩

private theorem choices_le_steps {d n q t bs out u} {T : TeamPrivateTape.Table Q d}
    (run : TeamPrivateFragment.Run T n q t bs out u) : bs.length ≤ n := by
  induction run with
  | stop => rfl
  | one _ _ ih => omega
  | two _ _ _ ih => exact Nat.succ_le_succ ih

/-- The complete native choice block has at most the number of continuing private
transitions, or the one bit of an ordinary branch. The final native halt uses no bit. -/
theorem advance_choices_bound (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (b : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (bs : List Bool)
    (vs : List (Word w)) {next sign}
    (advance : (out.action (macros lib fuel) b).advance bs vs = some (next,sign)) :
    bs.length ≤ max 1 (fuel-1) := by
  cases out with
  | call j addr len pc =>
    change (if vs.length = _ then ((lib j).eval fuel vs bs).map _ else none) = _ at advance
    split at advance
    · obtain ⟨sg,eval,_⟩ := Option.map_eq_some_iff.mp advance
      obtain ⟨n,lt,out,u,run,_⟩ := ((lib j).eval_iff ..).mp eval
      have := choices_le_steps run
      omega
    · contradiction
  | sign =>
    cases bs <;> first | exact Nat.zero_le _ | contradiction
  | native cb =>
    cases cb <;> rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩ <;>
      first | exact Nat.zero_le _ | exact le_max_left _ _ | contradiction

/-- Every event in a guarded chunk obeys the native binary choice clock. -/
theorem chunk_choices (h : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) :
    ∀ e ∈ es, e.choices.length ≤ max 1 (fuel-1) := by
  induction h with
  | nil => simp
  | cons action advance fits cap tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [← TeamOpcode.prepare_action] at advance
      exact advance_choices_bound lib fuel _ _ _ _ advance
    · exact ih e he

/-- A complete processor spelling cannot be a proper prefix of a different stopped
history from the same initial state and window. -/
theorem Run.prefix_free (first : Run P pub lib fuel s c supply es last fin verdict)
    {otherSupply es' last' fin' verdict'} (other : Run P pub lib fuel s c otherSupply es' last' fin' verdict')
    (initial : (chunkBits es).IsPrefix (chunkBits es')) :
    es = es' ∧ last = last' ∧ fin = fin' ∧ verdict = verdict' := by
  obtain ⟨tail,h⟩ := initial
  have hp := other.prefix
  rw [← h] at hp
  exact (first.on_prefix otherSupply ((prefix_append ..).mp hp).1).determined other

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteStop.lean
section

/-! # Exact physical outcomes of a stopped processor instruction loop

The clock guard preserves the bank on a live handoff or an accepted halt. An
admitted but out-of-range read interval stops at the range check's rejecting
label before any old-word guess. These failures remain distinguishable from
a valid chunk of signed weight zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices
open BurstRAM (Word wordBits)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- A genuine local close, or an invalid halt outside all local close labels. -/
def Outcome (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (pc : Fin p) (label : Loop.Label P Q m g) : Verdict → Prop
  | .accepted => label = .close sg none
  | .handoff => label = .close sg (some pc)
  | .reject => Loop.code P lib label = .halt false ∧ ∀ z live, label ≠ .close z live

private theorem noncallback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (ex : TeamLocalClock.Loop.Exit p r a) (q : Loop.Label P Q m g)
    (guard : exit P pub s c = ex) (terminal : ∀ out, ex ≠ .callback out)
    (row : Loop.code P lib (.clock sg (.exit ex)) = .goto q) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) :
    ∃ n ≤ Work.closeBudget w, StackRuns (replay (Loop.code P lib)) n
      (.clock sg (.enter s.pc),suffix) base (q,suffix) base := by
  obtain ⟨t,ht,run⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock suffix
  change StackRuns (replay (Loop.code P lib)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix) (installStacks Port.clock base (outputBank P pub s c)) at run
  rw [guard, noncallback_bank P pub s c (fun o => guard ▸ terminal o),
    installStacks_eq (fun _ _ he => Port.clock.inj he) base _ (congrFun clock)] at run
  have go : StackRuns (replay (Loop.code P lib)) 1 (.clock sg (.exit ex),suffix) base (q,suffix) base :=
    replay_segment (.cons (.goto row) (.nil ..)) suffix
  exact ⟨t+1,by unfold Work.closeBudget; omega,run.trans go⟩

private theorem invalid_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (bank : BurstRAM.PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bad : Invalid bank out) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g)))
    (ready : Work.Ready hw H rs base) (clock : base ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (suffix : List Bool) :
    ∃ t q b, t ≤ 1+TeamBurstCallback.rejectCost w ∧
      StackRuns (replay (Loop.code P lib)) t (.clock sg (.exit (.callback out)),suffix) base (q,suffix) b ∧
      Outcome P lib sg pc q .reject := by
  cases bad with
  | nativeReject | nativeReturn =>
    exact ⟨1,.reject,base,Nat.le_add_right ..,.cons (.goto rfl) (.nil ..),rfl,fun _ _ => by simp⟩
  | badAddress j addr len next overflow =>
    obtain ⟨t,ht,b,run,halt⟩ := Work.reject_burst_label P lib sg j addr len next ready
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr)))
      (congrFun clock (.isa (.reg len))) (congrFun clock .stamp) (congrFun clock .maxBurst)
      (fun h => Nat.not_le_of_lt overflow h.2) suffix
    exact ⟨t,_,b,ht,run,halt,fun _ _ => by simp⟩

/-- Every stopping case of the source loop has its exact physical path on the unchanged
remaining choice stream. Successful terminal cases leave all machine data intact. -/
theorem stop_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (v : Verdict) (halt : Run P pub lib fuel s c supply [] s c v)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base) :
    ∃ t q b, t ≤ Work.closeBudget w ∧
      StackRuns (replay (Loop.code P lib)) t (.clock sg (.enter s.pc),suffix) base (q,suffix) b ∧
      Outcome P lib sg s.pc q v ∧ (v ≠ .reject → b = base) := by
  cases halt with
  | accept h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ (.close sg none) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,rfl,fun _ => rfl⟩
  | handoff h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ (.close sg (some s.pc)) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,rfl,fun _ => rfl⟩
  | rejectGuard h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ .reject h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,⟨rfl,fun _ _ => by simp⟩,fun _ => rfl⟩
  | rejectCallback admit _ reason =>
    let win := c.charge (opcodeBurst P s).val
    let cb := win.callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
    let mid := installStacks Port.clock base cb
    obtain ⟨t,ht,guard⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock suffix
    change StackRuns (replay (Loop.code P lib)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix) (installStacks Port.clock base (outputBank P pub s c)) at guard
    rw [admit, callback_bank P pub s c _ admit] at guard
    have hb : mid ∘ Port.clock = cb := funext fun j => installStacks_at (fun _ _ he => Port.clock.inj he) ..
    obtain ⟨u,q,b,hu,run,failed⟩ := invalid_run P lib sg s.pc _ _ reason win c.first pub rs mid (ready.installClock cb) hb suffix
    exact ⟨t+u,q,b,by unfold Work.closeBudget; omega,guard.trans run,failed,fun h => (h rfl).elim⟩

/-- Every complete source execution, including any rejected one, consumes its precise
choice spelling in the actual site loop. A successful closure retains the full record
and clock output for the physical outgoing frame and sorting tests. -/
theorem Run.replay (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {supply : Supply} {es : List (Event w)} {v : Verdict} (run : Run P pub lib fuel s c supply es last fin v)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t q b, t ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w ∧
      StackRuns (TeamPrivateFragment.replay (Loop.code P lib)) t (.clock sg (.enter s.pc),chunkBits es++suffix) base (q,suffix) b ∧
      Outcome P lib (chunkSign sg es) last.pc q v ∧ (v ≠ .reject →
        Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last) := by
  have ch := run.chunk
  obtain ⟨n,mid,hn,body,hwork,hclock,_⟩ := ch.run P lib fuel pub sg rs base suffix safe clock ready space
  obtain ⟨t,q,b,ht,stop,ok,steady⟩ := stop_run P pub lib fuel last fin _ v run.stopped (chunkSign sg es)
    _ mid suffix (ch.clock safe).2.2.1 hclock hwork
  exact ⟨n+t,q,b,Nat.add_le_add hn ht,body.trans stop,ok,fun h => steady h ▸ ⟨hwork,hclock⟩⟩

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteInverse.lean
section

/-! # Exact correspondence between local RAM chunks and physical close witnesses

The physical choice string may have arbitrary length and the recorded weight
may be zero. A genuine close uniquely determines the native event sequence,
architectural state, clock, sign and continuation PC. A range failure has a
different terminal label even when its coefficient is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- The final local control either accepts or refuses the next whole instruction,
sending the unmodified live PC in the latter case. -/
def Closed (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (live : Option (Fin p)) : Prop :=
  (live = none ∧ exit P pub s c = .accepted) ∨
    (live = some s.pc ∧ exit P pub s c = .handoff s.pc)

private theorem terminal_accept {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : Fin a → Macro Q Γ m g} {fuel : ℕ} {s : TeamOpcode.State w p r} {c : Window w} {u : Supply}
    (h : Run P pub lib fuel s c u [] s c .accepted) : exit P pub s c = .accepted := by
  cases h; assumption

private theorem terminal_handoff {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : Fin a → Macro Q Γ m g} {fuel : ℕ} {s : TeamOpcode.State w p r} {c : Window w} {u : Supply}
    (h : Run P pub lib fuel s c u [] s c .handoff) : exit P pub s c = .handoff s.pc := by
  cases h; assumption

private theorem halts_of_outcome (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    {sg pc q v} (h : Outcome P lib sg pc q v) : ∃ b, Loop.code P lib q = .halt b := by
  cases v with
  | accepted | handoff => subst_vars; exact ⟨_,rfl⟩
  | reject => exact ⟨false,h.1⟩

/-- A stopped physical close determines the native chunk it executed, with identical
consumed bits, exact chronological records and the physically carried final clock.
No validity assumption on the proposed branch bits is needed. -/
theorem close_sound (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w) (rs : List (WordRecord (w+1)))
    (base : Stacks (Port r k (m*g))) (sg : Option Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) (bound : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (bits : List Bool) (weight : Option Bool) (live : Option (Fin p)) {n b}
    (actual : StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),bits) base (.close weight live,[]) b) :
    ∃ es last fin, Chunk (P.fetch pub (macros lib fuel)) s c es last fin ∧
      bits = chunkBits es ∧ weight = chunkSign sg es ∧ Closed P pub last fin live ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last ∧
      n ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w := by
  let u := extend bits
  obtain ⟨es,last,fin,v,run⟩ := exists_run P pub lib fuel s c u safe bound
  obtain ⟨t,q,b',ht,model,out,good⟩ := run.replay P pub lib fuel sg rs base [] safe clock work space
  rw [List.append_nil] at model
  obtain ⟨acc,halt⟩ := halts_of_outcome P lib out
  obtain ⟨eq,time,label,bank⟩ := TeamSiteWitness.prefix_unique u (x := bits) (y := chunkBits es)
    (prefix_extend bits) run.prefix actual model (h₁ := rfl) halt
  subst q b' t
  have success : v ≠ .reject := by intro hv; subst v; exact out.2 weight live rfl
  obtain ⟨wr,cr⟩ := good success
  refine ⟨es,last,fin,run.chunk,eq,?_,?_,wr,cr,ht⟩
  · cases v with
    | accepted | handoff => exact (Loop.Label.close.inj out).1
    | reject => contradiction
  · cases v with
    | accepted => exact Or.inl ⟨(Loop.Label.close.inj out).2,terminal_accept run.stopped⟩
    | handoff => exact Or.inr ⟨(Loop.Label.close.inj out).2,terminal_handoff run.stopped⟩
    | reject => contradiction

/-- Conversely every complete guarded native chunk has its own exact physical close
witness at the specified weight, including a valid weight-zero chunk. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) (live : Option (Fin p))
    (closed : Closed P pub last fin live) (sg : Option Bool) (rs : List (WordRecord (w+1)))
    (base : Stacks (Port r k (m*g))) (suffix : List Bool) (safe : c.Safe)
    (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n b, n ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),chunkBits es++suffix) base
        (.close (chunkSign sg es) live,suffix) b ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last := by
  let u := extend (chunkBits es)
  have hp : Prefix u (chunkBits es) := prefix_extend _
  rcases closed with ⟨rfl,endGuard⟩ | ⟨rfl,endGuard⟩
  · have run := of_chunk chunk hp (Run.accept endGuard)
    obtain ⟨t,q,b,ht,body,outcome,good⟩ := run.replay P pub lib fuel sg rs base suffix safe clock work space
    rw [show q = .close (chunkSign sg es) none from outcome] at body
    exact ⟨t,b,ht,body,good (by decide)⟩
  · have run := of_chunk chunk hp (Run.handoff endGuard)
    obtain ⟨t,q,b,ht,body,outcome,good⟩ := run.replay P pub lib fuel sg rs base suffix safe clock work space
    rw [show q = .close (chunkSign sg es) (some last.pc) from outcome] at body
    exact ⟨t,b,ht,body,good (by decide)⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedSupply.lean
section

/-! # Chronological branch supplies for a trusted-clock native site

For a fixed budget the native remaining marks can be recorded in a finite control.
This description is used for the RAM transcript alone. The physical program has
a fixed control and represents those marks on its initialized clock tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedSupply

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment
open TeamPrivateValue TeamPrivateTimeout TeamPrivateCall TeamSiteChoices

variable {Q Γ : Type} {m g w : ℕ}

/-- Store the decremented finite counter in the successor control while keeping
every write and tape motion of the native command. -/
def step {N : ℕ} (left : Fin (N+1)) (c : TapeCommand Q Γ m) : TapeCommand (Fin (N+1) × Q) Γ m :=
  ⟨(⟨left.val-1,(Nat.sub_le ..).trans_lt left.isLt⟩,c.next),c.write,c.direction⟩

/-- The auxiliary finite-control table inspects the original halt before it tests
for an exhausted clock. -/
def table (N : ℕ) (P : TapeTable Q Γ m) : TapeTable (Fin (N+1) × Q) Γ m := fun st heads =>
  match P st.2 heads with
  | .halt a s => .halt a s
  | .one c => if st.1.val = 0 then .halt false false else .one (step st.1 c)
  | .two l r => if st.1.val = 0 then .halt false false else .two (step st.1 l) (step st.1 r)

/-- Reindex a natural counter bounded by the initial budget. -/
private abbrev count {N : ℕ} (n : ℕ) (h : n ≤ N) : Fin (N+1) := ⟨n,Nat.lt_succ_of_le h⟩

private theorem step_apply {N : ℕ} (left : Fin (N+1)) (c : TapeCommand Q Γ m) (blank : Γ)
    (ts : Fin m → SymbolTape Γ) : (step left c).apply blank ts = c.apply blank ts := rfl

private theorem stop_at (N : ℕ) (P : TapeTable Q Γ m) (blank : Γ) (n : ℕ) (h : n ≤ N)
    (q : Q) (ts : Fin m → SymbolTape Γ) : TapeStops (table N P) blank (n+1) (count n h,q) ts := by
  induction n generalizing q ts with
  | zero => cases e : P q (fun i => (ts i).head) <;> simp [TapeStops,table,e]
  | succ n ih =>
    rw [TapeStops]
    cases e : P q (fun i => (ts i).head) with
    | halt a s => simp [table,e]
    | one c =>
      simp only [table,e,count, Nat.succ_ne_zero,↓reduceIte,step_apply]
      exact ih (by omega) c.next (c.apply blank ts)
    | two l r =>
      simp only [table,e,count, Nat.succ_ne_zero,↓reduceIte,step_apply]
      exact ⟨ih (by omega) l.next (l.apply blank ts),ih (by omega) r.next (r.apply blank ts)⟩

/-- The auxiliary table and the physical timed table return exactly the same
three-valued result on every bit spelling, also at malformed bursts and timeout. -/
theorem symbol_eval (N : ℕ) (P : TapeTable Q Γ m) (blank mark : Γ) (hm : blank ≠ mark)
    (n : ℕ) (h : n ≤ N) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    symbolEval (table N P) blank (n+1) (count n h,q) ts bits =
      symbolEval (TeamPrivateTimeout.table blank mark P) blank (n+1) q
        (timedTapes blank mark left n ts) bits := by
  have heads (u : ℕ) (left' : List Γ) (zs : Fin m → SymbolTape Γ) :
      (fun i : Fin m => (timedTapes blank mark left' u zs i.succ).head) = fun i => (zs i).head :=
    funext fun i => by simp [timedTapes]
  induction n generalizing q left ts bits with
  | zero =>
    cases e : P q (fun i => (ts i).head) <;>
      simp only [symbolEval,table,TeamPrivateTimeout.table,e,↓reduceIte,
        timedTapes,Fin.cons_zero,Fin.cons_succ,meter,hm]
  | succ n ih =>
    have head : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,TeamPrivateTimeout.table,heads,head,↓reduceIte]
    cases e : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [count,Nat.succ_ne_zero,↓reduceIte,step_apply,TeamPrivateTimeout.command_apply]
      exact ih (by omega) c.next (blank::left) (c.apply blank ts) bits
    | two l r =>
      cases bits with
      | nil => simp [count]
      | cons b tail =>
        cases b <;> simp only [count,Nat.succ_ne_zero,↓reduceIte,step_apply,
          Bool.false_eq_true,TeamPrivateTimeout.command_apply]
        · exact ih (by omega) l.next (blank::left) (l.apply blank ts) tail
        · exact ih (by omega) r.next (blank::left) (r.apply blank ts) tail

/-- Finite-control description used to obtain chronological event lists at a fixed
length. Its code is independent of the choices and RAM contents. -/
def shadow (N : ℕ) (M : TeamSite.Macro Q Γ m g) : TeamSite.Macro (Fin (N+1) × Q) Γ m g where
  alphabet := M.alphabet
  digit := M.digit
  inputTape := M.inputTape
  table := table N M.table
  start := (count N le_rfl,M.start)

/-- Every possible private input and branch obeys the charged clock of the
auxiliary native description, including all malformed strings. -/
theorem shadow_bounded (N : ℕ) (M : TeamSite.Macro Q Γ m g) (vs : List (Word w)) :
    (shadow N M).bounded (N+1) vs :=
  stop_at N M.table M.alphabet.blank N le_rfl M.start _

/-- Replace the finite-control branch evaluator by the genuine independently
initialized timed macro on exactly the same consecutive words and choice bits. -/
theorem shadow_eval (N : ℕ) (M : TeamSite.Macro Q Γ m g) (mark : Γ)
    (hm : M.alphabet.blank ≠ mark) (vs : List (Word w)) (bits : List Bool) :
    (shadow N M).eval (N+1) vs bits = M.timedEval mark N vs bits := by
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  have raw := symbolEval_tracks M.alphabet (table N M.table) (N+1) (count N le_rfl,M.start) ts bits
  have timed := symbolEval_tracks M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table)
    (N+1) M.start (M.timedSymbols mark N vs) bits
  have eq := raw.trans ((symbol_eval N M.table M.alphabet.blank mark hm N le_rfl M.start [] ts bits).trans timed.symm)
  simpa only [Macro.eval,Macro.timedEval,Macro.timedInitial,Macro.timedTable,Macro.initial,
    shadow,ts,Option.map_map,Function.comp_def] using congrArg (Option.map sign) eq

/-- The RAM instruction semantics agree at every control state and every path
spelling. This transfers native supply witnesses without changing the events. -/
theorem macros_eq {a : ℕ} (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ) :
    TeamSiteEvents.macros (w:=w) (fun j => shadow N (lib j)) (N+1) =
      fun j => (lib j).timedEval (mark j) N := by
  funext j vs bs
  exact shadow_eval N (lib j) (mark j) (hm j) vs bs

/-- Every infinite supply produces a genuine bounded chronological history for
the actual timed RAM. It returns its exact finite choice prefix and final guard
witness, including the reason for a failed range check. -/
theorem exists_history {p r k a : ℕ} (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ)
    (s : TeamOpcode.State w p r) (c : Window w) (u : Supply) (safe : c.Safe) :
    ∃ es z fin v, Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin ∧
      TeamSiteEvents.Prefix u (chunkBits es) ∧
      SupplyRun.Run P pub (fun j => shadow N (lib j)) (N+1) z fin
        (drop u (chunkBits es).length) [] z fin v := by
  obtain ⟨es,z,fin,v,h⟩ := SupplyRun.exists_run P pub (fun j => shadow N (lib j)) (N+1)
    s c u safe (fun j vs _ => shadow_bounded N (lib j) vs)
  exact ⟨es,z,fin,v,macros_eq lib mark hm N ▸ h.chunk,h.prefix,h.stopped⟩

end TeamSite.TimedSupply

end BorderVNP
end Computability
end OAI

end

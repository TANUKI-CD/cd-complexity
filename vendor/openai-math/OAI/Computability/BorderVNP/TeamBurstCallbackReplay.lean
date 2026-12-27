-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ResidueJetChange
import OAI.Computability.BorderVNP.TeamGuard
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.TeamLocalClockStartupLayout
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.VPVNP.EvaluatorRadixDivision
import OAI.Computability.VPVNP.StructuredStackCount

-- OAI/Computability/BorderVNP/TeamSitePorts.lean
section

/-! # Physical ports shared by one processor's instruction loop

Every memory callback and every private burst appends to the same physical record
buffer. Private calls receive the burst reader's own input stack. Ordinary loads,
stores and calls use the timestamp supplied by the real clock guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM

variable {r k m g d : ℕ}

/-- Persistent registers, the shared record emitter, and disjoint private scratch. -/
inductive Port (r k d : ℕ) where
  | clock (p : TeamLocalClock.Port r k)
  | burst (p : TeamBurstProbeStep.Port)
  | guard (p : TeamBurstGuard.Port)
  | high | privateTemp
  | track (p : TeamPrivateTape.Port d)
  deriving DecidableEq, Fintype

/-- The emitter used by ordinary and consecutive memory probes. -/
abbrev probe (p : TeamProbeEmit.Port) : Port r k d := .burst (.probe p)

/-- The adaptive RAM's word-register bank, shared with the clocked dispatcher. -/
abbrev isa (p : ISA.Port r k) : Port r k d := .clock (.isa p)

/-- Wire a load or store to the actual registers, cumulative timestamp and record buffer. -/
def memory : TeamMemoryCallback.Port r k → Port r k d
  | .inl p => isa p
  | .inr (.inl p) => probe p
  | .inr (.inr false) => .clock .stamp
  | .inr (.inr true) => .clock .copyScratch

/-- The ordinary callback's distinct named ports have distinct physical locations. -/
theorem memory_injective : Function.Injective (memory (r := r) (k := k) (d := d)) := by
  rintro (p | p | b) (q | q | c) h <;>
    first | cases b <;> cases c <;> simp_all [memory] | cases b <;> simp_all [memory] |
      cases c <;> simp_all [memory] | simp_all [memory]

/-- The native private input is the bit string physically assembled by the burst.
The tape workspaces and the loader's reversal scratch are inaccessible to ordinary RAM opcodes. -/
def privateTape : TeamPrivateInput.NativePort m g → Port r k (m*g)
  | .inl false => .burst .privateInput
  | .inl true => .privateTemp
  | .inr p => .track p

/-- The loader and native machine use pairwise distinct physical ports. -/
theorem privateTape_injective : Function.Injective (privateTape (r := r) (k := k) (m := m) (g := g)) := by
  rintro (b | p) (c | q) h <;>
    first | cases b <;> cases c <;> simp_all [privateTape] | cases b <;> simp_all [privateTape] |
      cases c <;> simp_all [privateTape] | simp_all [privateTape]

/-- Lift the actual prepared-register and countdown execution into the shared site bank.
It leaves the probe buffer and all private data exactly as it found them. -/
theorem clock_step {w p m : ℕ} (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (block left elapsed max : Word w)
    (safe : elapsed.val+left.val < 2^w) (base : Stacks (Port r k d))
    (hc : base ∘ Port.clock = TeamLocalClock.bank pub s block left elapsed max) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (fun q => (TeamLocalClock.Loop.rows P q).rename Port.clock id) n
      (.enter s.pc) base (.exit x.1) (installStacks Port.clock base x.2) := by
  intro x
  obtain ⟨n, hn, h⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  refine ⟨n, hn, ?_⟩
  have lift := h.lift Port.clock (fun _ _ he => Port.clock.inj he) id base
    (target := fun q => (TeamLocalClock.Loop.rows P q).rename Port.clock id) (fun _ _ => rfl)
  have he := installStacks_eq (fun _ _ he => Port.clock.inj he) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  simpa only [id_eq, he] using lift

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSitePrivate.lean
section

/-! # Private macro execution inside the signed processor

The same finite alphabet, entry, input tape and native transition table determine
the RAM's private evaluator and its physical bit-stack code. A private halt returns
one of the three signed weights after clearing every private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {m g w r k : ℕ}

/-- A fixed native private subroutine. Its architecture and code are independent
of the input length, the processor count and the clock. -/
structure Macro (Q Γ : Type) (m g : ℕ) where
  /-- Encoding of symbols on synchronized bit tracks. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each input bit. -/
  digit : Bool → Γ
  /-- Tape receiving the consecutive RAM words. -/
  inputTape : Fin m
  /-- Native program with deterministic transitions, private guesses and signed halts. -/
  table : TapeTable Q Γ m
  /-- Initial control state. -/
  start : Q

/-- Private initial tapes built from the actual values read by the burst. -/
def Macro.initial (M : Macro Q Γ m g) (vs : List (Word w)) : Fin (m*g) → Track :=
  tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- The native evaluator used in the outer RAM's instruction semantics. -/
noncomputable def Macro.eval (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool) :
    Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) bits).map
    (fun z => TeamPrivateCall.sign z.1)

/-- A signed RAM result uses exactly the bits on a bounded native path. -/
theorem Macro.eval_iff (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool)
    (result : TeamRAM.Sign) :
    M.eval fuel vs bits = some result ↔
      ∃ n < fuel, ∃ out u, Run (trackTable M.alphabet M.table) n M.start (M.initial vs) bits out u ∧
        TeamPrivateCall.sign out = result := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hn, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,hf,run⟩ := TeamPrivateCall.evaluate_spec hn
    exact ⟨n,hf,out,u,run,hs⟩
  · rintro ⟨n, hf, out, u, run, h⟩
    simp [Macro.eval, TeamPrivateCall.evaluate_of_run run hf, h]

/-- The actual private machine reaches a native halt on every branch within the
given number of native clock checks. -/
def Macro.bounded (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) : Prop :=
  TeamPrivateValue.TapeStops M.table M.alphabet.blank fuel M.start
    (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- All possible private prefixes come from the native program even when its
fresh branch supply is chosen after all RAM probe guesses. -/
theorem Macro.prefix_run (M : Macro Q Γ m g) {fuel : ℕ} (vs : List (Word w))
    (bound : M.bounded fuel vs) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < fuel ∧ ∃ out u, Run (trackTable M.alphabet M.table) n M.start
      (M.initial vs) (takeBits s a) out u ∧ M.eval fuel vs (takeBits s a) = some (TeamPrivateCall.sign out) := by
  obtain ⟨a,n,ha,hn,out,u,run⟩ := private_prefix (P := trackTable M.alphabet M.table)
    ((TeamPrivateValue.track_stops_iff _ _ _ _ _).2 bound) s
  exact ⟨a,n,ha,hn,out,u,run,(M.eval_iff ..).2 ⟨n,hn,out,u,run,rfl⟩⟩

/-- Native macro compiler wired directly to the site burst input and its private scratch. -/
noncomputable def Macro.rows (M : Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (TeamPrivateCompiler.Control Q m g) :=
  fun q => (TeamPrivateCompiler.code M.alphabet M.digit M.inputTape M.table M.start q).rename privateTape id

/-- Replaying the real call in the site bank consumes exactly its own native choices.
Only the private workspace is erased, so the outer program and the already emitted
probe records survive the return. -/
theorem Macro.run (M : Macro Q Γ m g) (vs : List (Word w)) {n choices out u}
    (h : Run (trackTable M.alphabet M.table) n M.start (M.initial vs) choices out u)
    (rest : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ privateTape = TeamPrivateInput.initial (TeamPrivateCall.inputBits vs)) :
    ∃ t ≤ (2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+5,
      StackRuns (replay M.rows) t (.load .start, choices++rest) base (.result out,rest)
        (installStacks privateTape base (fun _ => [])) := by
  let bs := TeamPrivateCall.inputBits vs
  have src := TeamPrivateCompiler.run_input M.alphabet M.digit M.inputTape M.table M.start bs h rest
  have time := TeamPrivateCompiler.run_input_cost_le M.alphabet M.digit M.inputTape M.table M.start bs h
  have lift := TeamLink.replay_lift src M.rows privateTape privateTape_injective id base (fun _ _ => rfl)
  have he := installStacks_eq privateTape_injective base (TeamPrivateInput.initial bs) (congrFun ready)
  rw [show bs.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at time
  exact ⟨_,time, by simpa only [id_eq, he] using lift⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedMacro.lean
section

/-! # Timed private macro calls on the physically gathered RAM words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP.RAMTape VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices
open TeamPrivateTimeout TeamPrivateCall

variable {Q Γ : Type} {m g w : ℕ} (M : TeamSite.Macro Q Γ m g) (mark : Γ)

/-- The true symbol tapes loaded from the burst, extended by the independently
prepared unary meter on tape zero. -/
def timedSymbols (n : ℕ) (vs : List (Word w)) :=
  timedTapes M.alphabet.blank mark [] n
    (input M.alphabet.blank M.digit M.inputTape (inputBits vs))

/-- The private tracks after data loading and trusted timer installation. -/
noncomputable def timedInitial (n : ℕ) (vs : List (Word w)) :=
  tracks M.alphabet (M.timedSymbols mark n vs)

/-- The transition table in the actual native bit-track control. -/
noncomputable def timedTable :=
  trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table)

/-- Signed result of the native timed call, with the exact private path bits. -/
noncomputable def timedEval (n : ℕ) (vs : List (Word w)) (bits : List Bool) : Option TeamRAM.Sign :=
  (evaluate (M.timedTable mark) (n+1) M.start (M.timedInitial mark n vs) bits).map (fun z => sign z.1)

/-- Uniform clock for all bit tracks on every burst, even a malformed one. -/
theorem timedStops (hmark : M.alphabet.blank ≠ mark) (n : ℕ) (vs : List (Word w)) :
    TeamPrivateValue.Stops (M.timedTable mark) (n+1) M.start (M.timedInitial mark n vs) :=
  (TeamPrivateValue.track_stops_iff ..).2 (stops M.alphabet.blank mark M.table hmark n M.start [] _)

/-- On a bounded original call the timed code gives precisely the same result
for every string, including zero paths and surplus unused bits. -/
theorem timedEval_eq (n : ℕ) (vs : List (Word w)) (bits : List Bool)
    (bound : M.bounded (n+1) vs) : M.timedEval mark n vs bits = M.eval (n+1) vs bits := by
  have timed := symbolEval_tracks M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table) (n+1)
    M.start (M.timedSymbols mark n vs) bits
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  have raw := symbolEval_tracks M.alphabet M.table (n+1) M.start ts bits
  have eq := timed.trans ((symbolEval_at_stops M.alphabet.blank mark M.table n M.start [] ts bits bound).trans raw.symm)
  simpa only [Option.map_map,Function.comp_def,Macro.timedEval,Macro.eval,timedTable,timedInitial,
    Macro.initial,ts] using congrArg (Option.map sign) eq

/-- Every infinite branch supply yields a native prefix spelling by
the original transition table and the true per-call clock. The witness also
covers the zero path generated by an expired meter. -/
theorem timed_prefix_run (hmark : M.alphabet.blank ≠ mark) (n : ℕ) (vs : List (Word w)) (s : Supply) :
    ∃ a t, a ≤ t ∧ t < n+1 ∧ ∃ out u, Run (M.timedTable mark) t M.start (M.timedInitial mark n vs)
      (takeBits s a) out u ∧ M.timedEval mark n vs (takeBits s a) = some (sign out) := by
  obtain ⟨a,t,hat,ht,out,u,hr⟩ := private_prefix (M.timedStops mark hmark n vs) s
  refine ⟨a,t,hat,ht,out,u,hr,?_⟩
  simp [timedEval,evaluate_of_run hr ht]

end TeamSite.Macro

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedReplay.lean
section

/-! # Exact RAM path spellings for the fixed timed private table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP.BurstRAM TeamPrivateTape TeamPrivateCall TeamPrivateFragment TeamPrivateTimeout
variable {Q Γ : Type} {m g w : ℕ} (M : TeamSite.Macro Q Γ m g) (mark : Γ)

/-- Exact bounded physical paths witnessing all three return weights on an arbitrary burst. -/
theorem timedEval_iff (N : ℕ) (vs : List (Word w)) (bits : List Bool) (s : TeamRAM.Sign) :
    M.timedEval mark N vs bits = some s ↔ ∃ n ≤ N, ∃ out u,
      Run (M.timedTable mark) n M.start (M.timedInitial mark N vs) bits out u ∧ sign out = s := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hval, hout⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn, hr⟩ := evaluate_spec hval
    exact ⟨n,by omega,out,u,hr,hout⟩
  · rintro ⟨n,hn,out,u,hr,rfl⟩
    simp [timedEval,evaluate_of_run hr (Nat.lt_succ_of_le hn)]

private theorem sign_some_iff (z : Option (Option Bool)) (b : Bool) :
    z.map sign = some (sign (some b)) ↔ z.join = some b := by
  rcases z with _ | (_ | (_ | _)) <;> cases b <;> decide

/-- For each nonzero sign and every burst and choice string, the fixed timed program
recognizes exactly the original native paths with that sign. -/
theorem timedEval_signed (hmark : M.alphabet.blank ≠ mark) (N : ℕ) (vs : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) (hs : s ≠ .zero) :
    M.timedEval mark N vs bits = some s ↔ M.eval (N+1) vs bits = some s := by
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  let timed := symbolEval (TeamPrivateTimeout.table M.alphabet.blank mark M.table)
    M.alphabet.blank (N+1) M.start (M.timedSymbols mark N vs) bits
  let raw := symbolEval M.table M.alphabet.blank (N+1) M.start ts bits
  have ht : M.timedEval mark N vs bits = timed.map sign := by
    simpa only [timedEval,timedTable,timedInitial,timed,Option.map_map,Function.comp_def] using
      congrArg (Option.map sign) (symbolEval_tracks M.alphabet _ (N+1) M.start (M.timedSymbols mark N vs) bits)
  have hr : M.eval (N+1) vs bits = raw.map sign := by
    simpa only [Macro.eval,Macro.initial,raw,ts,Option.map_map,Function.comp_def] using
      congrArg (Option.map sign) (symbolEval_tracks M.alphabet M.table (N+1) M.start ts bits)
  have he : timed.join = raw.join := symbolEval_signed M.alphabet.blank mark M.table hmark N M.start [] ts bits
  obtain ⟨b, rfl⟩ : ∃ b, s = sign (some b) := by
    cases s with
    | plus => exact ⟨false,rfl⟩
    | minus => exact ⟨true,rfl⟩
    | zero => contradiction
  rw [ht,hr,sign_some_iff,sign_some_iff,he]

end TeamSite.Macro

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamBurstProbeControl.lean
section

/-! # Fixed control for the consecutive shared-memory reads of a private call

Each consumed length mark leads through one genuine width-bit guess and one timed pair
emission. The final empty pop restores the private input to forward byte order. The rows
are parameterized by physical port and control-label embeddings so the private call and
its signed continuation can be linked without introducing another nondeterministic step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM
open TeamBurstProbeStep (Port Ready next pair word)

/-- Emit the accumulated words in chronological order on the private input stack. -/
def finish : FiniteRoutine Port := EvaluatorRadixDivision.reverseOnto .privateReverse .privateInput

/-- Fixed states of the variable-length probe loop. -/
inductive LoopState
  | test
  | guess (q : TeamGuessWord.State)
  | emit (q : TeamBurstProbeStep.program.State)
  | finish (q : finish.State)
  deriving Fintype

noncomputable instance : DecidableEq LoopState := Classical.decEq _

/-- The guessing routine writes directly to the read's previous-word register. -/
def guessPorts : TeamGuessWord.Port → Port
  | .width => .width
  | .saved => .saved
  | .out => word .before

theorem guessPorts_injective : Function.Injective guessPorts := by decide

/-- The terminal guess state is the entry to the physical deterministic emission. -/
def guessLabel {R : Type*} (label : LoopState → R) : TeamGuessWord.State → R
  | .done => label (.emit TeamBurstProbeStep.program.body.entry)
  | q => label (.guess q)

/-- Embed the entire loop directly into the outer validator. The empty counter goes to
the private-input reversal; the two choices in each old-word bit remain distinct. -/
def rows {K R : Type} (ports : Port → K) (label : LoopState → R) (resume : R) :
    LoopState → StackOp K R
  | .test => .pop (ports .marks) fun b => b.elim (label (.finish finish.body.entry))
      (fun _ => guessLabel label .scan)
  | .guess q => (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label)
  | .emit q => (TeamBurstProbeStep.program.body.code q).rename ports (Option.elim · (label .test) (label ∘ LoopState.emit))
  | .finish q => (finish.body.code q).rename ports (Option.elim · resume (label ∘ LoopState.finish))

variable {K R : Type}

/-- Correct links from the guesser's nonterminal states. -/
theorem guessRows (target : StackCode K R) (ports : Port → K) (label : LoopState → R)
    (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (q : TeamGuessWord.State) (hq : q ≠ .done) :
    target (guessLabel label q) = (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label) := by
  cases q <;> first | exact (hq rfl).elim | exact hr _

variable [DecidableEq K]

private theorem linkedRun (r : FiniteRoutine Port) (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : r.State → R) (resume : R)
    (hr : ∀ q, target (label q) = (r.body.code q).rename ports (Option.elim · resume label))
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : r.Runs t s u) :
    StackRuns target t (label r.body.entry) (installStacks ports base s) resume (installStacks ports base u) := by
  apply run.lift ports hp (fun q => q.elim resume label) base
  rintro (_ | q) hn
  · contradiction
  · exact hr q

/-- Embedded deterministic emission returns to the next counter test. -/
theorem emitRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : TeamBurstProbeStep.program.Runs t s u) :
    StackRuns target t (label (.emit TeamBurstProbeStep.program.body.entry)) (installStacks ports base s)
      (label .test) (installStacks ports base u) :=
  linkedRun TeamBurstProbeStep.program target ports hp (label ∘ LoopState.emit) (label .test)
    (fun q => hr (.emit q)) base run

/-- Stack updates when a complete private argument is installed. -/
def finalized (s : Stacks Port) (rev : List Bool) : Stacks Port :=
  Function.update (Function.update s .privateReverse []) .privateInput rev.reverse

/-- Embedded chronological byte reversal delivers the private input and clears the temporary
reverse stack, including on a zero-length burst. -/
theorem finishRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (s : Stacks Port) (rev : List Bool)
    (hrev : s .privateReverse = rev) (hempty : s .privateInput = []) :
    StackRuns target (2*rev.length+1) (label (.finish finish.body.entry)) (installStacks ports base s)
      resume (installStacks ports base (finalized s rev)) := by
  apply linkedRun finish target ports hp (label ∘ LoopState.finish) resume (fun q => hr (.finish q)) base
  have h := EvaluatorRadixDivision.reverseOnto_runs (src := Port.privateReverse) (dst := .privateInput)
    (by decide) s (finalized s rev) (by simp [finalized]) (by simp [finalized, hrev, hempty])
    (fun k h₁ h₂ => by simp [finalized, h₁, h₂])
  simpa only [finish, hrev] using h

/-- Probe pairs emitted on a fixed chronological list of old-word choices. -/
def records {w : ℕ} (a tick : Word w) : List (Word w) → List (RAMSerialization.WordRecord (w+1))
  | [] => []
  | old :: xs => pair a tick old ++ records (next a) (next tick) xs

/-- Private byte stream in low-bit-first word order. -/
def bytes {w : ℕ} (vs : List (Word w)) : List Bool := vs.flatMap BurstRAM.wordBits

/-- Iterated modulo-word address or time counter. -/
def advance {w : ℕ} (k : ℕ) (a : Word w) : Word w :=
  Nat.rec a (fun _ b => next b) k

theorem advance_succ {w : ℕ} (k : ℕ) (a : Word w) : advance (k+1) a = advance k (next a) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg next ih

/-- A loop-ready bank, with an empty private input until the final reversal. -/
structure LoopReady {w : ℕ} (hw : 2 ≤ w+1) (H : ℕ) (a tick : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (rev : List Bool) (q : ℕ) (s : Stacks Port) : Prop where
  step : Ready hw H a tick rs rev s
  marks : s .marks = List.replicate q true
  width : s .width = List.replicate w true
  saved : s .saved = []
  input : s .privateInput = []

variable {w H q : ℕ} {hw : 2 ≤ w+1} {a tick : Word w}
    {rs : List (RAMSerialization.WordRecord (w+1))} {rev : List Bool} {s : Stacks Port}

/-- The deterministic removal of a length mark leaves the entire probe bank intact. -/
def afterPop (s : Stacks Port) (q : ℕ) : Stacks Port := Function.update s .marks (List.replicate q true)

omit [DecidableEq K] in
theorem LoopReady.pop (r : LoopReady hw H a tick rs rev (q+1) s) :
    LoopReady hw H a tick rs rev q (afterPop s q) :=
  ⟨⟨r.step.address,r.step.time,r.step.before,r.step.after,r.step.bytes,r.step.scratch,r.step.lifted,
      r.step.buffer,r.step.fields⟩, Function.update_self .., r.width, r.saved, r.input⟩

/-- The counter test consumes exactly one physical symbol and enters the word guess. -/
theorem consumeMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev (q+1) s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (guessLabel label .scan) (installStacks ports base (afterPop s q)) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_succ, List.head?_cons,
    List.tail_cons, Option.elim_some, installStacks_update hp] at h
  exact .cons h (.nil ..)

/-- The empty counter enters the final reversal without modifying any stack. -/
theorem emptyMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev 0 s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (label (.finish finish.body.entry)) (installStacks ports base s) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_zero, List.head?_nil,
    List.tail_nil, Option.elim_none, installStacks_update hp] at h
  have he : s .marks = [] := r.marks
  rw [← he, Function.update_eq_self] at h
  exact .cons h (.nil ..)

omit [DecidableEq K] in
/-- The embedded word guess begins in the supplied width template and empty old-word stack. -/
theorem guessInput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] []) = installStacks ports base s := by
  apply installStacks_eq (hp.comp guessPorts_injective)
  intro j
  cases j <;> simp [installStacks_at hp, guessPorts, TeamGuessWord.bank,
    r.width, r.saved, r.step.before]

/-- Each word guess changes only the old-word operand of the ambient bank. -/
theorem guessOutput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) (bits : List Bool) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] bits) =
    installStacks ports base (Function.update s (word .before) bits) := by
  have e : Function.update (TeamGuessWord.bank (List.replicate w true) [] []) .out bits =
      TeamGuessWord.bank (List.replicate w true) [] bits := by funext j; cases j <;> rfl
  rw [← e, ← installStacks_update (hp.comp guessPorts_injective), guessInput ports hp base r,
    ← installStacks_update hp]
  rfl

/-- Deterministically emit the just-guessed word and prepare the next iteration. -/
theorem afterGuess (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev q s) (old : Word w) (free : rs.length+2 ≤ 4*H) :
    ∃ n u, n ≤ 200*w+230 ∧
      StackRuns target n (guessLabel label .done) (installStacks ports base (Function.update s (word .before) (wordBits old)))
        (label .test) (installStacks ports base u) ∧
      LoopReady hw H (next a) (next tick) (rs++pair a tick old) ((wordBits old).reverse++rev) q u := by
  obtain ⟨n,u,hn,run,step,hm,hwidth,hs,hi⟩ := TeamBurstProbeStep.runs r.step old free
  exact ⟨n,u,hn,emitRun target ports hp label resume hr base run,
    step, hm.trans r.marks, hwidth.trans r.width, hs.trans r.saved, hi.trans r.input⟩

/-- The final reversal clears its scratch space and preserves the complete probe prefix. -/
theorem finalized_ready (r : LoopReady hw H a tick rs rev 0 s) :
    Ready hw H a tick rs [] (finalized s rev) :=
  ⟨r.step.address,r.step.time,r.step.before,r.step.after,rfl,r.step.scratch,r.step.lifted,
    r.step.buffer,r.step.fields⟩

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamBurstCallbackSetup.lean
section

/-! # Staging a private-call burst from architectural registers

The setup reads the chosen address and length registers without changing either one.
They may be the same register. It initializes the guesser's width template from the
timestamp, reuses the existing sorter buffer in place and passes the public cap directly
to the range guard. The previous burst cursor and other bounded scratch may be dirty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallbackSetup

open VPVNP BurstRAM RAMTape

variable {r w H : ℕ}

/-- Architectural sources, common emitter, entry guard and length decoder scratch. -/
inductive Port (r : ℕ)
  | reg (i : Fin r)
  | stamp | maxBurst
  | step (p : TeamBurstProbeStep.Port)
  | guard (p : TeamBurstGuard.Port)
  | high
  deriving DecidableEq, Fintype

private abbrev word (k : TeamProbeEmit.Operand) : Port r := .step (TeamBurstProbeStep.word k)

private abbrev tmp : Port r := .step (.probe .temp)

/-- The guard shares the probe address, the public cap, the countdown and private input. -/
def entryPorts : TeamBurstEntry.Port → Port r
  | .guard .address => word .address
  | .guard .cap => .maxBurst
  | .guard p => .guard p
  | .marks => .step .marks
  | .high => .high
  | .privateInput => .step .privateInput

/-- The entry submachine has distinct physical ports after mounting it in the callback. -/
theorem entryPorts_injective : Function.Injective (entryPorts (r := r)) := by
  intro i j h
  cases i <;> cases j <;> first
    | (rename_i p q; cases p <;> cases q <;> simp_all [entryPorts])
    | (rename_i p; cases p <;> simp_all [entryPorts])
    | simp_all [entryPorts]

/-- Exactly the reused stack locations erased before staging the burst. -/
def overwritten : List (Port r) :=
  [word .address, word .tick, word .before, word .after, tmp, .step .width, .step .saved,
   .step .marks, .step .privateReverse, .step .privateInput, .high, .guard .length,
   .guard .addressCopy, .guard .lengthCopy, .guard .capCopy, .guard .temp, .guard .flag]

/-- Physical precondition at a private-call opcode. Old word scratch may hold any word. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (addr len : Fin r) (a q tick cap : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (s : Stacks (Port r)) : Prop where
  /-- Current address register selected by the opcode. -/
  address : s (.reg addr) = wordBits a
  /-- Current length register selected by the opcode. -/
  length : s (.reg len) = wordBits q
  /-- First probe time supplied by the charging routine. -/
  time : s .stamp = wordBits tick
  /-- Public cap retained throughout the callback. -/
  capWord : s .maxBurst = wordBits cap
  /-- All discarded words and work stacks fit within the logical word width. -/
  short : ∀ i ∈ overwritten, (s i).length ≤ w
  /-- Widened emitter work registers from previous probes. -/
  lifted : ∀ i, (s (.step (.probe (.lifted i)))).length ≤ w+1
  /-- Already emitted physical slots in the sorter. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.step ∘ TeamBurstProbeStep.Port.probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reused physical record fields fit the sorter width. -/
  fields : ∀ j, (s (.step (.probe (.buffer (.field j))))).length ≤ w+1

/-- Precise post-setup bank, including the new guesses' width template. -/
def prepared (addr len : Fin r) (s : Stacks (Port r)) : Stacks (Port r)
  | .step (.probe (.operand .address)) => s (.reg addr)
  | .step (.probe (.operand .tick)) => s .stamp
  | .step (.probe (.operand _)) | .step (.probe .temp) => []
  | .step .width => List.replicate (s .stamp).length true
  | .step .saved | .step .marks | .step .privateReverse | .step .privateInput | .high => []
  | .guard .length => s (.reg len)
  | .guard .addressCopy | .guard .lengthCopy | .guard .capCopy | .guard .temp | .guard .flag => []
  | p => s p

/-- Fixed finite table for staging two source registers and the first timestamp. -/
def program (addr len : Fin r) : FiniteRoutine (Port r) :=
  ((((SliceArithmetic.CallClear.cleanup overwritten).followedBy
    (SuccessorFields.prependCopy (.reg addr) (word .address) tmp)).followedBy
    (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp)).followedBy
    (SuccessorFields.prependCopy .stamp (word .tick) tmp)).followedBy
    (WordCopy.mapWord tmp (.step .width) (fun _ => true) .stamp)

variable {hw : 2 ≤ w+1} {a q tick cap : Word w}
variable {rs : List (RAMSerialization.WordRecord (w+1))} {s : Stacks (Port r)}

/-- The physical setup cost is independent of the requested length and the public cap. -/
theorem runs (addr len : Fin r) (h : Ready hw H addr len a q tick cap rs s) :
    ∃ n ≤ 60*(w+1), (program addr len).Runs n s (prepared addr len s) := by
  let clean := SliceArithmetic.CallClear.erased overwritten s
  obtain ⟨t,ht,clear⟩ := SliceArithmetic.CallClear.cleanup_runs overwritten s w h.short
  let copy (i j : Port r) (u : Stacks (Port r)) := Function.update u j (u i)
  let x := copy (.reg addr) (word .address) clean
  let y := copy (.reg len) (.guard .length) x
  let z := copy .stamp (word .tick) y
  have c1 := SuccessorFields.prependCopy_runs (.reg addr) (word .address) tmp (by simp)
    (by simp) (by simp) clean (by rfl)
  have c2 := SuccessorFields.prependCopy_runs (.reg len) (.guard .length) tmp (by simp)
    (by simp) (by simp) x (by rfl)
  have c3 := SuccessorFields.prependCopy_runs (.stamp : Port r) (word .tick) tmp (by simp)
    (by simp) (by simp) y (by rfl)
  have c4 := WordCopy.mapWord_run tmp (.step .width) (fun _ => true)
    (src := (Port.stamp : Port r)) (by simp) (by simp) (by simp) z (by rfl)
  have c1' : (SuccessorFields.prependCopy (.reg addr) (word .address) tmp).Runs (5*w+2) clean x := by
    simpa only [show clean (word .address) = [] from rfl, List.append_nil,
      show (clean (.reg addr)).length = w from (congrArg List.length h.address).trans (length_wordBits a)] using c1
  have c2' : (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp).Runs (5*w+2) x y := by
    simpa only [show x (.guard .length) = [] from rfl, List.append_nil,
      show (x (.reg len)).length = w from (congrArg List.length h.length).trans (length_wordBits q)] using c2
  have c3' : (SuccessorFields.prependCopy .stamp (word .tick) tmp).Runs (5*w+2) y z := by
    simpa only [show y (word .tick) = [] from rfl, List.append_nil,
      show (y .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] using c3
  have eq : Function.update z (.step .width) (List.replicate (z .stamp).length true) =
      prepared addr len s := by
    funext i
    cases i with
    | reg | stamp | maxBurst | high => rfl
    | guard k => cases k <;> rfl
    | step k =>
      cases k with
      | probe p =>
        cases p with
        | operand i => cases i <;> rfl
        | lifted | buffer | temp => rfl
      | _ => rfl
  rw [List.map_const', List.reverse_replicate, show z (.step .width) = [] from rfl,
    List.append_nil, eq, show (z .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] at c4
  change t ≤ 17*(w+1)+1 at ht
  exact ⟨_, by omega, (((clear.followedBy c1').followedBy c2').followedBy c3').followedBy c4⟩

/-- The finite entry guard sees the same address as the burst probe and a clean countdown. -/
theorem entry_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstEntry.Ready a q cap (prepared addr len s ∘ entryPorts) :=
  ⟨⟨h.address,h.length,h.capWord,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

/-- Before the entry table installs the countdown, the loop is ready with zero markers. -/
theorem loop_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] 0 (prepared addr len s ∘ Port.step) :=
  ⟨⟨h.address,h.time,rfl,rfl,rfl,rfl,h.lifted,h.buffer,h.fields⟩,rfl,
    by change List.replicate (s .stamp).length true = _; rw [h.time, length_wordBits],rfl,rfl⟩

end TeamBurstCallbackSetup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamBurstCallback.lean
section

/-! # Installing the guarded variable-length burst callback

A single finite control starts with the four live RAM operands, prepares the sorter and
guess scratch, checks the address-space and cap inequalities, and enters the physical
consecutive-probe loop. A failed check reaches a literal rejecting halt before any
choice is made. All links preserve the caller's unaddressed stacks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamBurstCallbackSetup (Port Ready)

/-- Labels of the physical setup, range check and probe loop. The selected source registers
are fixed by the RAM instruction's two literal register indices. -/
inductive State {r : ℕ} (addr len : Fin r)
  | setup (z : (TeamBurstCallbackSetup.program addr len).State)
  | entry (z : TeamBurstEntry.program.State)
  | loop (z : TeamBurstProbe.LoopState)
  deriving Fintype

/-- Initial setup control of a fixed burst instruction. -/
def start {r : ℕ} (addr len : Fin r) : State addr len :=
  .setup (TeamBurstCallbackSetup.program addr len).body.entry

/-- Install all callback rows. A normal setup return enters the guard, a normal guard
return enters the loop, and the loop finishes at the supplied private-machine entry. -/
def rows {r : ℕ} {K R : Type} (addr len : Fin r) (ports : Port r → K)
    (label : State addr len → R) (resume : R) : State addr len → StackOp K R
  | .setup z => ((TeamBurstCallbackSetup.program addr len).body.code z).rename ports
      (Option.elim · (label (.entry TeamBurstEntry.program.body.entry)) (label ∘ State.setup))
  | .entry z => (TeamBurstEntry.program.body.code z).rename (ports ∘ TeamBurstCallbackSetup.entryPorts)
      (Option.elim · (label (.loop .test)) (label ∘ State.entry))
  | .loop z => TeamBurstProbe.rows (ports ∘ Port.step) (label ∘ State.loop) resume z

/-- Caller bank at the first loop test, with the fresh private input and the unary countdown. -/
def initialized {r : ℕ} (addr len : Fin r) (s : Stacks (Port r)) (q : ℕ) : Stacks (Port r) :=
  Function.update (TeamBurstCallbackSetup.prepared addr len s) (.step .marks) (List.replicate q true)

/-- Uniform cost bound for a successful deterministic prefix. -/
def entryCost (w q : ℕ) : ℕ := 60*(w+1) + (7*q+29*w+13)

/-- The last instruction counted in this bound reaches the rejecting halt label. -/
def rejectCost (w : ℕ) : ℕ := 60*(w+1) + (18*w+9)

/-- Reinsert a complete probe bank, retaining the caller's registers and guard scratch. -/
def withStep {r : ℕ} (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) : Stacks (Port r)
  | .step j => u j
  | j => s j

/-- Framing a probe run in its callback and then in an enclosing machine agrees with
framing it directly in the enclosing machine. -/
theorem mount_step {r : ℕ} {K : Type} (ports : Port r → K) (hp : Function.Injective ports)
    (base : Stacks K) (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) :
    installStacks (ports ∘ Port.step) (installStacks ports base s) u =
      installStacks ports base (withStep s u) := by
  apply installStacks_frame (hp.comp (fun _ _ h => Port.step.inj h))
  · intro j
    exact installStacks_at hp base (withStep s u) (.step j)
  · intro k hk
    by_cases h : ∃ j, ports j = k
    · obtain ⟨j,rfl⟩ := h
      rw [installStacks_at hp, installStacks_at hp]
      cases j with
      | step j => exact (hk j rfl).elim
      | _ => rfl
    · rw [installStacks_outside _ _ (not_exists.mp h), installStacks_outside _ _ (not_exists.mp h)]

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}

/-- The setup and guard leave exactly the ready bank required by the installed loop. -/
theorem ready_loop (ready : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] q.val ((initialized addr len s q.val) ∘ Port.step) := by
  have first := TeamBurstCallbackSetup.loop_ready ready
  refine ⟨⟨first.step.address, first.step.time, first.step.before, first.step.after, first.step.bytes,
    first.step.scratch, ?_, ?_, ?_⟩, ?_, first.width, first.saved, first.input⟩
  · exact first.step.lifted
  · exact first.step.buffer
  · exact first.step.fields
  · simp [initialized, Function.comp_apply]

variable {K R : Type} [DecidableEq K]

omit [DecidableEq K] in
/-- A guard bank is the restriction of the full callback bank to the guard's physical ports. -/
private theorem mount_eq (ports : Port r → K) (hp : Function.Injective ports) (base : Stacks K)
    (u : Stacks (Port r)) :
    installStacks (ports ∘ TeamBurstCallbackSetup.entryPorts) (installStacks ports base u)
      (u ∘ TeamBurstCallbackSetup.entryPorts) = installStacks ports base u :=
  installStacks_eq (hp.comp TeamBurstCallbackSetup.entryPorts_injective) _ _ fun _ =>
    installStacks_at hp ..

/-- The valid callback deterministically reaches the first probe test on the real bank.
The two source registers may alias. -/
theorem start_valid (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) :
    ∃ n ≤ entryCost w q.val, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.loop .test)) (installStacks ports base (initialized addr len s q.val)) := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  obtain ⟨j,hj,rj⟩ := TeamBurstEntry.runs (TeamBurstCallbackSetup.entry_ready ready) legal
  have inj := hp.comp (TeamBurstCallbackSetup.entryPorts_injective (r := r))
  have r₂ := TeamLink.routine rj target (ports ∘ m) inj (label ∘ State.entry) (label (.loop .test))
    (installStacks ports base u) fun z => hr (.entry z)
  have same := mount_eq ports hp base u
  change installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m) = installStacks ports base u at same
  change StackRuns target j _ (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) _
    (installStacks (ports ∘ m) (installStacks ports base u) (TeamBurstEntry.prepared (u ∘ m) q.val)) at r₂
  rw [TeamBurstEntry.prepared, ← installStacks_update inj, same] at r₂
  change StackRuns target j _ (installStacks ports base u) _
    (Function.update (installStacks ports base u) (ports (.step .marks)) (List.replicate q.val true)) at r₂
  rw [installStacks_update hp] at r₂
  exact ⟨_, Nat.add_le_add hk hj, r₁.trans r₂⟩

/-- A failed guard reaches an actual rejecting row in the enclosing machine without
consuming a choice or entering the word-guess loop. -/
theorem start_invalid_label (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (bad : ¬ (q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w)) :
    ∃ n ≤ rejectCost w, ∃ bank, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.entry TeamBurstEntry.rejection)) bank ∧ target (label (.entry TeamBurstEntry.rejection)) = .halt false := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  let toState (z : Option TeamBurstEntry.program.State) : R :=
    z.elim (label (.loop .test)) (label ∘ State.entry)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  have rj := TeamBurstEntry.invalid_runs (TeamBurstCallbackSetup.entry_ready ready) bad
  have r₂ := rj.lift (target := target) (ports ∘ m) (hp.comp TeamBurstCallbackSetup.entryPorts_injective)
    toState (installStacks ports base u) (by
      rintro (_ | z) h
      · contradiction
      · exact hr (.entry z))
  change StackRuns target (18*w+9) (label (.entry TeamBurstEntry.program.body.entry))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m))
    (label (.entry TeamBurstEntry.rejection))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) at r₂
  have same := mount_eq ports hp base u
  rw [same] at r₂
  refine ⟨_, Nat.add_le_add_right hk _, _, r₁.trans r₂, ?_⟩
  simpa only [rows, TeamBurstEntry.rejection_code, StackOp.rename] using hr (.entry TeamBurstEntry.rejection)

/-- On invalid operands the callback deterministically reaches a rejecting halt. -/
theorem start_invalid (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (bad : ¬ (q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w)) :
    ∃ n ≤ rejectCost w, ∃ state bank, StackRuns target n (label (start addr len)) (installStacks ports base s)
      state bank ∧ target state = .halt false := by
  obtain ⟨t,ht,b,run,halt⟩ := start_invalid_label target ports hp label resume hr base ready bad
  exact ⟨t,ht,_,b,run,halt⟩

end TeamBurstCallback

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteLoop.lean
section

/-! # The physical signed processor instruction loop

A successful clocked dispatch runs its typed callback, clears the previous probe
timestamp, and fetches its successor. The accumulated sign lives entirely in
finite control. Private rejects contribute zero and return to the outer loop.
A terminal block exposes its actual live or accepted state for handoff checking.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Loop

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {p r k a m g w : ℕ}

/-- The accepting sign multiplies in finite control, including absorbing zero. -/
def times : Option Bool → Option Bool → Option Bool
  | some b, some c => some (b ^^ c)
  | _, _ => none

/-- The stored sign represents the product of the signed integer path factors. -/
theorem value_times (b c : Option Bool) :
    (TeamPrivateCall.sign (times b c)).value = (TeamPrivateCall.sign b).value*(TeamPrivateCall.sign c).value := by
  rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> decide

/-- Actual port map for the private burst, using the live clock stamp and the
same record buffer as an ordinary load or store. -/
def burstPort {d : ℕ} : TeamBurstCallbackSetup.Port r → Port r k d
  | .reg i => isa (.reg i)
  | .stamp => .clock .stamp
  | .maxBurst => .clock .maxBurst
  | .step q => .burst q
  | .guard q => .guard q
  | .high => .high

/-- The installed burst fragment preserves the distinct locations of all its operands. -/
theorem burstPort_injective {d : ℕ} : Function.Injective (burstPort (r := r) (k := k) (d := d)) := by
  intro i j h; cases i <;> cases j <;> simp_all [burstPort]

/-- Fixed control of the outer instruction loop. Each callback carries the program
continuation that it will resume, independent of the RAM word size. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | clock (sign : Option Bool) (q : TeamLocalClock.Loop.Label P)
  | memory (sign : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r) (q : TeamMemoryCallback.Label k op)
  | burst (sign : Option Bool) (routine : Fin a) (addr len : Fin r) (pc : Fin p) (q : TeamBurstCallback.State addr len)
  | privateCall (sign : Option Bool) (routine : Fin a) (pc : Fin p) (q : TeamPrivateCompiler.Control Q m g)
  | reset (sign : Option Bool) (pc : Fin p) (q : (SliceArithmetic.CallClear.clear
      (Port.clock .stamp : Port r k (m*g))).State)
  | close (sign : Option Bool) (live : Option (Fin p))
  | reject

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) := derive_fintype% _

private abbrev clearStamp := SliceArithmetic.CallClear.clear (Port.clock .stamp : Port r k (m*g))

/-- Resume the next instruction after clearing the temporary first-probe timestamp. -/
def resume {P : TeamOpcode.Program p r k a} (sign : Option Bool) (pc : Fin p) : Label P Q m g :=
  .reset sign pc clearStamp.body.entry

private def callback {P : TeamOpcode.Program p r k a} (sg : Option Bool) :
    TeamOpcode.Exit p r a → StackOp (Port r k (m*g)) (Label P Q m g)
  | .sign b next => .goto (resume (times sg (some b)) next)
  | .call j addr len next => .goto (.burst sg j addr len next (TeamBurstCallback.start addr len))
  | .native (.next pc) => .goto (resume sg pc)
  | .native (.choose yes no) => .choose (resume sg no) (resume sg yes)
  | .native (.read dst addr pc) => .goto (.memory sg pc (.load dst addr) (TeamMemoryCallback.entry _))
  | .native (.write addr src pc) => .goto (.memory sg pc (.store addr src) (TeamMemoryCallback.entry _))
  | .native .accept => .goto (.close sg none)
  | .native .reject | .native (.returnState _) => .goto .reject

/-- One fixed finite signed validator for arbitrary admitted opcodes and native private
subroutines. Its internal clock and memory instructions operate on the same named stacks. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (Label P Q m g)
  | .clock sg (.exit out) => match out with
    | .accepted => .goto (.close sg none)
    | .handoff pc => .goto (.close sg (some pc))
    | .reject => .goto .reject
    | .callback out => callback sg out
  | .clock sg q => (TeamLocalClock.Loop.rows P q).rename Port.clock (.clock sg)
  | .memory sg pc _ .done => .goto (resume sg pc)
  | .memory sg pc op q => (TeamMemoryCallback.code op q).rename TeamSite.memory (.memory sg pc op)
  | .burst sg j addr len pc q => TeamBurstCallback.rows addr len burstPort (.burst sg j addr len pc)
      (.privateCall sg j pc (.load .start)) q
  | .privateCall sg _ pc (.result out) => .goto (resume (times sg out) pc)
  | .privateCall sg j pc q => ((lib j).rows q).rename id (.privateCall sg j pc)
  | .reset sg pc q => (clearStamp.body.code q).rename id (fun next => next.elim (.clock sg (.enter pc)) (.reset sg pc))
  | .close sg _ => .halt sg.isSome
  | .reject => .halt false

/-- The terminal sign accompanies the real close label, including when the block hands
a live PC to a successor. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .close (some true) _ => true
  | _ => false

/-- The outer loop performs the complete guarded opcode preparation before consuming
any branch bit or modifying any record. -/
theorem clock_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (block left elapsed max : Word w)
    (safe : elapsed.val+left.val < 2^w) (base : Stacks (Port r k (m*g)))
    (hc : base ∘ Port.clock = TeamLocalClock.bank pub s block left elapsed max) (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (replay (code P lib)) n (.clock sg (.enter s.pc),bits) base
      (.clock sg (.exit x.1),bits) (installStacks Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,run⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  have lift := run.lift Port.clock (fun _ _ he => Port.clock.inj he) (Label.clock sg) base
    (target := code P lib) (by intro q h; cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at h)
  have he := installStacks_eq (fun _ _ he => Port.clock.inj he) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment lift bits⟩

/-- Every successful callback clears its timestamp in exactly one stack pop per
remaining bit plus the final empty pop. The continuation receives all suffix choices. -/
theorem reset_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (s : Stacks (Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) ((s (.clock .stamp)).length+1) (resume sg pc,bits) s
      (.clock sg (.enter pc),bits) (Function.update s (.clock .stamp) []) :=
  replay_segment (TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (code P lib)
    (.reset sg pc) (.clock sg (.enter pc)) (fun _ => rfl)) bits

/-- Each binary RAM branch is realized by one literal binary row with the source's
false/true ordering, even when both branch PCs coincide. -/
theorem choose_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (yes no : Fin p) (b : Bool) (rest : List Bool) (s : Stacks (Port r k (m*g))) :
    StackRuns (replay (code P lib)) 1 (.clock sg (.exit (.callback (.native (.choose yes no)))),b::rest) s
      (resume sg (if b then yes else no),rest) s := by
  cases b <;> exact .cons (.goto rfl) (.nil ..)

end TeamSite.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteMeter.lean
section

/-! # Physical clock admission for actual adaptive RAM events

The extra cost is read from the pre-instruction architectural state. When a
native instruction supplies a valid action, its logical burst is exactly the
clock operand. Both countdowns and the cumulative tick have their integer values
without wraparound after a successful physical charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine

variable {w p r k a : ℕ}

/-- The processor's remaining block, remaining global ticks, elapsed ticks and burst cap. -/
structure Window (w : ℕ) where
  /-- Ticks still available at this processor. -/
  block : Word w
  /-- Ticks still available globally. -/
  global : Word w
  /-- Time of the last logical instruction. -/
  elapsed : Word w
  /-- Maximum private burst length. -/
  cap : Word w

/-- The current cumulative logical cap fits the timestamp word. -/
def Window.Safe (c : Window w) : Prop := c.elapsed.val+c.global.val < 2^w

/-- The current instruction and all its probes fit both countdowns. -/
def Window.Fits (c : Window w) (q : ℕ) : Prop := 1+q ≤ c.block.val ∧ 1+q ≤ c.global.val

/-- Update the countdowns and timestamp after an entire admitted instruction. -/
def Window.charge (c : Window w) (q : ℕ) : Window w :=
  ⟨packed w (c.block.val-(1+q)), packed w (c.global.val-(1+q)), packed w (c.elapsed.val+(1+q)), c.cap⟩

/-- Exact integer values of the physically stored words after an admitted charge. -/
theorem Window.charged_values (c : Window w) (q : ℕ) (safe : c.Safe) (fits : c.Fits q) :
    (c.charge q).block.val = c.block.val-(1+q) ∧
    (c.charge q).global.val = c.global.val-(1+q) ∧
    (c.charge q).elapsed.val = c.elapsed.val+(1+q) ∧ (c.charge q).Safe := by
  obtain ⟨hb,hg⟩ := fits
  change c.elapsed.val+c.global.val < 2^w at safe
  have b := c.block.isLt
  have t : c.elapsed.val+(1+q) < 2^w := by omega
  simp only [charge, Safe, packed, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : c.block.val-(1+q) < 2^w),
    Nat.mod_eq_of_lt (by omega : c.global.val-(1+q) < 2^w), Nat.mod_eq_of_lt t, true_and]
  omega

/-- The first timestamp of a successful ordinary or private call. -/
def Window.first (c : Window w) : Word w := packed w (c.elapsed.val+1)

/-- The first probe timestamp fits even for a burst using the last available ticks. -/
theorem Window.first_val (c : Window w) {q : ℕ} (safe : c.Safe) (fits : c.Fits q) :
    c.first.val = c.elapsed.val+1 := by
  obtain ⟨_,hg⟩ := fits
  change c.elapsed.val+c.global.val < 2^w at safe
  exact Nat.mod_eq_of_lt (by omega)

/-- The actual clock and register bank between instructions. -/
def Window.bank (c : Window w) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) :=
  TeamLocalClock.bank pub s c.block c.global c.elapsed c.cap

/-- The staged register, clock and timestamp bank during a typed callback. -/
def Window.callbackBank (c : Window w) (pub : Fin k → Word w) (reg : Fin r → Word w)
    (tick : Word w) : Stacks (TeamLocalClock.Port r k) :=
  TeamLocalClock.banks pub (p := 1) ⟨0,0,reg,[]⟩ (chargeRegisters c.block c.global c.elapsed 0)
    c.cap (wordBits tick)

/-- The extra charge read before the instruction alters any register. -/
def opcodeBurst (P : TeamOpcode.Program p r k a) (s : TeamOpcode.State w p r) : Word w :=
  match P.tag s.pc with
  | .call _ _ len _ | .callReg _ _ len _ => s.reg len
  | _ => 0

private theorem native_extra {cb : ISA.Callback p r} (s : PrivateRAM.LogConfig w p r)
    {act : TeamTranscript.Action (Word w)}
    (h : (TeamOpcode.nativeAction (cb.action s)).action = some act) : act.extra = 0 := by
  cases cb <;> simp only [ISA.Callback.action, TeamOpcode.nativeAction, TeamRAM.Instr.action,
    Option.some.injEq, reduceCtorEq] at h <;> subst_vars <;> rfl

/-- Each successful action charges the same burst length in the finite ISA and the
abstract native RAM, including zero-length private calls. -/
theorem opcodeBurst_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (act : TeamTranscript.Action (Word w))
    (ha : (P.fetch pub lib s).action = some act) : (opcodeBurst P s).val = act.extra := by
  rw [← TeamOpcode.prepare_action] at ha
  cases tag : P.tag s.pc with
  | sign b next =>
    simp only [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamRAM.Instr.action, Option.some.injEq] at ha
    subst act; simp [opcodeBurst, tag, TeamTranscript.Action.extra]
  | native =>
    simp only [TeamOpcode.prepare, tag] at ha
    split at ha
    · simpa [opcodeBurst, tag] using (native_extra _ ha).symm
    · simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action, TeamRAM.Instr.action] at ha
  | call j addr len next =>
    simp only [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamRAM.Instr.action] at ha
    split at ha
    · cases ha; simp [opcodeBurst, tag, TeamTranscript.Action.extra, TeamOpcode.State.logged]
    · contradiction

  | callReg idReg addr len next =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val with
    | none => simp [TeamOpcode.prepare, tag, hs, TeamOpcode.selectedExit, TeamOpcode.Exit.action,
        TeamOpcode.nativeAction, ISA.Callback.action, TeamRAM.Instr.action] at ha
    | some j =>
      simp only [TeamOpcode.prepare, tag, hs, TeamOpcode.selectedExit, Option.elim_some,
        TeamOpcode.Exit.action, TeamRAM.Instr.action] at ha
      split at ha
      · cases ha; simp [opcodeBurst, tag, TeamTranscript.Action.extra, TeamOpcode.State.logged]
      · contradiction

/-- The prepared bank cannot expose a write log or a private persistent word. -/
theorem prepared_clean (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) :
    (TeamOpcode.prepare P pub s).2.persistent = 0 ∧ (TeamOpcode.prepare P pub s).2.writes = [] := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamOpcode.prepare, tag, TeamOpcode.State.logged]
  | native =>
    simp only [TeamOpcode.prepare, tag]
    split
    · rename_i ok
      cases hi : P.base.code s.pc <;> simp [ISA.post, TeamOpcode.State.logged]
      simp [hi, TeamOpcode.enabled, TeamOpcode.permitted] at ok
    · exact ⟨rfl,rfl⟩

/-- The unclocked accept instruction is exactly the kind intercepted by the physical
loop before it spends a tick. -/
theorem accept_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) :
    P.fetch pub lib s = .accept ↔ TeamLocalClock.Loop.kind P s.pc = .accept := by
  rw [← TeamOpcode.prepare_action]
  cases tag : P.tag s.pc with
  | sign | call => simp [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamLocalClock.Loop.kind]
  | callReg idReg addr len next =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val <;>
      simp [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit,TeamOpcode.Exit.action,
        TeamLocalClock.Loop.kind,TeamOpcode.nativeAction,ISA.Callback.action]
  | native =>
    simp only [TeamOpcode.prepare, tag, TeamLocalClock.Loop.kind]
    split
    · cases hi : P.base.code s.pc <;>
        simp [ISA.exitFor, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action]
    · rename_i disabled
      cases hi : P.base.code s.pc <;> simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action]
      simp [hi, TeamOpcode.enabled, TeamOpcode.permitted, TeamOpcode.divisor] at disabled

/-- On a valid memory action below the private cap, the clock always executes its
normal local/global countdown guard with precisely the logical extra. -/
theorem result_action (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w)
    (act : TeamTranscript.Action (Word w)) (ha : (P.fetch pub lib s).action = some act) (bound : act.extra ≤ c.cap.val) :
    TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap =
      TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed (opcodeBurst P s) c.cap := by
  have hb : opcodeBurst P s ≤ c.cap := by
    change (opcodeBurst P s).val ≤ c.cap.val
    rwa [opcodeBurst_eq P pub lib s act ha]
  cases tag : P.tag s.pc with
  | sign => simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, opcodeBurst]
  | call j addr len next | callReg j addr len next =>
    have hq : s.reg len ≤ c.cap := by simpa [opcodeBurst, tag] using hb
    simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, opcodeBurst, hq]
  | native =>
    rw [← TeamOpcode.prepare_action] at ha
    cases hi : P.base.code s.pc <;>
      simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, hi, opcodeBurst]
    all_goals simp [TeamOpcode.prepare, TeamOpcode.enabled, TeamOpcode.permitted, TeamOpcode.divisor,
          ISA.exitFor, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action, tag, hi, TeamRAM.Instr.action] at ha

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamBurstProbeReplay.lean
section

/-! # Path replay through the consecutive team-memory probe loop

For every list of old words the enclosing physical interpreter consumes exactly the bit
choices encoding that list, appends the consecutive timed read pairs, and releases the
ordered private input. All choice bits belonging to later calls are preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open TeamBurstProbeStep (Port Ready next pair word)

/-- The order of choices along the physical word-guesser path. -/
def choices {w : ℕ} (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun v => (wordBits v).reverse)

/-- Uniform upper bound on one burst, including the final reversal of all collected bits. -/
def loopTime (w q previousBits : ℕ) : ℕ :=
  q*(206*w+233)+2*(previousBits+q*w)+2

private theorem loopTime_succ (w q k : ℕ) :
    loopTime w (q+1) k = 1+(6*w+2)+(200*w+230)+loopTime w q (w+k) := by
  unfold loopTime
  ring

/-- Replay each guess along the actual word-choice rows, emit its two physical records,
and deliver the chronological word bytes to the enclosing signed private call. -/
theorem replay_runs {K R : Type} [DecidableEq K] (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : LoopState → R)
    (resume : R) (hr : ∀ j, target (label j) = rows ports label resume j)
    (base : Stacks K) {w H : ℕ} {hw : 2 ≤ w+1} (vs : List (Word w))
    (a tick : Word w) (rs : List (RAMSerialization.WordRecord (w+1))) (rev suffix : List Bool)
    (s : Stacks Port) (ready : LoopReady hw H a tick rs rev vs.length s)
    (free : rs.length+2*vs.length ≤ 4*H) :
    ∃ t u, t ≤ loopTime w vs.length rev.length ∧
      StackRuns (replay target) t (label .test, choices vs++suffix) (installStacks ports base s)
        (resume,suffix) (installStacks ports base u) ∧
      Ready hw H (advance vs.length a) (advance vs.length tick) (rs++records a tick vs) [] u ∧
      u .privateInput = rev.reverse++bytes vs ∧ u .marks = [] ∧
      u .width = List.replicate w true ∧ u .saved = [] := by
  induction vs generalizing a tick rs rev s with
  | nil =>
    have first := emptyMark target ports hp label resume hr base ready
    have last := finishRun target ports hp label resume hr base s rev ready.step.bytes ready.input
    have run := replay_segment (first.trans last) suffix
    refine ⟨_,finalized s rev, ?_, run, ?_, ?_, ready.marks, ready.width, ready.saved⟩
    · simp [loopTime]; omega
    · simpa only [records,List.append_nil,List.length_nil,advance,Nat.rec_zero] using finalized_ready ready
    · simp [finalized,bytes]
  | cons v vs ih =>
    have pop := consumeMark target ports hp label resume hr base ready
    have marked := ready.pop
    let u := afterPop s vs.length
    have guess := TeamGuessWord.replay_runs target (ports ∘ guessPorts)
      (hp.comp guessPorts_injective) (guessLabel label) (installStacks ports base u)
      (guessRows target ports label resume hr) (List.replicate w true) (wordBits v)
      (choices vs++suffix) (by simp [length_wordBits])
    rw [guessInput ports hp base marked, guessOutput ports hp base marked] at guess
    simp only [List.length_replicate] at guess
    have freeStep : rs.length+2 ≤ 4*H := by simp only [List.length_cons,Nat.mul_add] at free; omega
    obtain ⟨n,s',hn,emit,nextReady⟩ := afterGuess target ports hp label resume hr base marked v freeStep
    have freeNext : (rs++pair a tick v).length+2*vs.length ≤ 4*H := by
      rw [List.length_append, show (pair a tick v).length = 2 from rfl]
      simp only [List.length_cons,Nat.mul_add] at free
      omega
    obtain ⟨n',out,hn',later,recordsReady,input,marks,width,saved⟩ :=
      ih (next a) (next tick) (rs++pair a tick v) ((wordBits v).reverse++rev) s' nextReady freeNext
    have run := (((replay_segment pop ((wordBits v).reverse++(choices vs++suffix))).trans guess).trans
      (replay_segment emit (choices vs++suffix))).trans later
    refine ⟨1+(6*w+2)+n+n',out,?_,?_,?_,?_,marks,width,saved⟩
    · rw [List.length_cons,loopTime_succ]
      simp only [List.length_append,List.length_reverse,length_wordBits] at hn'
      omega
    · simpa only [choices,List.flatMap_cons,List.append_assoc] using run
    · simpa only [List.length_cons,advance_succ,records,List.append_assoc] using recordsReady
    · simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc,bytes,List.flatMap_cons] using input

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteChunk.lean
section

/-! # Charged local instruction paths before the handoff

A local execution records each fetched action, its complete old-word and choice
payload, and the native sign at its successor. The processor keeps these data
private. Its two countdowns, incoming control, and exact outgoing control are
sufficient to concatenate the executions of successive blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamRAM TeamTapeHandoff

variable {w p r : ℕ}

/-- Each physical instruction reads its guessed old words first, followed by its
own RAM or private choices. -/
def eventBits (e : Event w) : List Bool := TeamBurstProbe.choices e.old ++ e.choices

/-- Complete choice spelling of one local block, with empty deterministic events included. -/
def chunkBits (es : List (Event w)) : List Bool := es.flatMap eventBits

/-- Finite control spelling of each native sign. -/
def signBit : Sign → Option Bool
  | .zero => none
  | .plus => some false
  | .minus => some true

@[simp] theorem signBit_value (s : Sign) : TeamPrivateCall.sign (signBit s) = s := by cases s <;> rfl

/-- Accumulate the local instruction weights in physical finite control. -/
def chunkSign (sg : Option Bool) (es : List (Event w)) : Option Bool :=
  es.foldl (fun s e => Loop.times s (signBit e.sign)) sg

/-- The actual sign accumulator returns the product of all native event weights,
including a private call returning zero. -/
theorem chunkSign_value (sg : Option Bool) (es : List (Event w)) :
    (TeamPrivateCall.sign (chunkSign sg es)).value =
      (TeamPrivateCall.sign sg).value * (es.map (fun e => e.sign.value)).prod := by
  induction es generalizing sg with
  | nil => simp [chunkSign]
  | cons e es ih =>
    change (TeamPrivateCall.sign (chunkSign (Loop.times sg (signBit e.sign)) es)).value = _
    simp [ih, Loop.value_times, mul_assoc]

/-- A finite sequence of locally executed signed instructions inside one guarded
block. The countdown and burst bound are checked on every transition. -/
inductive Chunk (P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)) :
    TeamOpcode.State w p r → Window w → List (Event w) → TeamOpcode.State w p r → Window w → Prop
  | nil (s c) : Chunk P s c [] s c
  | cons {s c e next es last fin} (action : (P s).action = some e.action)
      (advance : (P s).advance e.choices e.old = some (next,e.sign))
      (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
      (rest : Chunk P next (c.charge e.action.extra) es last fin) :
      Chunk P s c (e::es) last fin

variable {P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)}
variable {s next last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}

/-- A guarded segment can be followed by any locally valid accepting continuation. -/
theorem Chunk.append_local (h : Chunk P s c es last fin) {tail : List (Event w)}
    (rest : Local P last tail) : Local P s (es++tail) := by
  induction h with
  | nil => exact rest
  | cons action advance _ _ _ ih => exact ⟨action,_,advance,ih rest⟩

/-- Every processor segment has the same integer clock and countdowns as its summed
native charge. The cap remains the supplied read-only word. -/
theorem Chunk.clock (h : Chunk P s c es last fin) (safe : c.Safe) :
    cost es ≤ c.block.val ∧ cost es ≤ c.global.val ∧ fin.Safe ∧
      fin.block.val = c.block.val-cost es ∧ fin.global.val = c.global.val-cost es ∧
      fin.elapsed.val = c.elapsed.val+cost es ∧ fin.cap = c.cap := by
  induction h with
  | nil => simp [cost, RAMBuckets.cost, safe]
  | @cons s c e next es last fin act go fits cap tail ih =>
    obtain ⟨hb,hg,ht,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨rb,rg,rs,fb,fg,ft,fc⟩ := ih hs
    obtain ⟨lb,lg⟩ := fits
    rw [hb] at rb fb
    rw [hg] at rg fg
    rw [ht] at ft
    rw [show cost (e::es) = 1+e.action.extra+cost es from rfl]
    exact ⟨by omega, by omega, rs, by omega, by omega, by omega, fc⟩

/-- Form the maximal processor prefix of a complete locally valid path. Native
branch identities and all guessed values are preserved through the greedy split. -/
theorem chunk_of_prefix {front tail : List (Event w)}
    (valid : Local P s (front++tail)) (bound : ∀ e ∈ front, e.action.extra ≤ c.cap.val)
    (block : cost front ≤ c.block.val) (global : cost front ≤ c.global.val) (safe : c.Safe) :
    ∃ last fin, Chunk P s c front last fin ∧ Local P last tail := by
  induction front generalizing s c with
  | nil => exact ⟨s,c,.nil ..,valid⟩
  | cons e es ih =>
    obtain ⟨ha, next, hn, rest⟩ := valid
    have hcost : cost (e::es) = 1+e.action.extra+cost es := rfl
    rw [hcost] at block global
    have fits : c.Fits e.action.extra := ⟨by omega,by omega⟩
    obtain ⟨hb,hg,_,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨last, fin, run, rem⟩ := ih (s := next) (c := c.charge e.action.extra) rest
      (fun f hf => bound f (List.mem_cons_of_mem e hf)) (by rw [hb]; omega) (by rw [hg]; omega) hs
    exact ⟨last,fin,.cons ha hn fits (bound e (by simp)) run,rem⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamBurstCallbackReplay.lean
section

/-! # Chronological path replay through the complete burst callback

The caller selects a fixed pair of live register indices. Along the unique spelling of
a given vector of previous words, the callback takes the range check, emits the prescribed
two sorting records per word, and arrives at the private continuation. The arbitrary
following choice stream is preserved, including when the burst has length zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment
open TeamBurstCallbackSetup (Port Ready)

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}
variable {K R : Type} [DecidableEq K]

/-- A valid burst replays its chronological vector of guesses, preserves every architectural
register, appends its timed sorter records and fills the private input in low-bit-first order. -/
theorem replay_callback (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s)
    (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) (free : rs.length+2*q.val ≤ 4*H)
    (vs : List (Word w)) (length : vs.length = q.val) (suffix : List Bool) :
    ∃ t out, t ≤ entryCost w q.val + TeamBurstProbe.loopTime w q.val 0 ∧
      StackRuns (replay target) t (label (start addr len), TeamBurstProbe.choices vs++suffix)
        (installStacks ports base s) (resume,suffix) (installStacks ports base out) ∧
      TeamBurstProbeStep.Ready hw H (TeamBurstProbe.advance q.val a) (TeamBurstProbe.advance q.val tick)
        (rs++TeamBurstProbe.records a tick vs) [] (out ∘ Port.step) ∧
      out (.step .privateInput) = TeamBurstProbe.bytes vs ∧ out (.step .marks) = [] ∧
      out (.step .width) = List.replicate w true ∧ out (.step .saved) = [] ∧
      (∀ i, out (.reg i) = s (.reg i)) ∧ out .stamp = s .stamp ∧ out .maxBurst = s .maxBurst ∧
      (∀ j, out (.guard j) = initialized addr len s q.val (.guard j)) ∧ out .high = [] := by
  let staged := initialized addr len s q.val
  let bank := installStacks ports base staged
  have inj : Function.Injective (ports ∘ Port.step) := hp.comp fun _ _ h => Port.step.inj h
  have mount : installStacks (ports ∘ Port.step) bank (staged ∘ Port.step) = bank :=
    installStacks_eq inj _ _ fun _ => installStacks_at hp ..
  obtain ⟨n,hn,prep⟩ := start_valid target ports hp label resume hr base ready legal
  have go := replay_segment prep (TeamBurstProbe.choices vs++suffix)
  have hloop : TeamBurstProbe.LoopReady hw H a tick rs [] vs.length (staged ∘ Port.step) := by
    rw [length]; exact ready_loop ready
  obtain ⟨k,u,hk,loop,stepReady,input,marks,width,saved⟩ := TeamBurstProbe.replay_runs
    target (ports ∘ Port.step) inj (label ∘ State.loop) resume (fun z => hr (.loop z)) bank
    vs a tick rs [] suffix (staged ∘ Port.step) hloop (by simpa [length] using free)
  rw [mount, mount_step ports hp base staged] at loop
  simp only [length, List.length_nil, List.reverse_nil, List.nil_append] at hk stepReady input
  exact ⟨_, withStep staged u, Nat.add_le_add hn hk, go.trans loop, stepReady, input, marks,
    width, saved, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl⟩

end TeamBurstCallback

end BorderVNP
end Computability
end OAI

end

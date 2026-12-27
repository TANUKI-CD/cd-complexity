-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.VPVNP.RAMValidatorPost
import OAI.Computability.BorderVNP.DiagonalRemainingRequest

-- OAI/Computability/BorderVNP/TeamOpcode.lean
section

/-! # The finite instruction table of the signed team RAM

Ordinary word instructions use the project's register arithmetic and jumps. Explicit
sign and private call opcodes extend that fixed table. A call reads the consecutive words
selected by its address and length registers. Registers and the counter persist across all
ordinary and private calls. A zero divisor and forbidden operations reject.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.RAMTape

variable {v w p r k m : ℕ}

/-- Choose the base opcode or one of the two additional kinds of signed team instruction. -/
inductive Tag (p r m : ℕ) where
  | native
  | sign (negative : Bool) (next : Fin p)
  | call (routine : Fin m) (address length : Fin r) (next : Fin p)
  | callReg (routineID address length : Fin r) (next : Fin p)
  deriving DecidableEq

/-- One fixed table, whose literals can be installed at any runtime width. -/
structure Program (p r k m : ℕ) where
  /-- Finite register, arithmetic, conditional, and external probe table. -/
  base : Template p r k
  /-- Signed instructions and read-only private macro calls. -/
  tag : Fin p → Tag p r m

/-- Control and the finite register bank at an instruction boundary. -/
structure State (w p r : ℕ) where
  /-- Instruction counter. -/
  pc : Fin p
  /-- Words carried across instructions and handoffs. -/
  reg : Fin r → Word w

/-- Lift the registers into the existing physical arithmetic dispatcher, with no private log. -/
def State.logged (s : State w p r) : LogConfig w p r := ⟨s.pc, 0, s.reg, []⟩

/-- Register actions dispatched without involving hidden private memory or a return stack. -/
def permitted : Instr v p r k → Bool
  | .loadPrivate .. | .storePrivate .. | .returnState .. => false
  | _ => true

/-- Register requiring a nonzero operand for Euclidean division. -/
def divisor : Instr v p r k → Option (Fin r)
  | .binary .div _ _ y _ | .binary .mod _ _ y _ => some y
  | _ => none

/-- The admissibility check uses the original bank before a binary opcode can overwrite its
own divisor. -/
def enabled (i : Instr v p r k) (s : State w p r) : Bool :=
  permitted i && (divisor i).all fun y => decide (s.reg y ≠ 0)

/-- Translate a decoded ordinary action to the local/shared instructions of §7.2. -/
def nativeAction : CallAction w (LogConfig w p r) → TeamRAM.Instr w (State w p r)
  | .localStep s => .localStep ⟨s.pc, s.reg⟩ .plus
  | .branch f => .choose fun b => ⟨(f b).pc, (f b).reg⟩
  | .read a f => .load a fun v => ⟨(f v).pc, (f v).reg⟩
  | .write a v s => .store a v ⟨s.pc, s.reg⟩
  | .finish none => .accept
  | .finish (some _) | .reject => .reject

/-- The signed private macros have exactly the private word input and choice list in the
manuscript's local call semantics. -/
abbrev Macros (w m : ℕ) := Fin m → List (Word w) → List Bool → Option TeamRAM.Sign

/-- The decoded finite table operating on actual persistent register values. -/
def Program.fetch (P : Program p r k m) (pub : Fin k → Word w) (macros : Macros w m)
    (s : State w p r) : TeamRAM.Instr w (State w p r) :=
  match P.tag s.pc with
  | .native => let i := P.base.code s.pc
               if enabled i s then nativeAction ((i.resize w).runLogged pub s.logged) else .reject
  | .sign minus next => .localStep { s with pc := next } (if minus then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
  | .callReg idReg a l next =>
    match TeamOpcodeSelect.select m (s.reg idReg).val with
    | some j => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
    | none => .reject

/-- A typed exit tells the enclosing processor which continuation and old-word probes to run. -/
inductive Exit (p r m : ℕ) where
  | native (action : ISA.Callback p r)
  | sign (negative : Bool) (next : Fin p)
  | call (routine : Fin m) (address length : Fin r) (next : Fin p)
  deriving DecidableEq, Fintype

/-- A dynamically selected subroutine reaches the same typed callback as a literal
routine number. An invalid identifier rejects before any private choice or probe. -/
def selectedExit (id : Option (Fin m)) (address length : Fin r) (next : Fin p) : Exit p r m :=
  id.elim (.native .reject) (fun j => .call j address length next)

/-- The semantics of the physical exit after arithmetic register preparation. -/
def Exit.action (macros : Macros w m) (s : LogConfig w p r) : Exit p r m → TeamRAM.Instr w (State w p r)
  | .native cb => nativeAction (cb.action s)
  | .sign b next => .localStep ⟨next, s.reg⟩ (if b then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) ⟨next, s.reg⟩

/-- The typed exit and the bank prepared before the external word or choice is obtained. -/
def prepare (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) : Exit p r m × LogConfig w p r :=
  match P.tag s.pc with
  | .native => let i := P.base.code s.pc
               if enabled i s then
                 (.native (ISA.exitFor i ((ISA.jumpTest i s.logged).getD false)), ISA.post i pub s.logged)
               else (.native .reject, s.logged)
  | .sign b next => (.sign b next, s.logged)
  | .call j a l next => (.call j a l next, s.logged)
  | .callReg idReg a l next => (selectedExit (TeamOpcodeSelect.select m (s.reg idReg).val) a l next,s.logged)

/-- The word-level dispatcher obtains precisely the next adaptive instruction, with no
prior access to the unknown word returned by a shared-memory load. -/
theorem prepare_action (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) (macros : Macros w m) :
    (prepare P pub s).1.action macros (prepare P pub s).2 = P.fetch pub macros s := by
  cases h : P.tag s.pc with
  | native =>
    by_cases he : enabled (P.base.code s.pc) s = true
    · simp only [prepare, Program.fetch, h, he, ↓reduceIte, Exit.action, ISA.callback_action]
    · simp [prepare, Program.fetch, h, he, Exit.action, nativeAction, ISA.Callback.action]
  | sign b j => simp [prepare, Program.fetch, h, Exit.action, State.logged]
  | call j a l q => simp [prepare, Program.fetch, h, Exit.action, State.logged]

  | callReg idReg a l next =>
    cases hs : TeamOpcodeSelect.select m (s.reg idReg).val <;>
      simp [prepare,Program.fetch,h,hs,selectedExit,Exit.action,nativeAction,ISA.Callback.action,State.logged]

end TeamOpcode

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISA.lean
section

/-!
# Fixed instruction tables for the packed evaluator

Straight-line statements, conditionals, binary choices, and bounded loops
compile to the finite team instruction set. The emitted table and all of its
jump targets are independent of the input length and of every runtime word.
Arithmetic, memory probes, and private macro calls occupy individual opcodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Register bank shared by all fragments of the packed evaluator. -/
abbrev Reg := Fin 64

/-- Fixed public operand indices. Runtime arrays reside in addressed memory. -/
abbrev Arg := Fin 32

/-- Fixed entry points for read-only private routines. -/
abbrev Macro := Fin 8

/-- Structured assembly on the ordinary signed team opcodes. No statement
takes a function of the runtime word bank or shared memory as its operand. -/
inductive Code where
  | nop
  | constant (dst : Reg) (value : Word 8)
  | publicWord (dst : Reg) (arg : Arg)
  | copy (dst src : Reg)
  | binary (op : BinaryOp) (dst x y : Reg)
  | load (dst addr : Reg)
  | store (addr src : Reg)
  | sign (negative : Bool)
  | call (routine : Macro) (addr len : Reg)
  | reject
  | accept
  | seq (first second : Code)
  | ifEq (x y : Reg) (yes no : Code)
  | ifLt (x y : Reg) (yes no : Code)
  | choose (yes no : Code)
  | whileLt (x y : Reg) (body : Code)

/-- A straight-line or branching block whose statements share the same bank. -/
def Code.block : List Code → Code
  | [] => .nop
  | [x] => x
  | x :: y :: tail => .seq x (.block (y :: tail))

/-- The number of fixed opcode slots before the fragment's continuation. -/
def Code.slots : Code → ℕ
  | .seq a b => a.slots + b.slots
  | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => 1 + a.slots + b.slots
  | .whileLt _ _ a => 1 + a.slots
  | _ => 1

/-- Every statement, including the empty block, has an actual entry slot. -/
theorem Code.slots_pos (c : Code) : 0 < c.slots := by
  induction c <;> simp only [slots] <;> omega

/-- The ordinary opcode and its optional signed/private extension at one PC. -/
abbrev Line (p : ℕ) := Instr 8 p 64 32 × TeamOpcode.Tag p 64 8

/-- Resolve structured labels relative to the start of a fragment and emit one
actual instruction. A sequence exits its first part directly into its second. -/
def Code.emit {p : ℕ} (label : ℕ → Fin p) (pc start finish : ℕ) : Code → Line p
  | .nop => (.jumpEq 0 0 (label finish) (label finish), .native)
  | .constant d v => (.constant d v (label finish), .native)
  | .publicWord d i => (.publicWord d i (label finish), .native)
  | .copy d s => (.copy d s (label finish), .native)
  | .binary op d x y => (.binary op d x y (label finish), .native)
  | .load d a => (.readExternal d a (label finish), .native)
  | .store a s => (.writeExternal a s (label finish), .native)
  | .sign b => (.reject, .sign b (label finish))
  | .call j a l => (.reject, .call j a l (label finish))
  | .reject => (.reject, .native)
  | .accept => (.accept, .native)
  | .seq a b =>
    if pc < start + a.slots then a.emit label pc start (start + a.slots)
    else b.emit label pc (start + a.slots) finish
  | .ifEq x y a b =>
    if pc = start then (.jumpEq x y (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .ifLt x y a b =>
    if pc = start then (.jumpLt x y (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .choose a b =>
    if pc = start then (.choose (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .whileLt x y body =>
    if pc = start then (.jumpLt x y (label (start+1)) (label finish), .native)
    else body.emit label pc (start+1) start

/-- The final program counter accepts normal fall-through from the complete table. -/
def Code.row (c : Code) (pc : Fin (c.slots + 1)) : Line (c.slots + 1) :=
  if pc.val < c.slots then c.emit (fun j ↦ ⟨min j c.slots, by omega⟩) pc.val 0 c.slots
  else (.accept, .native)

/-- Compile the length-independent control graph to the same table the signed
physical processor dispatcher fetches. -/
def Code.program (c : Code) : TeamOpcode.Program (c.slots + 1) 64 32 8 where
  base := { literalWidth := 8, entry := 0, code := fun pc ↦ (c.row pc).1 }
  tag := fun pc ↦ (c.row pc).2

/-- The final fall-through instruction of the emitted table really accepts. -/
theorem Code.fetch_finish (c : Code) {w : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (regs : Reg → Word w) :
    c.program.fetch pub macros ⟨Fin.last c.slots, regs⟩ = .accept := by
  simp [program, row, TeamOpcode.Program.fetch, TeamOpcode.enabled, TeamOpcode.permitted,
    TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.run, CallAction.mapState, TeamOpcode.nativeAction]

/-- Read a frame word at `public[0]+field` using an address and constant scratch
register. The frame is shared addressed memory, so dynamically computed values
come from actual earlier stores. -/
def readFrame (dst address scratch : Reg) (field : Word 8) : Code :=
  .block [.publicWord address 0, .constant scratch field, .binary .add address address scratch,
    .load dst address]

/-- Store a frame word through the same fixed addressing convention. -/
def writeFrame (src address scratch : Reg) (field : Word 8) : Code :=
  .block [.publicWord address 0, .constant scratch field, .binary .add address address scratch,
    .store address src]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISARuns.lean
section

/-!
# Execution of structured team assembly

The trace retains every fetched old word, binary branch choice, private macro
choice, and signed contribution. A conditional or loop test takes one ordinary
tick. A straight-line operation uses the same action and word semantics as
the physical instruction dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Contents of all 64 word registers. -/
abbrev Bank (w : ℕ) := Reg → Word w

/-- Ordinary no-probe instruction event. -/
def tick (w : ℕ) : TeamRAM.Event w := ⟨.ordinary none, [], [], .plus⟩

/-- One binary guess, retaining its identity in the trace. -/
def choiceTick (w : ℕ) (b : Bool) : TeamRAM.Event w := ⟨.ordinary none, [], [b], .plus⟩

/-- Single instruction with a fall-through destination. -/
def Code.isAtom : Code → Bool
  | .nop | .constant .. | .publicWord .. | .copy .. | .binary .. | .load .. | .store .. |
    .sign .. | .call .. => true
  | _ => false

/-- Data and signed contribution of one primitive statement, ignoring just its
fixed successor PC. Division and remainder reject on a zero divisor. -/
def Code.atom {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    Code → TeamRAM.Instr w (Bank w)
  | .nop => .localStep s .plus
  | .constant d v => .localStep (Function.update s d (Fin.ofNat _ v.val)) .plus
  | .publicWord d i => .localStep (Function.update s d (pub i)) .plus
  | .copy d x => .localStep (Function.update s d (s x)) .plus
  | .binary op d x y =>
    if (op = .div ∨ op = .mod) ∧ s y = 0 then .reject
    else .localStep (Function.update s d (op.eval (s x) (s y))) .plus
  | .load d a => .load (s a) (Function.update s d)
  | .store a v => .store (s a) (s v) s
  | .sign b => .localStep s (if b then .minus else .plus)
  | .call j a l => .call (s a) (s l).val (macros j) s
  | .accept => .accept
  | _ => .reject

/-- Normal return of one fixed assembly fragment. Early rejection or acceptance
does not return to the fragment's continuation. -/
inductive Runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) :
    Code → Bank w → Memory w → List (TeamRAM.Event w) → Bank w → Memory w → Prop where
  | atom {c s m a s' sign bits} (hc : c.isAtom = true)
      (ha : (c.atom pub macros s).action = some a)
      (hs : (c.atom pub macros s).advance bits (TeamRAM.previous m a) = some (s', sign)) :
      Runs pub macros c s m [⟨a, TeamRAM.previous m a, bits, sign⟩] s' (TeamRAM.afterAction m a)
  | seq {a b s m es s' m' fs s'' m''} (first : Runs pub macros a s m es s' m')
      (second : Runs pub macros b s' m' fs s'' m'') :
      Runs pub macros (.seq a b) s m (es ++ fs) s'' m''
  | ifEq {x y a b s m es s' m'} (h : Runs pub macros (if s x = s y then a else b) s m es s' m') :
      Runs pub macros (.ifEq x y a b) s m (tick w :: es) s' m'
  | ifLt {x y a b s m es s' m'} (h : Runs pub macros (if s x < s y then a else b) s m es s' m') :
      Runs pub macros (.ifLt x y a b) s m (tick w :: es) s' m'
  | choose {a b s m es s' m'} (bit : Bool)
      (h : Runs pub macros (if bit then a else b) s m es s' m') :
      Runs pub macros (.choose a b) s m (choiceTick w bit :: es) s' m'
  | whileDone {x y body s m} (h : ¬ s x < s y) :
      Runs pub macros (.whileLt x y body) s m [tick w] s m
  | whileStep {x y body s m es s' m' fs s'' m''} (guard : s x < s y)
      (step : Runs pub macros body s m es s' m')
      (loop : Runs pub macros (.whileLt x y body) s' m' fs s'' m'') :
      Runs pub macros (.whileLt x y body) s m (tick w :: (es ++ fs)) s'' m''

/-- Native execution up to a control-flow join, retaining the final registers
and actual memory. -/
inductive NativePrefix {w : ℕ} {S : Type*} (P : S → TeamRAM.Instr w S) :
    S → Memory w → List (TeamRAM.Event w) → S → Memory w → Prop where
  | nil (s m) : NativePrefix P s m [] s m
  | cons {s m a bits next sign rest z mz}
      (ha : (P s).action = some a)
      (hs : (P s).advance bits (TeamRAM.previous m a) = some (next, sign))
      (tail : NativePrefix P next (TeamRAM.afterAction m a) rest z mz) :
      NativePrefix P s m (⟨a, TeamRAM.previous m a, bits, sign⟩ :: rest) z mz

/-- Sequencing two fetched native paths preserves all the events and states. -/
theorem NativePrefix.append {w : ℕ} {S : Type*} {P : S → TeamRAM.Instr w S} {s m es t mt fs z mz}
    (first : NativePrefix P s m es t mt) (second : NativePrefix P t mt fs z mz) :
    NativePrefix P s m (es ++ fs) z mz := by
  induction first with
  | nil => exact second
  | cons ha hs _ ih => exact .cons ha hs (ih second)

/-- Closing a native prefix at an actual accepting halt gives the exact
shared-memory execute result on the recorded binary choices. -/
theorem NativePrefix.execute {w : ℕ} {S : Type*} {P : S → TeamRAM.Instr w S} {s m es t mt}
    (h : NativePrefix P s m es t mt) (halt : P t = .accept) :
    TeamRAM.execute P s m (es.map TeamRAM.Event.choices) = some es := by
  induction h with
  | nil => simp [TeamRAM.execute, halt]
  | cons ha hs _ ih => simp [TeamRAM.execute, ha, hs, ih halt]

/-- Execute a fixed single instruction which takes an ordinary local tick. -/
theorem Runs.localStep {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s s' : Bank w} (m : Memory w) (hc : c.isAtom = true)
    (h : c.atom pub macros s = .localStep s' .plus) :
    Runs pub macros c s m [tick w] s' m :=
  .atom hc (by rw [h]; rfl) (by rw [h]; rfl)

/-- Load from the actual word address and record its previous contents. -/
theorem Runs.load {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (d a : Reg) (s : Bank w) (m : Memory w) :
    Runs pub macros (.load d a) s m [⟨.ordinary (some ((s a).val, none)), [m (s a).val], [], .plus⟩]
      (Function.update s d (m (s a).val)) m :=
  .atom rfl rfl rfl

/-- Store a shared word, preserving its true prior value in the chronological record. -/
theorem Runs.store {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a v : Reg) (s : Bank w) (m : Memory w) :
    Runs pub macros (.store a v) s m
      [⟨.ordinary (some ((s a).val, some (s v))), [m (s a).val], [], .plus⟩]
      s (Function.update m (s a).val (s v)) :=
  .atom rfl rfl rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISALink.lean
section

/-!
# Instruction fetching in linked evaluator fragments

A fragment occupies a half-open interval of the fixed instruction table.
Its final label can be the next fragment's entry or the enclosing loop test.
The decoder preserves the runtime word bank and chronological events.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w p : ℕ}

/-- Interpret one fixed ordinary/signed opcode row at the current machine state. -/
def fetchLine (row : Line p) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w p 64) : TeamRAM.Instr w (TeamOpcode.State w p 64) :=
  match row.2 with
  | .native => if TeamOpcode.enabled row.1 s then
      TeamOpcode.nativeAction ((row.1.resize w).runLogged pub s.logged) else .reject
  | .sign b next => .localStep {s with pc := next} (if b then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
  | .callReg idReg a l next =>
    match TeamOpcodeSelect.select 8 (s.reg idReg).val with
    | some j => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
    | none => .reject

/-- Interpret an indexed table without changing the runtime instruction semantics. -/
def fetch (rows : Fin p → Line p) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w p 64) : TeamRAM.Instr w (TeamOpcode.State w p 64) :=
  fetchLine (rows s.pc) pub macros s

/-- Fetch of the assembled table uses the standard signed team dispatcher. -/
theorem fetch_row (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w (c.slots+1) 64) :
    fetch c.row pub macros s = c.program.fetch pub macros s := by
  cases h : (c.row s.pc).2 <;> simp [fetch, fetchLine, Code.program, TeamOpcode.Program.fetch, h]
  all_goals first | rfl | (split <;> rename_i he <;> simp [he])

/-- Install a fixed continuation on every successful transition of a primitive
statement. No chronological memory event or private choice changes. -/
def resume (pc : Fin p) : TeamRAM.Instr w (Bank w) → TeamRAM.Instr w (TeamOpcode.State w p 64)
  | .accept => .accept
  | .reject => .reject
  | .localStep next b => .localStep ⟨pc, next⟩ b
  | .choose f => .choose fun b ↦ ⟨pc, f b⟩
  | .load a f => .load a fun v ↦ ⟨pc, f v⟩
  | .store a v s => .store a v ⟨pc, s⟩
  | .call a q run s => .call a q run ⟨pc, s⟩

/-- Installing the next PC preserves the requested memory operation. -/
theorem resume_action (pc : Fin p) (i : TeamRAM.Instr w (Bank w)) :
    (resume pc i).action = i.action := by cases i <;> rfl

/-- A resumed opcode carries exactly the same new bank and path sign. -/
theorem resume_advance (pc : Fin p) (i : TeamRAM.Instr w (Bank w))
    (bits : List Bool) (vs : List (Word w)) :
    (resume pc i).advance bits vs = (i.advance bits vs).map fun (s,b) ↦ (⟨pc,s⟩,b) := by
  cases i <;> cases bits <;> cases vs <;>
    simp [resume, TeamRAM.Instr.advance]
  all_goals first | rename_i tail; cases tail <;> rfl | split <;> simp_all [Function.comp_def]


/-- Fetching a primitive row gives its word operation with the linked continuation. -/
theorem fetch_atom (label : ℕ → Fin p) (pc start finish : ℕ) (c : Code)
    (hc : c.isAtom = true) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    fetchLine (c.emit label pc start finish) pub macros ⟨label pc,s⟩ =
      resume (label finish) (c.atom pub macros s) := by
  cases c <;> try contradiction
  case binary op d x y =>
    cases op <;> by_cases hz : s y = 0 <;>
      simp [Code.emit, Code.atom, fetchLine, TeamOpcode.enabled, TeamOpcode.permitted,
        TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.nextLog, Instr.run,
        TeamOpcode.State.logged, TeamOpcode.nativeAction, CallAction.mapState, Config.put,
        LogConfig.denote, resume, hz]
  all_goals
    simp [Code.emit, Code.atom, fetchLine, TeamOpcode.enabled, TeamOpcode.permitted,
      TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.nextLog, Instr.run,
      TeamOpcode.State.logged, TeamOpcode.nativeAction, CallAction.mapState, Config.put,
      LogConfig.denote, resume]

/-- The equality test changes only the program counter. -/
theorem fetch_jumpEq (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) (x y : Reg) :
    fetchLine (.jumpEq x y a b, .native) pub macros ⟨pc,s⟩ =
      .localStep ⟨if s x = s y then a else b, s⟩ .plus := by
  rfl

/-- The unsigned less-than test changes only the program counter. -/
theorem fetch_jumpLt (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) (x y : Reg) :
    fetchLine (.jumpLt x y a b, .native) pub macros ⟨pc,s⟩ =
      .localStep ⟨if s x < s y then a else b, s⟩ .plus := by
  rfl

/-- A guess chooses one of two fixed destinations, preserving the registers. -/
theorem fetch_choose (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) :
    fetchLine (.choose a b, .native) pub macros ⟨pc,s⟩ =
      .choose fun v ↦ ⟨if v then a else b, s⟩ := by rfl

/-- All fetched rows in the fragment's interval are the fixed rows emitted
for this fragment, including the jump to its enclosing continuation. -/
def Contains (rows : Fin p → Line p) (label : ℕ → Fin p) (start finish : ℕ) (c : Code) : Prop :=
  ∀ i, start ≤ i → i < start+c.slots → rows (label i) = c.emit label i start finish

private theorem NativePrefix.jump {S : Type*} {P : S → TeamRAM.Instr w S} {s m q es z mz}
    (hp : P s = .localStep q .plus) (tail : NativePrefix P q m es z mz) :
    NativePrefix P s m (tick w :: es) z mz :=
  .cons (by rw [hp]; rfl) (by rw [hp]; rfl) tail

private theorem NativePrefix.guess {S : Type*} {P : S → TeamRAM.Instr w S} {s m f es z mz} (b : Bool)
    (hp : P s = .choose f) (tail : NativePrefix P (f b) m es z mz) :
    NativePrefix P s m (choiceTick w b :: es) z mz :=
  .cons (by rw [hp]; rfl) (by rw [hp]; rfl) tail

/-- The true branch occupies the interval immediately after its test. -/
theorem Contains.forkLeft {rows : Fin p → Line p} {label : ℕ → Fin p}
    {c a b : Code} {start finish : ℕ} (hc : Contains rows label start finish c)
    (size : c.slots = 1 + a.slots + b.slots)
    (emit : ∀ i, start < i → i < start+1+a.slots →
      c.emit label i start finish = a.emit label i (start+1) finish) :
    Contains rows label (start+1) finish a := by
  intro i hlo hhi
  exact (hc i (by omega) (by omega)).trans (emit i (by omega) hhi)

/-- The false branch follows the test and the entire true branch. -/
theorem Contains.forkRight {rows : Fin p → Line p} {label : ℕ → Fin p}
    {c a b : Code} {start finish : ℕ} (hc : Contains rows label start finish c)
    (size : c.slots = 1 + a.slots + b.slots)
    (emit : ∀ i, start < i → start+1+a.slots ≤ i →
      c.emit label i start finish = b.emit label i (start+1+a.slots) finish) :
    Contains rows label (start+1+a.slots) finish b := by
  intro i hlo hhi
  exact (hc i (by omega) (by omega)).trans (emit i (by omega) hlo)

/-- Fetch the entry of a fragment from the containing table. -/
theorem fetch_entry {rows : Fin p → Line p} {label : ℕ → Fin p} {start finish : ℕ}
    {c : Code} (hc : Contains rows label start finish c) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    fetch rows pub macros ⟨label start,s⟩ =
      fetchLine (c.emit label start start finish) pub macros ⟨label start,s⟩ := by
  exact congrArg (fun l ↦ fetchLine l pub macros ⟨label start,s⟩)
    (hc start le_rfl (Nat.lt_add_of_pos_right c.slots_pos))

/-- Every normal structured execution is the actual word-ISA path in any
instruction table that contains the fragment at the given interval. -/
theorem Runs.nativePrefix {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (rows : Fin p → Line p) (label : ℕ → Fin p) {start finish : ℕ}
    (hc : Contains rows label start finish c) :
    NativePrefix (fetch rows pub macros) ⟨label start,s⟩ m es ⟨label finish,t⟩ mt := by
  induction run generalizing start finish with
  | @atom c s m a s' sign bits atomic action advance =>
    have hf := (fetch_entry hc pub macros s).trans
      (fetch_atom label start start finish c atomic pub macros s)
    exact .cons (by rw [hf, resume_action, action])
      (by rw [hf, resume_advance, advance]; rfl) (.nil ..)
  | @seq a b s m es s' m' fs t mt first second ih₁ ih₂ =>
    have left : Contains rows label start (start+a.slots) a := by
      intro i hi hj
      rw [hc i hi (by simp only [Code.slots]; omega)]
      simp [Code.emit, hj]
    have right : Contains rows label (start+a.slots) finish b := by
      intro i hi hj
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp [Code.emit, not_lt.mpr hi]
    exact (ih₁ left).append (ih₂ right)
  | @ifEq x y a b s m es t mt branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    by_cases hbit : s x = s y
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hbit, ite_true] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_true] using hf
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [hbit, ite_false] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_false] using hf
  | @ifLt x y a b s m es t mt branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    by_cases hbit : s x < s y
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hbit, ite_true] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_true] using hf
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [hbit, ite_false] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_false] using hf
  | @choose a b s m es t mt bit branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
    by_cases hb : bit = true
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hb, ite_true] at ih
      apply NativePrefix.guess bit hf
      simpa only [hb, ite_true] using ih child
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp [hb] at ih
      apply NativePrefix.guess bit hf
      simpa [hb] using ih child
  | @whileDone x y body s m h =>
    have hf := fetch_entry hc pub macros s
    apply NativePrefix.jump _ (.nil ..)
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_right h] using hf
  | @whileStep x y body s m es s' m' fs t mt guard first loop ih₁ ih₂ =>
    have child : Contains rows label (start+1) start body := by
      intro i hlo hhi
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
    apply NativePrefix.jump _ ((ih₁ child).append (ih₂ hc))
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s

/-- Closing the emitted top-level table at its accepting continuation gives
exactly the events and private choices of the structured execution. -/
theorem Runs.execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have pref := run.nativePrefix c.row lab hc
  rw [show fetch c.row pub macros = c.program.fetch pub macros by funext q; exact fetch_row c pub macros q] at pref
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  have atLast : lab c.slots = Fin.last c.slots := Fin.ext (by simp [lab])
  rw [atZero, atLast] at pref
  exact pref.execute (c.fetch_finish pub macros t)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAInverse.lean
section

/-!
# Inverting the signed instruction table

Every accepting path from an assembled fragment either reaches an explicit
accept inside that fragment or returns normally and accepts in the continuation.
The decomposition retains the entire chronological trace, including private choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w p : ℕ}

/-- A structured path that stops inside a fragment at an explicit accept instruction. -/
inductive EarlyAccept {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) :
    Code → Bank w → Memory w → List (TeamRAM.Event w) → Prop where
  | accept {s m} : EarlyAccept pub macros .accept s m []
  | seqLeft {a b s m es} (h : EarlyAccept pub macros a s m es) :
      EarlyAccept pub macros (.seq a b) s m es
  | seqRight {a b s m es t mt fs} (r : Runs pub macros a s m es t mt)
      (h : EarlyAccept pub macros b t mt fs) : EarlyAccept pub macros (.seq a b) s m (es ++ fs)
  | ifEq {x y a b s m es} (h : EarlyAccept pub macros (if s x = s y then a else b) s m es) :
      EarlyAccept pub macros (.ifEq x y a b) s m (tick w :: es)
  | ifLt {x y a b s m es} (h : EarlyAccept pub macros (if s x < s y then a else b) s m es) :
      EarlyAccept pub macros (.ifLt x y a b) s m (tick w :: es)
  | choose {a b s m es} (bit : Bool)
      (h : EarlyAccept pub macros (if bit then a else b) s m es) :
      EarlyAccept pub macros (.choose a b) s m (choiceTick w bit :: es)
  | whileBody {x y a s m es} (guard : s x < s y) (h : EarlyAccept pub macros a s m es) :
      EarlyAccept pub macros (.whileLt x y a) s m (tick w :: es)
  | whileNext {x y a s m es t mt fs} (guard : s x < s y)
      (r : Runs pub macros a s m es t mt) (h : EarlyAccept pub macros (.whileLt x y a) t mt fs) :
      EarlyAccept pub macros (.whileLt x y a) s m (tick w :: (es ++ fs))

/-- A fragment whose successful paths can only leave by normal return. -/
def Code.withoutAccept : Code → Bool
  | .accept => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.withoutAccept && b.withoutAccept
  | .whileLt _ _ a => a.withoutAccept
  | _ => true

/-- Successful early termination requires an explicit accept somewhere in the fragment. -/
theorem EarlyAccept.containsAccept {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es} (h : EarlyAccept pub macros c s m es) : c.withoutAccept = false := by
  induction h with
  | accept => rfl
  | seqLeft _ ih | seqRight _ _ ih | whileBody _ _ ih =>
    simp [Code.withoutAccept, ih]
  | whileNext _ _ _ ih => exact ih
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    split at ih <;> simp [Code.withoutAccept, ih]

/-- An accepting native trace with every previous word recovered from memory. -/
private abbrev Path {S : Type*} (P : S → TeamRAM.Instr w S) (s : S) (m : Memory w)
    (es : List (TeamRAM.Event w)) := TeamRAM.Local P s es ∧ TeamRAM.Correct m es

private theorem Path.halt {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (ha : P s = .accept) : es = [] := by
  cases es with
  | nil => rfl
  | cons e es => simpa [TeamRAM.Local, ha, TeamRAM.Instr.action] using h.1

private theorem Path.reject {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (ha : P s = .reject) : False := by
  cases es <;> simpa [TeamRAM.Local, ha, TeamRAM.Instr.action] using h.1

private theorem Path.uncons {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (hne : P s ≠ .accept) :
    ∃ a bits next sign fs, (P s).action = some a ∧
      (P s).advance bits (TeamRAM.previous m a) = some (next, sign) ∧
      Path P next (TeamRAM.afterAction m a) fs ∧ es = ⟨a, TeamRAM.previous m a, bits, sign⟩ :: fs := by
  cases es with
  | nil => exact (hne h.1).elim
  | cons e es =>
    obtain ⟨ha, next, hn, hl⟩ := h.1
    obtain ⟨ho, hm⟩ := h.2
    rcases e with ⟨a,vs,bs,sg⟩
    change vs = TeamRAM.previous m a at ho
    subst vs
    exact ⟨a,bs,next,sg,es,ha,hn,⟨hl,hm⟩,rfl⟩

private theorem Path.jump {S : Type*} {P : S → TeamRAM.Instr w S} {s m es next}
    (h : Path P s m es) (hp : P s = .localStep next .plus) :
    ∃ fs, es = tick w :: fs ∧ Path P next m fs := by
  obtain ⟨a,bits,t,sign,fs,ha,hn,ht,rfl⟩ := h.uncons (by simp [hp])
  rw [hp] at ha hn
  have := Option.some.inj ha
  subst a
  cases bits <;> simp [TeamRAM.Instr.advance, TeamRAM.previous] at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact ⟨fs,rfl,ht⟩

private theorem Path.guess {S : Type*} {P : S → TeamRAM.Instr w S} {s m es} {next : Bool → S}
    (h : Path P s m es) (hp : P s = .choose next) :
    ∃ b fs, es = choiceTick w b :: fs ∧ Path P (next b) m fs := by
  obtain ⟨a,bits,t,sign,fs,ha,hn,ht,rfl⟩ := h.uncons (by simp [hp])
  rw [hp] at ha hn
  have := Option.some.inj ha
  subst a
  cases bits with
  | nil => simp [TeamRAM.Instr.advance] at hn
  | cons b bs =>
    cases bs <;> simp [TeamRAM.Instr.advance, TeamRAM.previous] at hn
    obtain ⟨rfl,rfl⟩ := hn
    exact ⟨b,fs,rfl,ht⟩

/-- Either a fragment reaches an explicit accepting instruction or its normal
trace ends at the prescribed continuation, where the remaining native trace accepts. -/
private def Parsed (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (P : TeamOpcode.State w p 64 → TeamRAM.Instr w (TeamOpcode.State w p 64))
    (finish : Fin p) (c : Code) (s : Bank w) (m : Memory w) (es : List (TeamRAM.Event w)) :=
  EarlyAccept pub macros c s m es ∨ ∃ gs t mt fs, es = gs ++ fs ∧
    Runs pub macros c s m gs t mt ∧ Path P ⟨finish,t⟩ mt fs

private theorem Parsed.wrap {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {P : TeamOpcode.State w p 64 → TeamRAM.Instr w (TeamOpcode.State w p 64)}
    {finish c d s m z mz es} (h : Parsed pub macros P finish c s m es)
    (front : List (TeamRAM.Event w))
    (early : ∀ {gs}, EarlyAccept pub macros c s m gs → EarlyAccept pub macros d z mz (front ++ gs))
    (normal : ∀ {gs t mt}, Runs pub macros c s m gs t mt → Runs pub macros d z mz (front ++ gs) t mt) :
    Parsed pub macros P finish d z mz (front ++ es) := by
  rcases h with ha | ⟨gs,t,mt,fs,rfl,hr,hp⟩
  · exact .inl (early ha)
  · exact .inr ⟨front ++ gs,t,mt,fs,List.append_assoc .. |>.symm,normal hr,hp⟩

private theorem atom_ne_accept {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (s : Bank w) (h : c.isAtom = true) (pc : Fin p) :
    resume pc (c.atom pub macros s) ≠ .accept := by
  cases c <;> try contradiction
  case binary op d x y =>
    by_cases bad : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [Code.atom, bad, resume]
  all_goals simp [Code.atom, resume]

private theorem parseAtom {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {rows : Fin p → Line p} {label : ℕ → Fin p} {start finish : ℕ}
    {c : Code} {s m es} (hc : Contains rows label start finish c)
    (ha : c.isAtom = true) (path : Path (fetch rows pub macros) ⟨label start,s⟩ m es) :
    Parsed pub macros (fetch rows pub macros) (label finish) c s m es := by
  have hf := (fetch_entry hc pub macros s).trans
    (fetch_atom label start start finish c ha pub macros s)
  obtain ⟨act,bits,z,sign,fs,hact,hstep,ht,rfl⟩ :=
    path.uncons (hf ▸ atom_ne_accept s ha _)
  rw [hf, resume_action] at hact
  rw [hf, resume_advance, Option.map_eq_some_iff] at hstep
  obtain ⟨⟨t,sg⟩,hadv,he⟩ := hstep
  cases he
  exact .inr ⟨[_],t,_,fs,rfl,.atom ha hact hadv,ht⟩

private theorem parse {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {rows : Fin p → Line p} {label : ℕ → Fin p} (k : ℕ) :
    ∀ {c : Code} {start finish : ℕ} {s : Bank w} {m es},
      es.length + c.slots = k → Contains rows label start finish c →
      Path (fetch rows pub macros) ⟨label start,s⟩ m es →
      Parsed pub macros (fetch rows pub macros) (label finish) c s m es := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c start finish s m es hk hc hp
    by_cases hatom : c.isAtom = true
    · exact parseAtom hc hatom hp
    cases c <;> try contradiction
    case accept =>
      have hf : fetch rows pub macros ⟨label start,s⟩ = .accept := fetch_entry hc pub macros s
      obtain rfl := hp.halt hf
      exact .inl .accept
    case reject =>
      have hf : fetch rows pub macros ⟨label start,s⟩ = .reject := fetch_entry hc pub macros s
      exact (hp.reject hf).elim
    case seq a b =>
      have hca : Contains rows label start (start+a.slots) a := by
        intro i hi hj
        rw [hc i hi (by simp only [Code.slots]; omega)]
        simp [Code.emit, hj]
      have hcb : Contains rows label (start+a.slots) finish b := by
        intro i hi hj
        rw [hc i (by omega) (by simp only [Code.slots]; omega)]
        simp [Code.emit, not_lt.mpr hi]
      simp only [Code.slots] at hk
      have hleft := ih _ (by have := b.slots_pos; omega) rfl hca hp
      rcases hleft with early | ⟨gs,t,mt,fs,rfl,hr,hp'⟩
      · exact .inl (.seqLeft early)
      · have hright := ih _ (by simp only [List.length_append] at hk; have := a.slots_pos; omega)
          rfl hcb hp'
        exact hright.wrap gs (.seqRight hr ·) (.seq hr ·)
    case ifEq x y a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if s x = s y then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb, ite_false] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [tick w] (.ifEq ·) (.ifEq ·)
    case ifLt x y a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if s x < s y then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb, ite_false] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [tick w] (.ifLt ·) (.ifLt ·)
    case choose a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
      obtain ⟨bit,fs,rfl,ht⟩ := hp.guess hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if bit then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [choiceTick w bit] (.choose bit ·) (.choose bit ·)
    case whileLt x y body =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpLt pub macros (label start) (label (start+1)) (label finish) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      by_cases guard : s x < s y
      · simp only [guard, ite_true] at ht
        have child : Contains rows label (start+1) start body := by
          intro i hlo hhi
          rw [hc i (by omega) (by simp only [Code.slots]; omega)]
          simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
        have bodyPath := ih _ (by simp only [List.length_cons, Code.slots] at hk; omega) rfl child ht
        rcases bodyPath with early | ⟨gs,t,mt,fs',rfl,hr,hp'⟩
        · exact .inl (.whileBody guard early)
        · have loopPath := ih _ (by simp only [List.length_cons, List.length_append] at hk; omega)
            rfl hc hp'
          exact loopPath.wrap (tick w :: gs) (.whileNext guard hr ·) (.whileStep guard hr ·)
      · simp only [guard, ite_false] at ht
        exact .inr ⟨[tick w],s,m,fs,rfl,.whileDone guard,ht⟩

/-- An accepting native execution is either an early structured accept or a full
structured run to the table's accepting continuation. The event choices are the
exact supplied choice tape. -/
theorem Code.of_execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m bits es}
    (he : TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es) :
    (EarlyAccept pub macros c s m es ∨ ∃ t mt, Runs pub macros c s m es t mt) ∧
      es.map TeamRAM.Event.choices = bits := by
  obtain ⟨hl,hm,hbits⟩ := TeamRAM.execute_spec he
  refine ⟨?_, hbits⟩
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  have atLast : lab c.slots = Fin.last c.slots := Fin.ext (by simp [lab])
  have fetchEq : fetch c.row pub macros = c.program.fetch pub macros := by
    funext q
    exact fetch_row c pub macros q
  have hp : Path (fetch c.row pub macros) ⟨lab 0,s⟩ m es := by
    rw [fetchEq, atZero]; exact ⟨hl,hm⟩
  rcases parse _ rfl hc hp with early | ⟨gs,t,mt,fs,rfl,hr,ht⟩
  · exact .inl early
  · obtain rfl := ht.halt (by rw [fetchEq,atLast]; exact c.fetch_finish pub macros t)
    exact .inr ⟨t,mt,by simpa using hr⟩

/-- For a table with only fall-through success, native acceptance coincides with
structured execution at exactly the given sequence of private choices. -/
theorem Code.execute_iff_runs {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (hc : c.withoutAccept = true) {s : Bank w} {m bits es} :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  constructor
  · intro he
    obtain ⟨early | h, hbits⟩ := of_execute he
    · simp [early.containsAccept] at hc
    · exact ⟨h,hbits⟩
  · rintro ⟨⟨t,mt,h⟩, rfl⟩
    exact h.execute


private theorem Path.prepend {S : Type*} {P : S → TeamRAM.Instr w S} {s m gs t mt fs}
    (head : NativePrefix P s m gs t mt) (tail : Path P t mt fs) : Path P s m (gs ++ fs) := by
  induction head with
  | nil => exact tail
  | cons ha hn _ ih => exact ⟨⟨ha,_,hn,(ih tail).1⟩,rfl,(ih tail).2⟩

private theorem Path.consJump {S : Type*} {P : S → TeamRAM.Instr w S} {s m q es}
    (hp : P s = .localStep q .plus) (tail : Path P q m es) : Path P s m (tick w :: es) :=
  ⟨⟨by rw [hp]; rfl, q, by rw [hp]; rfl, tail.1⟩,rfl,tail.2⟩

private theorem Path.consGuess {S : Type*} {P : S → TeamRAM.Instr w S} {s m f es} (b : Bool)
    (hp : P s = .choose f) (tail : Path P (f b) m es) : Path P s m (choiceTick w b :: es) :=
  ⟨⟨by rw [hp]; rfl, f b, by rw [hp]; rfl, tail.1⟩,rfl,tail.2⟩

private theorem EarlyAccept.path {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es} (h : EarlyAccept pub macros c s m es)
    (rows : Fin p → Line p) (label : ℕ → Fin p) {start finish : ℕ}
    (hc : Contains rows label start finish c) : Path (fetch rows pub macros) ⟨label start,s⟩ m es := by
  induction h generalizing start finish with
  | @accept s m => exact ⟨fetch_entry hc pub macros s,trivial⟩
  | @seqLeft a b s m es early ih =>
    apply ih (finish := start+a.slots)
    intro i hi hj
    rw [hc i hi (by simp only [Code.slots]; omega)]
    simp [Code.emit, hj]
  | @seqRight a b s m es t mt fs r early ih =>
    have hca : Contains rows label start (start+a.slots) a := by
      intro i hi hj
      rw [hc i hi (by simp only [Code.slots]; omega)]
      simp [Code.emit, hj]
    apply Path.prepend (r.nativePrefix rows label hca) (ih (finish := finish) _)
    intro i hi hj
    rw [hc i (by omega) (by simp only [Code.slots]; omega)]
    simp [Code.emit, not_lt.mpr hi]
  | @ifEq x y a b s m es early ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    apply Path.consJump hf
    by_cases hbit : s x = s y
    · simp only [hbit, ite_true] at ih ⊢
      exact ih (hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi]))
    · simp only [hbit, ite_false] at ih ⊢
      exact ih (hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)]))
  | @ifLt x y a b s m es early ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    apply Path.consJump hf
    by_cases hbit : s x < s y
    · simp only [hbit, ite_true] at ih ⊢
      exact ih (hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi]))
    · simp only [hbit, ite_false] at ih ⊢
      exact ih (hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)]))
  | @choose a b s m es bit early ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
    apply Path.consGuess bit hf
    by_cases hbit : bit = true
    · simp only [hbit, ite_true] at ih ⊢
      exact ih (hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi]))
    · simp only [hbit] at ih ⊢
      exact ih (hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)]))
  | @whileBody x y a s m es guard early ih =>
    refine Path.consJump (q := ⟨label (start+1),s⟩) ?_ ?_
    · simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s
    apply ih (finish := start)
    intro i hlo hhi
    rw [hc i (by omega) (by simp only [Code.slots]; omega)]
    simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
  | @whileNext x y a s m es t mt fs guard r early ih =>
    have child : Contains rows label (start+1) start a := by
      intro i hlo hhi
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
    apply Path.consJump _ ((ih hc).prepend (r.nativePrefix rows label child))
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s

/-- An explicit structured accepting halt gives a successful native execution
on the entire tape of recorded ordinary and private choices. -/
theorem EarlyAccept.execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m es} (h : EarlyAccept pub macros c s m es) :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have hp := h.path c.row lab hc
  have fetchEq : fetch c.row pub macros = c.program.fetch pub macros := by
    funext q
    exact fetch_row c pub macros q
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  rw [fetchEq, atZero] at hp
  exact TeamRAM.execute_iff.mpr ⟨hp.1,hp.2,rfl⟩

/-- Complete native accepting trace correspondence, including early accepting
halts and implicit acceptance on returning to the top-level continuation. -/
theorem Code.execute_iff {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m bits es} :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (EarlyAccept pub macros c s m es ∨ ∃ t mt, Runs pub macros c s m es t mt) ∧
        es.map TeamRAM.Event.choices = bits := by
  refine ⟨of_execute, ?_⟩
  rintro ⟨early | ⟨t,mt,normal⟩,rfl⟩
  · exact early.execute
  · exact normal.execute

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISADeterministic.lean
section

/-! # Unique execution of deterministic structured instruction fragments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- These fragments contain neither a private call nor a branch guess. -/
def Code.deterministic : Code → Bool
  | .choose .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b => a.deterministic && b.deterministic
  | .whileLt _ _ a => a.deterministic
  | _ => true

private theorem deterministic_atom_bits {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {v : List (Word w)} {z : TeamRAM.Sign}
    (h : c.deterministic = true) (ha : (c.atom pub macros s).advance bs v = some (t,z)) : bs = [] := by
  by_contra hn
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil hn
  cases c <;> simp [Code.atom, TeamRAM.Instr.advance, Code.deterministic] at h ha
  case binary op dst x y =>
    by_cases hz : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [hz] at ha

/-- The full event trace and both return values of deterministic assembly are unique.
The claim includes loops whose bounds are held in registers. -/
theorem Runs.unique_of_deterministic {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true)
    {fs u mu} (r' : Runs pub macros c s m fs u mu) : es = fs ∧ t = u ∧ mt = mu := by
  induction r generalizing fs u mu with
  | @atom c s m a t z bs atomic action advance =>
    cases r' with
    | @atom _ _ _ a' t' z' bs' _ action' advance' =>
      have he := Option.some.inj (action.symm.trans action')
      subst a'
      have hb := deterministic_atom_bits hc advance
      have hb' := deterministic_atom_bits hc advance'
      subst bs
      subst bs'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (advance.symm.trans advance'))
      exact ⟨rfl,rfl,rfl⟩
    | _ => contradiction
  | seq first second ih₁ ih₂ =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | seq a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ hd a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ he b
      exact ⟨rfl,rfl,rfl⟩
  | ifEq branch ih =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | ifEq other =>
      obtain ⟨rfl,rfl,rfl⟩ := ih (by split <;> assumption) other
      exact ⟨rfl,rfl,rfl⟩
  | ifLt branch ih =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | ifLt other =>
      obtain ⟨rfl,rfl,rfl⟩ := ih (by split <;> assumption) other
      exact ⟨rfl,rfl,rfl⟩
  | choose => contradiction
  | whileDone guard =>
    cases r' with
    | atom ha _ _ => cases ha
    | whileDone => exact ⟨rfl,rfl,rfl⟩
    | whileStep => contradiction
  | whileStep guard first next ih₁ ih₂ =>
    cases r' with
    | atom ha _ _ => cases ha
    | whileDone => contradiction
    | whileStep _ a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ hc a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ hc b
      exact ⟨rfl,rfl,rfl⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISANatural.lean
section

/-! # Natural address arithmetic on read-only signed team instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Integer results of the five unsigned address arithmetic operations. -/
def addressOp : BinaryOp → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | _, _, _ => 0

/-- Arithmetic bounds ensuring that the actual operation has its ordinary
natural value, including a nonzero divisor for division and remainder. -/
def addressOpFits (w : ℕ) : BinaryOp → ℕ → ℕ → Prop
  | .add, x, y => x + y < 2^w
  | .sub, x, y => y ≤ x
  | .mul, x, y => x * y < 2^w
  | .div, _, y | .mod, _, y => 0 < y
  | _, _, _ => False

/-- Natural interpretation of a loop-free read-only fragment. Its bounds
are checked separately by `Code.safeReadOnly`. -/
def Code.evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) : Code → (Reg → ℕ) → Reg → ℕ
  | .nop, s => s
  | .constant d v, s => Function.update s d v.val
  | .publicWord d i, s => Function.update s d (pub i)
  | .copy d i, s => Function.update s d (s i)
  | .binary op d x y, s => Function.update s d (addressOp op (s x) (s y))
  | .load d a, s => Function.update s d (mem (s a))
  | .seq a b, s => b.evalNat pub mem (a.evalNat pub mem s)
  | .ifLt x y a b, s => if s x < s y then a.evalNat pub mem s else b.evalNat pub mem s
  | .ifEq x y a b, s => if s x = s y then a.evalNat pub mem s else b.evalNat pub mem s
  | _, s => s

/-- Every arithmetic instruction reached by this fragment fits its word, every
divisor is positive, and the fragment uses only the address-calculation opcodes. -/
def Code.safeReadOnly (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Code → (Reg → ℕ) → Prop
  | .nop, _ | .publicWord .., _ | .load .., _ | .copy .., _ => True
  | .constant _ v, _ => v.val < 2^w
  | .binary op _ x y, s => addressOpFits w op (s x) (s y)
  | .seq a b, s => a.safeReadOnly w pub mem s ∧ b.safeReadOnly w pub mem (a.evalNat pub mem s)
  | .ifLt x y a b, s => if s x < s y then a.safeReadOnly w pub mem s else b.safeReadOnly w pub mem s
  | .ifEq x y a b, s => if s x = s y then a.safeReadOnly w pub mem s else b.safeReadOnly w pub mem s
  | _, _ => False

/-- Numeric readings of a finite word array. -/
def readings {ι : Type*} {w : ℕ} (s : ι → Word w) (i : ι) : ℕ := (s i).val

private theorem readings_update {ι : Type*} [DecidableEq ι] {w : ℕ}
    (s : ι → Word w) (i : ι) (v : Word w) :
    readings (Function.update s i v) = Function.update (readings s) i v.val := by
  funext j
  by_cases h : j = i <;> simp [readings, h]

private theorem eval_addressOp {w : ℕ} {op : BinaryOp} (x y : Word w)
    (h : addressOpFits w op x.val y.val) :
    (op.eval x y).val = addressOp op x.val y.val ∧ ¬ ((op = .div ∨ op = .mod) ∧ y = 0) := by
  cases op <;> simp_all [addressOpFits, addressOp, BinaryOp.eval]
  · exact Nat.mod_eq_of_lt h
  · exact Fin.sub_val_of_le h
  · exact Nat.mod_eq_of_lt h
  · exact ⟨Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt), fun he => by simp [he] at h⟩
  · exact ⟨Nat.mod_eq_of_lt ((Nat.mod_lt _ h).trans y.isLt), fun he => by simp [he] at h⟩

/-- Cost at the actual burst accounting rate of the paper. -/
abbrev traceCost {w : ℕ} (es : List (TeamRAM.Event w)) : ℕ :=
  VPVNP.RAMBuckets.cost (fun e : TeamRAM.Event w ↦ e.action.extra) es

/-- The unsigned, read-only straight-line evaluator executes on the physical bank
and true memory with at most one tick per code slot. Its returned word values
are exactly those of the unbounded interpretation. -/
theorem Code.runReadOnly {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧
      readings t = c.evalNat (readings pub) (readings m) (readings s) := by
  induction c generalizing s with
  | nop =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | constant d v =>
    refine ⟨_,_,Runs.localStep m rfl rfl,le_rfl,?_⟩
    rw [readings_update]
    simp only [evalNat, Fin.val_ofNat, Nat.mod_eq_of_lt safe]
  | publicWord d i | copy d i =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,readings_update ..⟩
  | load d a => exact ⟨_,_,Runs.load pub macros d a s m,le_rfl,readings_update ..⟩
  | binary op d x y =>
    obtain ⟨hv,hn⟩ := eval_addressOp (s x) (s y) safe
    refine ⟨_,Function.update s d (op.eval (s x) (s y)),Runs.localStep m (by rfl) (by simp [Code.atom, hn]),le_rfl,?_⟩
    rw [readings_update, hv]
    rfl
  | seq a b iha ihb =>
    obtain ⟨es,t,r,hc,hr⟩ := iha s safe.1
    obtain ⟨fs,u,r',hc',hu⟩ := ihb t (hr ▸ safe.2)
    refine ⟨_,u,r.seq r',?_,?_⟩
    · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hc hc')
    · simpa only [Code.evalNat, ← hr] using hu
  | ifLt x y a b iha ihb =>
    by_cases guard : s x < s y
    · have hg : readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : ¬ readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | ifEq x y a b iha ihb =>
    by_cases guard : s x = s y
    · have hg : readings s x = readings s y := congrArg Fin.val guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : readings s x ≠ readings s y := fun he => guard (Fin.ext he)
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | _ => exact safe.elim

/-- A read-only calculation changes none of the registers below a given boundary. -/
def Code.protects (lo : ℕ) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (lo ≤ d.val)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.protects lo && b.protects lo
  | _ => true

/-- Protected register values survive address evaluation, independently of all
the loaded words and the path of the conditionals. -/
theorem Code.evalNat_protected (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    {lo : ℕ} (hc : c.protects lo = true) (i : Reg) (hi : i.val < lo) :
    c.evalNat pub mem s i = s i := by
  induction c generalizing s with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha s ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.evalNat]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    have hd : lo ≤ d.val := of_decide_eq_true hc
    exact Function.update_of_ne (fun he => by subst i; omega) ..
  | _ => rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAAddress.lean
section

/-!
# Physical address fragments of the fixed team evaluator

The frame carries the local team number, processor count and field widths.
The first private word of each processor is its literal. Exterior fields are
listed by increasing partner, with the local team omitted. The extra pin field
follows them. A physical block concatenates the `ℓlink` bits of each processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Address of flat block position in the actual initialization memory. -/
def physicalBitAddress (team teams literal link partner pos : ℕ) : ℕ :=
  let stride := 2*literal + (teams-1)*link
  let rank := if partner < team then partner else partner-1
  pos/link * stride + literal + rank*link + pos%link

/-- The processor and offset are the quotient and remainder in a nonempty block.
The address stays inside the exterior part of this processor's input. -/
theorem physicalBitAddress_bounds {team teams literal link partner pos processors : ℕ}
    (ht : team < teams) (hp : partner < teams) (hd : partner ≠ team) (hl : 0 < link)
    (hpos : pos < processors*link) :
    let stride := 2*literal + (teams-1)*link
    pos/link < processors ∧ pos/link*stride + literal ≤ physicalBitAddress team teams literal link partner pos ∧
    physicalBitAddress team teams literal link partner pos < pos/link*stride + literal + (teams-1)*link := by
  have hrank : (if partner < team then partner else partner-1) < teams-1 := by split <;> omega
  have hr := Nat.mod_lt pos hl
  have hh := Nat.mul_le_mul_right link (Nat.succ_le_of_lt hrank)
  rw [Nat.succ_mul] at hh
  dsimp only [physicalBitAddress]
  exact ⟨(Nat.div_lt_iff_lt_mul hl).mpr hpos, by omega, by omega⟩

/-- Input registers 30 and 31 name the physical partner and flat block position.
The emitted instructions return the true shared-memory bit address in register
48. Registers 0 through 29 are preserved. -/
def physicalAddress : Code := .block [
  readFrame 36 62 63 0, readFrame 37 62 63 1,
  readFrame 38 62 63 4, readFrame 39 62 63 3,
  .constant 51 1, .constant 52 2,
  .binary .sub 53 37 51, .binary .mul 53 53 38,
  .binary .mul 54 39 52, .binary .add 53 53 54,
  .binary .div 48 31 38, .binary .mul 48 48 53, .binary .add 48 48 39,
  .ifLt 30 36 (.copy 54 30) (.binary .sub 54 30 51),
  .binary .mul 54 54 38, .binary .add 48 48 54,
  .binary .mod 54 31 38, .binary .add 48 48 54]

/-- Address of an oriented pair entry in a row-major public table. -/
def pairAddress (out first second teams base : Reg) : Code := .block [
  .binary .mul out first teams, .binary .add out out second, .binary .add out out base]

/-- Address of a three-index entry in a row-major public table. -/
def tripleAddress (out first second third teams base : Reg) : Code := .block [
  .binary .mul out first teams, .binary .add out out second, .binary .mul out out teams,
  .binary .add out out third, .binary .add out out base]

/-- Address of one two-hop leg. Inputs are endpoint, relay, opposite endpoint
and local quotient in registers 32–35. The calling team may be either endpoint
of the physical block. Register 48 is the returned word address. -/
def legAddress : Code := .block [
  readFrame 36 62 63 0, readFrame 37 62 63 1, readFrame 40 62 63 5,
  readFrame 41 62 63 18, readFrame 42 62 63 17,
  tripleAddress 46 32 33 34 37 42, .load 31 46, .binary .add 31 31 35,
  .binary .add 31 31 40,
  .ifLt 33 32 (.block [pairAddress 46 33 32 37 41, .load 47 46, .binary .add 31 31 47]) .nop,
  .ifEq 36 32 (.copy 30 33) (.copy 30 32), physicalAddress]

/-- Fixed-word code for the ordinal skip at one endpoint. -/
def skipRegister (value missing one : Reg) : Code :=
  .ifLt value missing .nop (.binary .add value value one)

/-- Endpoint-side address of ordinal `j` in the unordered demand list to the
partner team. Input registers are 30 (other endpoint) and 31 (ordinal).
The result is in register 48. Registers 0–29 are preserved. -/
def endpointAddress : Code := .block [
  readFrame 32 62 63 0, readFrame 37 62 63 1, .copy 34 30,
  .constant 51 1, .constant 52 2, .binary .sub 53 37 52,
  .binary .div 35 31 53, .binary .mod 33 31 53,
  .ifLt 32 34 (.block [skipRegister 33 32 51, skipRegister 33 34 51])
    (.block [skipRegister 33 34 51, skipRegister 33 32 51]),
  legAddress]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

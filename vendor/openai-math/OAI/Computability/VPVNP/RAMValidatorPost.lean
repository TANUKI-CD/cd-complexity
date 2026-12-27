-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.StructuredStackCount
import OAI.Computability.VPVNP.GradedComponents
import OAI.Computability.VPVNP.RAMTapeAddressLogStore
import OAI.Computability.VPVNP.FlatteningKronecker
import OAI.Computability.VPVNP.RAMTapeISASemantics
import OAI.Computability.VPVNP.RAMValidatorSuccessor
import Mathlib.Data.Fintype.Sigma
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.RAMTapeWordSimple
import Mathlib.Tactic.DeriveFintype
import OAI.Computability.VPVNP.LinearNormalizationTower

-- OAI/Computability/VPVNP/RAMTapePrivateISAKernels.lean
section

/-!
# Private load and store kernels in the RAM instruction bank

The log's ten native ports are installed in the architectural bank. A normal
completion returns directly to the caller with the two operand ports staged.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Scan the private log for a staged address. -/
def logLoad : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.loadCode Port.logPort .record (fun q => decide (q = .done))

/-- Add the staged address and value to the head of the private log. -/
def logStore : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.storeCode Port.logPort .readKey (fun q => decide (q = .done))

theorem logLoad_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a : Word w) :
    logLoad.Runs (AddressLog.loadCost a log) (stagedBank pub s reg log (wordBits a) [])
      (stagedBank pub s reg log (wordBits a) (wordBits (WriteLog.memory log a))) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.State => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.load_run a [] log)
  simpa only [logLoad, install_logBank, List.append_nil] using run

theorem logStore_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a v : Word w) :
    logStore.Runs (10 * w + 3) (stagedBank pub s reg log (wordBits a) (wordBits v))
      (stagedBank pub s reg ((a, v) :: log) (wordBits a) (wordBits v)) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.StoreState => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.store_run a v log)
  simpa only [logStore, install_logBank] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapePrivateISALoad.lean
section

/-!
# Lowering the private-load opcode to finite stack control

The first copy stages the complete address before the destination register is
overwritten. This also implements loads whose address and destination are the
same register. The write log is restored by its kernel and the two staging
ports are emptied before returning to the instruction dispatcher.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

/-- Stage the address before overwriting the destination, look it up in the private write log,
copy the result to the destination, and clear both staging stacks. -/
def loadPrivate (dst addr : Fin r) : FiniteRoutine (Port r k) :=
  (((loadOperand (.reg addr) (.logPort .query)).followedBy logLoad).followedBy
    (loadOperand (.logPort .out) (.reg dst))).followedBy
      ((clearPort (.logPort .query)).followedBy (clearPort (.logPort .out)))

theorem loadPrivate_run (dst addr : Fin r) (pub : Fin k → Word w) (s : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (loadPrivate dst addr).Runs (17*w + 8 + AddressLog.loadCost (reg addr) log)
      (bank pub s reg log) (bank pub s (Function.update reg dst (WriteLog.memory log (reg addr))) log) := by
  let a := reg addr
  let v := WriteLog.memory log a
  let reg' := Function.update reg dst v
  let stage := stagedBank pub s reg log
  let post := stagedBank pub s reg' log
  have address : (loadOperand (.reg addr) (.logPort .query)).Runs (7*w+3)
      (stage [] []) (stage (wordBits a) []) := by
    have h := loadOperand_runs (src := .reg addr) (dst := .logPort .query)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage [] []) rfl rfl
    change (loadOperand _ _).Runs (0 + 7*(wordBits a).length + 3) _
      (Function.update (stagedBank pub s reg log [] []) (.logPort .query) (wordBits a)) at h
    simpa only [Nat.zero_add, length_wordBits, stagedBank_update_query] using h
  have readValue : logLoad.Runs (AddressLog.loadCost a log) (stage (wordBits a) [])
      (stage (wordBits a) (wordBits v)) := logLoad_run pub s reg log a
  have writeReg : (loadOperand (.logPort .out) (.reg dst)).Runs (8*w+3)
      (stage (wordBits a) (wordBits v)) (post (wordBits a) (wordBits v)) := by
    have h := loadOperand_runs (src := .logPort .out) (dst := .reg dst)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage (wordBits a) (wordBits v)) rfl rfl
    change (loadOperand _ _).Runs ((wordBits (reg dst)).length + 7*(wordBits v).length + 3) _
      (Function.update (stagedBank pub s reg log (wordBits a) (wordBits v)) (.reg dst) (wordBits v)) at h
    rw [stagedBank_update_reg, length_wordBits, length_wordBits] at h
    exact (show w + 7*w + 3 = 8*w + 3 by omega) ▸ h
  have clearAddress : (clearPort (.logPort .query)).Runs (w+1)
      (post (wordBits a) (wordBits v)) (post [] (wordBits v)) := by
    have h := clearPort_runs (.logPort .query) (post (wordBits a) (wordBits v))
    change (clearPort _).Runs ((wordBits a).length + 1) _
      (Function.update (stagedBank pub s reg' log (wordBits a) (wordBits v)) (.logPort .query) []) at h
    simpa only [length_wordBits, stagedBank_update_query] using h
  have clearValue : (clearPort (.logPort .out)).Runs (w+1) (post [] (wordBits v)) (post [] []) := by
    have h := clearPort_runs (.logPort .out) (post [] (wordBits v))
    change (clearPort _).Runs ((wordBits v).length + 1) _
      (Function.update (stagedBank pub s reg' log [] (wordBits v)) (.logPort .out) []) at h
    simpa only [length_wordBits, stagedBank_update_out] using h
  have h := ((address.followedBy readValue).followedBy writeReg).followedBy (clearAddress.followedBy clearValue)
  rw [show (7*w+3+AddressLog.loadCost a log+(8*w+3))+(w+1+(w+1)) =
    17*w+8+AddressLog.loadCost a log by omega] at h
  simpa only [loadPrivate, stage, post, reg', a, v, stagedBank_empty] using h

/-- For an arbitrary private configuration the physical load realizes the
exact private continuation of the opcode. -/
theorem loadPrivate_config_run (dst addr : Fin r) (next : Fin p) (pub : Fin k → Word w)
    (c : LogConfig w p r) :
    ∃ c' : LogConfig w p r,
      (Instr.loadPrivate dst addr next).runLogged pub c = .localStep c' ∧
      (loadPrivate dst addr).Runs (17*w + 8 + AddressLog.loadCost (c.reg addr) c.writes)
        (configBank pub c) (configBank pub c') := by
  refine ⟨{c with pc := next, reg := Function.update c.reg dst (WriteLog.memory c.writes (c.reg addr))}, rfl, ?_⟩
  exact loadPrivate_run dst addr pub c.persistent c.reg c.writes

/-- Uniform bound in the width and number of writes. No step loops over the
numeric value of the address. -/
theorem loadPrivate_cost_le (a : Word w) (log : WriteLog w) :
    17*w + 8 + AddressLog.loadCost a log ≤ (13*w+6)*log.length + 24*w + 15 := by
  have h := AddressLog.loadCost_le a log
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapePrivateISAStore.lean
section

/-!
# A private store on the architectural stack bank

The instruction copies the address and the value from the architectural
registers, prepends their bits to the private log, and clears the two staging
ports. Since each operand copy restores its source, one register may supply
both operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Execute the private store with its two source registers fixed by the
instruction table. -/
def storePrivate (addr src : Fin r) : FiniteRoutine (Port r k) :=
  (loadOperand (.reg addr) (.logPort .query)).followedBy <|
    (loadOperand (.reg src) (.logPort .out)).followedBy <|
      logStore.followedBy <|
        (clearPort (.logPort .query)).followedBy (clearPort (.logPort .out))

/-- The newest write extends the private log and the instruction returns
with an empty workspace. The instruction count is independent of the old
log length and of the address stored in the register. -/
theorem storePrivate_run (addr src : Fin r) (pub : Fin k → Word w) (persistent : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (storePrivate (k := k) addr src).Runs (26 * w + 11)
      (bank pub persistent reg log)
      (bank pub persistent reg ((reg addr, reg src) :: log)) := by
  let a := reg addr
  let v := reg src
  let after := (a, v) :: log
  let staged := stagedBank pub persistent reg
  have h₁ := loadOperand_runs (src := Port.reg addr) (dst := .logPort .query)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log [] []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits a).length + 3) (staged log [] [])
    (Function.update (staged log [] []) (.logPort .query) (wordBits a)) at h₁
  simp only [staged, stagedBank_update_query, Nat.zero_add, length_wordBits] at h₁
  have h₂ := loadOperand_runs (src := Port.reg src) (dst := .logPort .out)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log (wordBits a) []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits v).length + 3) (staged log (wordBits a) [])
    (Function.update (staged log (wordBits a) []) (.logPort .out) (wordBits v)) at h₂
  simp only [staged, stagedBank_update_out, Nat.zero_add, length_wordBits] at h₂
  have h₃ := logStore_run pub persistent reg log a v
  have h₄ := clearPort_runs (Port.logPort .query) (staged after (wordBits a) (wordBits v))
  change (clearPort _).Runs ((wordBits a).length + 1) _
    (Function.update (staged after (wordBits a) (wordBits v)) (.logPort .query) []) at h₄
  simp only [staged, stagedBank_update_query, length_wordBits] at h₄
  have h₅ := clearPort_runs (Port.logPort .out) (staged after [] (wordBits v))
  change (clearPort _).Runs ((wordBits v).length + 1) _
    (Function.update (staged after [] (wordBits v)) (.logPort .out) []) at h₅
  simp only [staged, stagedBank_update_out, length_wordBits] at h₅
  have run := h₁.followedBy (h₂.followedBy (h₃.followedBy (h₄.followedBy h₅)))
  rw [show 7 * w + 3 + (7 * w + 3 + (10 * w + 3 + (w + 1 + (w + 1)))) = 26 * w + 11 by omega] at run
  simpa only [stagedBank_empty, storePrivate] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeISAPrepare.lean
section

/-!
# Compiling the deterministic work of every RAM instruction

Each fixed instruction selects one finite stack routine. Register operands are
copied before overwriting a destination. Conditional branches leave one test
bit. Operations handled by the outer call controller return immediately.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

/-- Compile the deterministic portion of an instruction, staging operands and leaving a
comparison bit for a conditional jump. -/
def prepare : Instr v p r k → FiniteRoutine (Port r k)
  | .constant dst val _ => loadLiteral val.val dst
  | .publicWord dst j _ => loadOperand (.pub j) (.reg dst)
  | .stateWord dst _ => loadOperand .persistent (.reg dst)
  | .copy dst src _ => if src = dst then FiniteRoutine.ret else loadOperand (.reg src) (.reg dst)
  | .binary op dst x y _ => binary op dst x y
  | .loadPrivate dst addr _ => loadPrivate dst addr
  | .storePrivate addr src _ => storePrivate addr src
  | .jumpEq x y _ _ => compareRegs .eq x y
  | .jumpLt x y _ _ => compareRegs .lt x y
  | _ => FiniteRoutine.ret

/-- Bank after the instruction’s local effects, with its jump-test bit placed on work stack
zero when applicable. -/
def preparedBank (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) : Stacks (Port r k) :=
  let s := configBank pub (post i pub c)
  match jumpTest i c with
  | none => s
  | some b => Function.update s (.work 0) [b]

private theorem loadReg_at (pub : Fin k → Word w) (c : LogConfig w p r) (src : Port r k) (dst : Fin r)
    (v : Word w) (hd : src ≠ .reg dst) (hs : copySafe src) (he : configBank pub c src = wordBits v) :
    (loadOperand src (.reg dst)).Runs (8*w + 3) (configBank pub c)
      (bank pub c.persistent (Function.update c.reg dst v) c.writes) := by
  have h := loadOperand_runs hd hs (by simp [copySafe]) (configBank pub c) rfl rfl
  rw [he] at h
  change (loadOperand src (.reg dst)).Runs ((wordBits (c.reg dst)).length + 7*(wordBits v).length+3)
    (configBank pub c) (Function.update (bank pub c.persistent c.reg c.writes) (.reg dst) (wordBits v)) at h
  rw [bank_updateReg, length_wordBits, length_wordBits] at h
  convert h using 1
  omega

/-- The dispatch bound is independent of register values, addresses, and
private branch choices. Each private load may inspect every prior write. -/
def prepareBound (width writes : ℕ) := 100 * (width + 1)^2 * (writes + 1)

private theorem basic_bound (w n : ℕ) : 100 * (w + 1)^2 ≤ prepareBound w n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem linear_bound (w n : ℕ) : 26*w+11 ≤ prepareBound w n :=
  (by nlinarith [Nat.zero_le (w^2)] : 26*w+11 ≤ 100*(w+1)^2).trans (basic_bound ..)

private theorem private_bound (a : Word w) (log : WriteLog w) :
    17*w+8+AddressLog.loadCost a log ≤ prepareBound w log.length := by
  apply (loadPrivate_cost_le a log).trans
  unfold prepareBound
  ring_nf
  omega

theorem prepare_runs (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    ∃ t ≤ prepareBound w c.writes.length, (prepare i).Runs t (configBank pub c) (preparedBank i pub c) := by
  have hlin := linear_bound w c.writes.length
  cases i with
  | constant dst val pc => exact ⟨_, by omega, loadLiteral_run ..⟩
  | publicWord dst j pc => exact ⟨_, by omega, loadReg_at pub c (.pub j) dst (pub j)
      (by simp) (by simp [copySafe]) rfl⟩
  | stateWord dst pc => exact ⟨_, by omega, loadReg_at pub c .persistent dst c.persistent
      (by simp) (by simp [copySafe]) rfl⟩
  | copy dst src pc =>
    by_cases h : src = dst
    · subst src
      refine ⟨1, by omega, ?_⟩
      simpa [prepare, preparedBank, jumpTest, post, configBank, FiniteRoutine.ret, FiniteRoutine.ofRoutine] using
        Routine.runs_ret (configBank pub c)
    · refine ⟨8*w+3, by omega, ?_⟩
      simpa only [prepare, h, ↓reduceIte, preparedBank, jumpTest, post, configBank] using
        loadReg_at pub c (.reg src) dst (c.reg src) (by simpa using h) (by simp [copySafe]) rfl
  | binary op dst x y pc =>
    obtain ⟨t, ht, hr⟩ := binary_runs op dst x y pub c.persistent c.reg c.writes
    exact ⟨t, ht.trans (basic_bound ..), hr⟩
  | loadPrivate dst addr pc => exact ⟨_, private_bound .., loadPrivate_run ..⟩
  | storePrivate addr src pc => exact ⟨_, hlin, storePrivate_run ..⟩
  | jumpEq x y yes no => exact ⟨_, by omega, compareRegs_run .eq x y pub c.persistent c.reg c.writes⟩
  | jumpLt x y yes no => exact ⟨_, by omega, compareRegs_run .lt x y pub c.persistent c.reg c.writes⟩
  | choose | readExternal | writeExternal | returnState | accept | reject =>
    exact ⟨1, by omega, Routine.runs_ret _⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeISADispatch.lean
section

/-!
# One finite stack control for a fixed RAM instruction table

The control for a template contains entry and exit states for every program
counter and the finite states of its operand routines. Its states and code
are fixed before choosing a word width, public data, or a private execution.
The typed boundary states allow the caller to implement external accesses,
binary choices, the per-instruction clock and return propagation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {v w p r k : ℕ}

/-- Dispatcher states for program-counter entry, execution of its preparation routine,
instruction exit, and typed callback. -/
abbrev State (T : Template p r k) :=
  Fin p ⊕ ((i : Fin p) × (prepare (T.code i)).State) ⊕ Fin p ⊕ Callback p r

/-- Enter the fixed table at the given program counter. -/
def entry (T : Template p r k) (pc : Fin p) : State T := .inl pc

/-- Embed a typed instruction exit in the dispatcher state space. -/
def callback (T : Template p r k) (cb : Callback p r) : State T := .inr (.inr (.inr cb))

private def localState (T : Template p r k) (i : Fin p) (q : (prepare (T.code i)).State) : State T :=
  .inr (.inl ⟨i, q⟩)

private def finishState (T : Template p r k) (i : Fin p) : State T := .inr (.inr (.inl i))

/-- Identify precisely the outer-controller callback boundaries. -/
def resume? (T : Template p r k) : State T → Option (Callback p r)
  | .inr (.inr (.inr cb)) => some cb
  | _ => none

@[simp] theorem resume_callback (T : Template p r k) (cb : Callback p r) :
    resume? T (callback T cb) = some cb := rfl

@[simp] theorem resume_entry (T : Template p r k) (i : Fin p) : resume? T (entry T i) = none := rfl

private def finishOp (T : Template p r k) (i : Instr v p r k) : StackOp (Port r k) (State T) :=
  match i with
  | .jumpEq .. | .jumpLt .. => .pop (.work 0) fun flag => callback T (exitFor i (flag.getD false))
  | _ => .goto (callback T (exitFor i false))

/-- The complete deterministic dispatch table, with callbacks initially
represented by halts. Linking replaces their behavior in the caller. -/
def code (T : Template p r k) : StackCode (Port r k) (State T)
  | .inl i => .goto (localState T i (prepare (T.code i)).body.entry)
  | .inr (.inl ⟨i, q⟩) => ((prepare (T.code i)).body.code q).rename id
      (fun next => next.elim (finishState T i) (localState T i))
  | .inr (.inr (.inl i)) => finishOp T (T.code i)
  | .inr (.inr (.inr _)) => .halt true

theorem resume_none_of_continuing (T : Template p r k) (q : State T) (h : (code T q).returns = false) :
    resume? T q = none := by
  rcases q with i | q | i | cb <;> first | rfl | contradiction

private theorem prepare_link (T : Template p r k) (i : Fin p) {t : ℕ} {s out : Stacks (Port r k)}
    (h : (prepare (T.code i)).Runs t s out) :
    StackRuns (code T) t (localState T i (prepare (T.code i)).body.entry) s (finishState T i) out := by
  let routine := prepare (T.code i)
  let labels (q : Option routine.State) : State T := q.elim (finishState T i) (localState T i)
  have hc (q : Option routine.State) (hn : (routine.body.standalone q).returns = false) :
      code T (labels q) = (routine.body.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => rfl
  have hi (t : Stacks (Port r k)) : installStacks id s t = t := by
    funext j
    exact installStacks_at Function.injective_id s t j
  simpa only [labels, Option.elim_none, Option.elim_some, hi] using
    h.lift id Function.injective_id labels s hc

private theorem finish_step (T : Template p r k) (pc : Fin p) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code pc
    StackStep (code T) (finishState T pc) (preparedBank i pub c)
      (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  cases h : T.code pc <;> try exact .goto (by simp [code, finishState, h, finishOp, jumpTest])
  all_goals
    let s := configBank pub c
    let b := (jumpTest (T.code pc) c).getD false
    have hs : s (.work 0) = [] := rfl
    have he : code T (finishState T pc) = .pop (.work 0)
        (fun flag => callback T (exitFor (T.code pc) (flag.getD false))) := by
      simp only [code, finishState, h, finishOp]
    have hh := StackStep.pop (s := Function.update s (.work 0) [b]) he
    have hu : Function.update s (.work 0) [] = s := by rw [← hs, Function.update_eq_self]
    simp only [Function.update_self, List.head?_cons, Option.getD_some, List.tail_cons,
      Function.update_idem, hu] at hh
    simpa only [s, b, h, preparedBank, post, jumpTest, Option.getD_some] using hh

/-- The outgoing bank and the typed callback are explicitly determined by the
instruction, independently of how the caller uses either one. -/
theorem dispatch_step (T : Template p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code c.pc
    ∃ steps ≤ prepareBound w c.writes.length + 2,
      StackRuns (code T) steps (entry T c.pc) (configBank pub c)
        (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  let i := T.code c.pc
  obtain ⟨t, ht, hprep⟩ := prepare_runs i pub c
  have hb : StackStep (code T) (entry T c.pc) (configBank pub c)
      (localState T c.pc (prepare i).body.entry) (configBank pub c) := .goto rfl
  have he := finish_step T c.pc pub c
  exact ⟨(t+1)+1, by omega, .cons hb ((prepare_link T c.pc hprep).trans (.cons he (.nil ..)))⟩

/-- Every reached instruction follows its fixed template table to a typed exit
and implements exactly one native small step. The pathwise cost includes the
initial transfer and the final callback selection. -/
theorem dispatch_run (T : Template p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    ∃ steps cb postCfg, steps ≤ prepareBound w c.writes.length + 2 ∧
      StackRuns (code T) steps (entry T c.pc) (configBank pub c) (callback T cb) (configBank pub postCfg) ∧
      cb.action postCfg = (T.instantiate w pub).logProgram.step c := by
  obtain ⟨t, ht, hrun⟩ := dispatch_step T pub c
  exact ⟨t, _, _, ht, hrun, callback_action (T.code c.pc) pub c⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/EvaluatorRoutineFrame.lean
section

/-! # Framing nondeterministic evaluator callbacks

Renaming a returning routine into a larger bank of stacks leaves every other
stack available to the scheduler. Each binary choice retains its two slots,
and the continuation receives the residual fuel on that particular path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.FiniteRoutine

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Exact continuation semantics on a disjoint set of named ports. -/
theorem countFrom_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → ℕ) (n : ℕ) (q : Option r.State) (s : Stacks K) :
    (r.onPorts ports).body.countFrom c n q (installStacks ports base s) =
      r.body.countFrom (fun fuel out => c fuel (installStacks ports base out)) n q s := by
  induction n generalizing q s with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Routine.countFrom]
      have hcode : (r.onPorts ports).body.code q = (r.body.code q).rename ports id := rfl
      rw [hcode]
      cases r.body.code q <;> simp [installStacks_at hp, installStacks_update hp, ih]

/-- The entry point of a framed routine can be invoked from an arbitrary caller state. -/
theorem count_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → ℕ) (n : ℕ) :
    (r.onPorts ports).body.count c n base =
      r.body.count (fun fuel out => c fuel (installStacks ports base out)) n (base ∘ ports) := by
  have h := countFrom_onPorts r ports hp base c n (some r.body.entry) (base ∘ ports)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end RAMTape.FiniteRoutine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeBoundaryBits.lean
section

/-!
# Bit-by-bit checks of adjacent RAM records

Two equal-width physical records are scanned together, from low to high bit
within each of the five fields. The finite control recognizes the tag, tracks
address and value equality, and tests the current value for zero. The same
scan also tests complete-slot equality for an outgoing message.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary TapeWord

/-- Position in the tag scan, distinguishing the low bit, second bit, and remaining high bits. -/
inductive TagPhase where
  | low | second | high
  deriving DecidableEq

instance : Fintype TagPhase :=
  ⟨{.low, .second, .high}, fun p ↦ by cases p <;> simp⟩

/-- Finite summary of the two tags, field comparisons, and zero test accumulated while scanning
adjacent records. -/
structure Flags where
  /-- Position of the next tag bit in the low, second, or high part of the word. -/
  phase : TagPhase
  /-- Running test that the predecessor tag denotes an occupied slot. -/
  prevUsed : Bool
  /-- Running test that the current tag denotes an occupied slot. -/
  currUsed : Bool
  /-- Running test that the current tag denotes a read. -/
  currRead : Bool
  /-- Whether all address-bit pairs compared so far agree. -/
  addressEq : Bool
  /-- Whether all value-bit pairs compared so far agree. -/
  valueEq : Bool
  /-- Whether every current value bit examined so far is zero. -/
  currZero : Bool
  /-- Whether every pair of record bits examined so far agrees. -/
  allEqual : Bool
  deriving DecidableEq

set_option synthInstance.maxSize 4096 in
deriving instance Fintype for Flags

/-- Start at the low tag bit with empty comparisons and zero tests satisfied. -/
def initial : Flags := ⟨.low, false, false, false, true, true, true, true⟩

private def payload (j : Fin 5) (s : Flags) (eq zero : Bool) : Flags :=
  {s with addressEq := if j = 1 then s.addressEq && eq else s.addressEq
          valueEq := if j = 2 then s.valueEq && eq else s.valueEq
          currZero := if j = 2 then s.currZero && zero else s.currZero
          allEqual := s.allEqual && eq}

private def highTag (s : Flags) (az bz eq : Bool) : Flags :=
  {s with prevUsed := s.prevUsed && az, currUsed := s.currUsed && bz,
          currRead := s.currRead && bz, allEqual := s.allEqual && eq}

/-- One physical bit pair. After the first two tag bits, any set bit makes the
corresponding tag invalid. This requires only three phases for every width. -/
def stepField (j : Fin 5) (s : Flags) (a b : Bool) : Flags :=
  if j = 0 then
    match s.phase with
    | .low => {s with phase := .second, prevUsed := a, currUsed := b, currRead := !b,
                      allEqual := s.allEqual && (a == b)}
    | .second => {s with phase := .high, prevUsed := s.prevUsed || a, currUsed := s.currUsed || b,
                         currRead := s.currRead && b, allEqual := s.allEqual && (a == b)}
    | .high => highTag s (!a) (!b) (a == b)
  else payload j s (a == b) (!b)

/-- Update the boundary flags from one pair of bits at the given field index. -/
abbrev step := stepField

/-- Fold a paired-bit update over two words until either stream ends. -/
def foldWord (next : Flags → Bool → Bool → Flags) : Flags → List Bool → List Bool → Flags
  | s, a :: as, b :: bs => foldWord next (next s a b) as bs
  | s, _, _ => s

/-- Compare the bits of a single field using its field-specific flag update. -/
abbrev foldField (j : Fin 5) := foldWord (stepField j)

@[simp] theorem foldField_nil (j : Fin 5) (s : Flags) (ys : List Bool) :
    foldField j s [] ys = s := rfl

theorem foldField_cons (j : Fin 5) (s : Flags) (a b : Bool) (xs ys : List Bool) :
    foldField j s (a :: xs) (b :: ys) = foldField j (stepField j s a b) xs ys := rfl

/-- Scan the specified field indices in order, passing each comparison’s flags to the next. -/
def foldFields : List (Fin 5) → Flags → (Fin 5 → List Bool) → (Fin 5 → List Bool) → Flags
  | [], s, _, _ => s
  | j :: js, s, a, b => foldFields js (foldField j s (a j) (b j)) a b

variable {w : ℕ}

/-- The five fields of a physical slot, each encoded as a low-bit-first word. -/
def recordWords (a : RawSlot w) : List (List Bool) := List.ofFn fun i ↦ BurstRAM.wordBits (a i)

/-- Compare two complete physical slots from the initial flags in field order. -/
def foldRecord (a b : RawSlot w) : Flags :=
  foldFields (List.finRange 5) initial (fun i ↦ BurstRAM.wordBits (a i)) (fun i ↦ BurstRAM.wordBits (b i))

/-- Accept a read if its value matches an occupied predecessor at the same address, or is zero
when there is no such predecessor. -/
def checked (s : Flags) : Bool :=
  !s.currRead || (if s.prevUsed && s.addressEq then s.valueEq else s.currZero)

/-- For an occupied predecessor require complete record equality. For an unused predecessor
require an unused current slot. -/
def equalChecked (s : Flags) : Bool := if s.prevUsed then s.allEqual else !s.currUsed

private theorem same_cons (a b : Bool) (xs ys : List Bool) :
    decide (a :: xs = b :: ys) = ((a == b) && decide (xs = ys)) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem zero_cons (a : Bool) (xs : List Bool) :
    decide (value (a :: xs) = 0) = (!a && decide (value xs = 0)) := by
  cases a <;> simp [value]

private theorem payload_append (j : Fin 5) (s : Flags) (ae az be bz : Bool) :
    payload j (payload j s ae az) be bz = payload j s (ae && be) (az && bz) := by
  by_cases h₁ : j = 1 <;> by_cases h₂ : j = 2 <;> simp [payload, h₁, h₂, Bool.and_assoc]

private theorem highTag_append (s : Flags) (az bz ae cz dz be : Bool) :
    highTag (highTag s az bz ae) cz dz be = highTag s (az && cz) (bz && dz) (ae && be) := by
  simp [highTag, Bool.and_assoc]

private theorem fold_payload (j : Fin 5) (hj : j ≠ 0) (s : Flags) (xs ys : List Bool)
    (hlen : xs.length = ys.length) :
    foldField j s xs ys = payload j s (decide (xs = ys)) (decide (value ys = 0)) := by
  induction xs generalizing ys s with
  | nil =>
    have : ys = [] := by simpa using hlen.symm
    subst ys
    simp [payload, value]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [foldField_cons, ih _ _ (Nat.succ.inj hlen), same_cons, zero_cons]
      simp only [stepField, hj, ite_false, payload_append]

private theorem fold_high (s : Flags) (h : s.phase = .high) (xs ys : List Bool)
    (hlen : xs.length = ys.length) : foldField 0 s xs ys =
      highTag s (decide (value xs = 0)) (decide (value ys = 0)) (decide (xs = ys)) := by
  induction xs generalizing ys s with
  | nil =>
    have : ys = [] := by simpa using hlen.symm
    subst ys
    simp [highTag, value]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [foldField_cons, ih _ (by simp [stepField, h, highTag]) _ (Nat.succ.inj hlen),
        same_cons, zero_cons, zero_cons]
      simp only [stepField, h, ite_true, highTag_append]

private theorem used_digits (lo hi : Bool) (n : ℕ) :
    ((lo || hi) && decide (n = 0)) =
      decide (0 < lo.toNat + 2 * (hi.toNat + 2 * n) ∧ lo.toNat + 2 * (hi.toNat + 2 * n) ≤ 3) := by
  apply Bool.eq_iff_iff.mpr
  cases lo <;> cases hi <;> simp <;> omega

private theorem read_digits (lo hi : Bool) (n : ℕ) :
    ((!lo && hi) && decide (n = 0)) = decide (lo.toNat + 2 * (hi.toNat + 2 * n) = 2) := by
  apply Bool.eq_iff_iff.mpr
  cases lo <;> cases hi <;> simp <;> omega

private def tagSummary (a b : ℕ) (eq : Bool) : Flags :=
  {initial with phase := .high, prevUsed := decide (0 < a ∧ a ≤ 3), currUsed := decide (0 < b ∧ b ≤ 3),
                currRead := decide (b = 2), allEqual := eq}

private theorem fold_tag (xs ys : List Bool) (hl : xs.length = ys.length) (hw : 2 ≤ xs.length) :
    foldField 0 initial xs ys = tagSummary (value xs) (value ys) (decide (xs = ys)) := by
  obtain ⟨a₀, a₁, xs, rfl⟩ : ∃ a₀ a₁ as, xs = a₀ :: a₁ :: as := by
    cases xs with
    | nil => simp at hw
    | cons a as => cases as <;> simp_all; omega
  obtain ⟨b₀, b₁, ys, rfl⟩ : ∃ b₀ b₁ bs, ys = b₀ :: b₁ :: bs := by
    cases ys with
    | nil => simp at hl
    | cons b bs => cases bs <;> simp_all
  rw [foldField_cons, foldField_cons, fold_high _ rfl _ _ (by simpa using hl)]
  simp only [tagSummary, highTag, stepField, initial, ite_true, Bool.true_and, used_digits, read_digits,
    value, same_cons]
  simp only [Bool.and_assoc]
  rfl

private theorem wordBits_eq {a b : Word w} : BurstRAM.wordBits a = BurstRAM.wordBits b ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    simpa only [value_wordBits] using congrArg value h
  · rintro rfl
    rfl

private theorem fold_payload_word (j : Fin 5) (hj : j ≠ 0) (s : Flags) (a b : Word w) :
    foldField j s (BurstRAM.wordBits a) (BurstRAM.wordBits b) =
      payload j s (decide (a = b)) (decide (b.val = 0)) := by
  rw [fold_payload _ hj _ _ _ (by simp), value_wordBits, decide_eq_decide.mpr wordBits_eq]

private theorem fold_tag_word (hw : 2 ≤ w) (a b : Word w) :
    foldField 0 initial (BurstRAM.wordBits a) (BurstRAM.wordBits b) =
      tagSummary a.val b.val (decide (a = b)) := by
  rw [fold_tag _ _ (by simp) (by simpa using hw), value_wordBits, value_wordBits,
    decide_eq_decide.mpr wordBits_eq]

private abbrev Used {w : ℕ} (a : RawSlot w) : Prop := 0 < (a 0).val ∧ (a 0).val ≤ 3

private theorem used_tags {w : ℕ} {a : RawSlot w} (h : Used a) :
    (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by
  unfold Used at h
  omega

private theorem unused_parse {w : ℕ} (hw : 2 ≤ w) (a : RawSlot w) (h : ¬Used a) :
    (parsedSlot hw a).record = none := by
  unfold Used at h
  have h₁ : (a 0).val ≠ 1 := by omega
  have h₂ : (a 0).val ≠ 2 := by omega
  have h₃ : (a 0).val ≠ 3 := by omega
  simp [parsedSlot, recordFormat]

private theorem parsed_read_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    (readOK (parsedSlot hw a).record (parsedSlot hw b).record).1 = true ↔
      ((b 0).val = 2 → (if Used a ∧ a 1 = b 1 then b 2 = a 2 else (b 2).val = 0)) := by
  rw [readOK_spec]
  by_cases hb : Used b
  · rcases used_tags hb with ht | ht | ht
    · simp [parsedSlot, recordFormat, WordRecord.record, ht]
    · by_cases ha : Used a
      · rcases used_tags ha with h | h | h <;> by_cases he : a 1 = b 1 <;>
          simp [parsedSlot, recordFormat, WordRecord.record, ht, h, previousValue, he,
            Fin.val_inj]
      · rw [unused_parse hw a ha]
        simp [parsedSlot, recordFormat, WordRecord.record, ht, previousValue, ha]
    · simp [parsedSlot, recordFormat, WordRecord.record, ht]
  · have ht : (b 0).val ≠ 2 := fun he ↦ hb (by simp [Used, he])
    simp [unused_parse hw b hb, ht]

private theorem fields_iff {w : ℕ} (a b : RawSlot w) (h : (a 0).val = (b 0).val) :
    (a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4) ↔ a = b := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    funext i
    fin_cases i <;> first | exact Fin.ext h | assumption
  · rintro rfl
    simp

private theorem parsed_equal_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    (equalSlot (parsedSlot hw a).record (parsedSlot hw b).record).1 = true ↔
      if Used a then a = b else ¬Used b := by
  rw [equalSlot_spec]
  by_cases ha : Used a
  · rw [ite_eq_left ha]
    constructor
    · intro he
      by_cases hb : Used b
      · rcases used_tags ha with ht | ht | ht <;> rcases used_tags hb with ht' | ht' | ht' <;>
          simp [parsedSlot, recordFormat, WordRecord.record, ht, ht', Fin.val_inj] at he
        all_goals exact (fields_iff a b (ht.trans ht'.symm)).1 he
      · rw [unused_parse hw b hb] at he
        rcases used_tags ha with ht | ht | ht <;> simp [parsedSlot, recordFormat, ht] at he
    · rintro rfl
      rfl
  · rw [ite_eq_right ha, unused_parse hw a ha]
    by_cases hb : Used b
    · rcases used_tags hb with ht | ht | ht <;> simp [parsedSlot, recordFormat, ht]
    · simp [unused_parse hw b hb, hb]

private theorem complete_equal (a b : RawSlot w) :
    ((((decide (a 0 = b 0) && decide (a 1 = b 1)) && decide (a 2 = b 2)) &&
      decide (a 3 = b 3)) && decide (a 4 = b 4)) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨h₀, hs⟩
    exact (fields_iff a b (congrArg Fin.val h₀)).1 hs
  · rintro rfl
    simp

private theorem foldRecord_summary (hw : 2 ≤ w) (a b : RawSlot w) :
    foldRecord a b = ⟨.high, decide (Used a), decide (Used b), decide ((b 0).val = 2),
      decide (a 1 = b 1), decide (a 2 = b 2), decide ((b 2).val = 0), decide (a = b)⟩ := by
  rw [foldRecord, show List.finRange 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [foldFields, fold_tag_word hw, fold_payload_word 1 (by decide), fold_payload_word 2 (by decide),
    fold_payload_word 3 (by decide), fold_payload_word 4 (by decide)]
  simp [payload, tagSummary, initial, Used, complete_equal]

/-- For arbitrary tuples, the read flag is precisely the word validator's decision. -/
theorem checked_foldRecord (hw : 2 ≤ w) (a b : RawSlot w) :
    checked (foldRecord a b) = (readOK (parsedSlot hw a).record (parsedSlot hw b).record).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [parsed_read_iff, foldRecord_summary hw]
  by_cases hr : (b 0).val = 2 <;> by_cases ha : Used a <;> by_cases he : a 1 = b 1 <;>
    simp [checked, hr, ha, he, eq_comm (a := a 2)]

/-- Complete-slot equality ignores the payload when both tags parse as empty. -/
theorem equalChecked_foldRecord (hw : 2 ≤ w) (a b : RawSlot w) :
    equalChecked (foldRecord a b) = (equalSlot (parsedSlot hw a).record (parsedSlot hw b).record).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [parsed_equal_iff, foldRecord_summary hw]
  change (if decide (Used a) then decide (a = b) else !decide (Used b)) = true ↔ _
  by_cases ha : Used a
  · rw [ite_eq_left (decide_eq_true ha), ite_eq_left ha, decide_eq_true_eq]
  · rw [ite_eq_right (fun h ↦ ha (of_decide_eq_true h)), ite_eq_right ha]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeBoundaryControl.lean
section

/-!
# The finite control for scanning sorted records and both endpoint fields

At each record the previous and current bit streams pass through the same
five field loops. The saved current bits are restored to the predecessor
stack before the next record. At an outgoing interior edge the right-hand
stream comes from the sent field. A missing edge requires all of its bits
to be zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

/-- Stack ports for the sorted block, predecessor, sent record, field width, saved bits, and
slot count. -/
inductive Port where
  | block | previous | sent | width | widthBack | saved | slots
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Select an adjacent-row read check or an outgoing-edge equality check. -/
inductive Mode where
  | row | edge
  deriving DecidableEq

instance : Fintype Mode := derive_fintype% _

/-- Control of the boundary pass, carrying accumulated validity through record scans,
restoration, and endpoint checks. -/
inductive Phase where
  | start
  | checkPrev (ok : Bool)
  | keepPrev (ok bit : Bool)
  | next (ok : Bool)
  | field (mode : Mode) (index : Fin 5) (ok : Bool) (phase : Field.State Flags)
  | restoreSlot (mode : Mode) (ok : Bool)
  | putSlot (mode : Mode) (ok bit : Bool)
  | checkSent (ok : Bool)
  | done (ok : Bool)
  deriving Fintype

/-- Assemble the seven boundary stacks from their bit lists. -/
def store (block previous sent width widthBack saved slots : List Bool) : Stacks Port
  | .block => block
  | .previous => previous
  | .sent => sent
  | .width => width
  | .widthBack => widthBack
  | .saved => saved
  | .slots => slots

/-- Route a field scanner to the predecessor on the left and to the block or sent field on the
right according to the mode. -/
def fieldPorts (m : Mode) : Field.Port → Port
  | .width => .width
  | .widthBack => .widthBack
  | .left => .previous
  | .right => if m = .row then .block else .sent
  | .saved => .saved

theorem fieldPorts_injective (m : Mode) : Function.Injective (fieldPorts m) := by
  intro x y he
  cases m <;> cases x <;> cases y <;> simp_all [fieldPorts]

/-- Advance to the next of five fields, or latch the row or edge check and start restoring the
slot. -/
def afterField (m : Mode) (j : Fin 5) (ok : Bool) (f : Flags) : Phase :=
  if h : j.val+1 < 5 then .field m ⟨j.val+1, h⟩ ok (.tick f)
  else .restoreSlot m (ok && if m = .row then checked f else equalChecked f)

/-- Choose one of four fixed controls using the site's endpoint flags.
Neither the width nor the slot count occurs in the control type. -/
def code (hasPredecessor hasSuccessor : Bool) : StackCode Port Phase
  | .start => .goto (if hasPredecessor then .next true else .checkPrev true)
  | .checkPrev ok => .pop .previous fun b ↦ b.elim (.restoreSlot .row ok) (fun x ↦ .keepPrev (ok && !x) x)
  | .keepPrev ok x => .push .saved x (.checkPrev ok)
  | .next ok => .pop .slots fun b ↦ b.elim
      (if hasSuccessor then .field .edge 0 ok (.tick initial) else .checkSent ok)
      (fun _ ↦ .field .row 0 ok (.tick initial))
  | .field m j ok (.done f) => .goto (afterField m j ok f)
  | .field m j ok q => (Field.code (stepField j) q).rename (fieldPorts m) (.field m j ok)
  | .restoreSlot m ok => .pop .saved fun b ↦ b.elim (if m = .row then .next ok else .done ok)
      (fun x ↦ .putSlot m ok x)
  | .putSlot m ok x => .push .previous x (.restoreSlot m ok)
  | .checkSent ok => .pop .sent fun b ↦ b.elim (.done ok) (fun x ↦ .checkSent (ok && !x))
  | .done ok => .halt ok

theorem update_store (b p s w r t n v : List Bool) (k : Port) :
    Function.update (store b p s w r t n) k v = match k with
      | .block => store v p s w r t n
      | .previous => store b v s w r t n
      | .sent => store b p v w r t n
      | .width => store b p s v r t n
      | .widthBack => store b p s w v t n
      | .saved => store b p s w r v n
      | .slots => store b p s w r t v := by
  funext i
  cases k <;> cases i <;> rfl

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMValidatorBoundary.lean
section

/-!
# A single pass over the local sorted RAM block

The predecessor register starts at the received last record. At each physical
slot the validator checks a possible read, latches the status, and replaces
the predecessor even if the current slot is padding. At the end it compares
this register with the outgoing field on sites that have a successor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open RAMMemory BurstRAM

variable {B S w : ℕ} {α β V : Type*}

private def finish (equal : α → α → Bool × ℕ) (expected : Option α) (previous : α)
    (ok : Bool) (work : ℕ) : Bool × ℕ :=
  match expected with
  | none => (ok, work + 3)
  | some sent =>
    let checked := equal sent previous
    (ok && checked.1, work + checked.2 + 4)

/-- The address argument counts the slots *after* the next slot, decreasing
from `B - 1` to zero. The physical offset is its reversal in `Fin B`. This
passes a constant-size index into a fixed buffer on each iteration. -/
private def loop (read equal : α → α → Bool × ℕ) (expected : Option α) (get : Fin B → α) :
    (k : ℕ) → k ≤ B → α → Bool → ℕ → Bool × ℕ
  | 0, _, previous, ok, work => finish equal expected previous ok work
  | k + 1, hk, previous, ok, work =>
    let current := get ⟨k, hk⟩
    let checked := read previous current
    -- Offset subtraction, record loads and register copies, status and loop control.
    loop read equal expected get k (by omega) current (ok && checked.1) (work + checked.2 + 16)

private def remaining (get : Fin B → α) (k : ℕ) (hk : k ≤ B) : List α :=
  List.ofFn fun i : Fin k ↦ get (i.rev.castLE hk)

private theorem remaining_succ (get : Fin B → α) (k : ℕ) (hk : k+1 ≤ B) :
    remaining get (k+1) hk = get ⟨k, hk⟩ :: remaining get k (by omega) := by
  rw [remaining, List.ofFn_succ, Fin.rev_zero]
  simp only [remaining, Fin.rev_succ]
  rfl

private theorem remaining_full (block : Fin B → α) :
    remaining (fun i ↦ block i.rev) B le_rfl = List.ofFn block := by
  simp [remaining]

private theorem loop_spec [Zero V]
    (read equal : Option (Record V) → Option (Record V) → Bool × ℕ)
    (hr : ∀ p c, (read p c).1 = true ↔ ∀ r ∈ c, r.kind = .read → r.value = previousValue p r.address)
    (he : ∀ a b, (equal a b).1 = true ↔ a = b)
    (expected : Option (Option (Record V))) (get : Fin B → Option (Record V))
    (k : ℕ) (hk : k ≤ B) (previous : Option (Record V)) (ok : Bool) (work : ℕ) :
    (loop read equal expected get k hk previous ok work).1 = true ↔
      ok = true ∧ PaddedCheck previous (remaining get k hk) ∧
        ∀ x ∈ expected, x = (remaining get k hk).getLast?.getD previous := by
  induction k generalizing previous ok work with
  | zero =>
    cases expected <;> simp [loop, finish, remaining, PaddedCheck, he]
  | succ k ih =>
    rw [loop, ih, remaining_succ, List.getLast?_cons, Option.getD_some, Bool.and_eq_true, hr]
    cases hc : get ⟨k, hk⟩ <;> simp [PaddedCheck, and_assoc]

private theorem loop_cost (read equal : α → α → Bool × ℕ)
    (hr : ∀ p c, (read p c).2 ≤ 48) (he : ∀ a b, (equal a b).2 ≤ 60)
    (expected : Option α) (get : Fin B → α) (k : ℕ) (hk : k ≤ B)
    (previous : α) (ok : Bool) (work : ℕ) :
    (loop read equal expected get k hk previous ok work).2 ≤ work + 64 * k + 64 := by
  induction k generalizing previous ok work with
  | zero =>
    cases expected with
    | none => simp [loop, finish]
    | some s =>
      simp only [loop, finish, Nat.mul_zero, Nat.add_zero]
      have := he s previous
      omega
  | succ k ih =>
    rw [loop]
    have := hr previous (get ⟨k, hk⟩)
    exact (ih (by omega) _ _ _).trans (by omega)

private theorem loop_map (f : α → β) (read equal : α → α → Bool × ℕ)
    (read' equal' : β → β → Bool × ℕ) (hr : ∀ p c, read p c = read' (f p) (f c))
    (he : ∀ a b, equal a b = equal' (f a) (f b))
    (expected : Option α) (get : Fin B → α) (k : ℕ) (hk : k ≤ B)
    (previous : α) (ok : Bool) (work : ℕ) :
    loop read equal expected get k hk previous ok work =
      loop read' equal' (expected.map f) (fun i ↦ f (get i)) k hk (f previous) ok work := by
  induction k generalizing previous ok work with
  | zero => cases expected <;> simp [loop, finish, he]
  | succ k ih => simp only [loop, hr, ih]

/-- The loop counter is decremented by one in the machine word type. -/
private def decrement (hw : 2 ≤ w) (counter : Word w) : Word w :=
  let one : Word w := ⟨1, by have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; omega⟩
  counter - one

private theorem decrement_val (hw : 2 ≤ w) (counter : Word w) (hn : counter.val ≠ 0) :
    (decrement hw counter).val = counter.val - 1 :=
  Fin.sub_val_of_le (by change 1 ≤ counter.val; omega)

/-- Machine-word offset of the next record in the allocated local array. -/
private def wordOffset (width counter : Word w) (hc : counter ≤ width) (hn : counter.val ≠ 0) :
    Fin width.val :=
  ⟨(width - counter).val, by rw [Fin.sub_val_of_le hc]; change counter.val ≤ width.val at hc; omega⟩

private theorem wordOffset_val (width counter : Word w) (hc : counter ≤ width) (hn : counter.val ≠ 0) :
    (wordOffset width counter hc hn).val = width.val - counter.val := Fin.sub_val_of_le hc

/-- An executable loop over a materialized array. The counter, the decrement,
and the subtraction that produces the next array offset use the machine word
type. Loop termination follows from the counter value. -/
private def wordLoop (hw : 2 ≤ w) (read equal : α → α → Bool × ℕ) (expected : Option α)
    (buffer : Array α) (width : Word w) (hwidth : width.val = buffer.size)
    (counter : Word w) (hc : counter ≤ width) (previous : α) (ok : Bool) (work : ℕ) : Bool × ℕ :=
  if hz : counter.val = 0 then finish equal expected previous ok work else
    let offset := wordOffset width counter hc hz
    let current := buffer[offset.val]'(hwidth ▸ offset.isLt)
    let checked := read previous current
    wordLoop hw read equal expected buffer width hwidth (decrement hw counter)
      (by change (decrement hw counter).val ≤ width.val; rw [decrement_val _ _ hz]
          exact (Nat.sub_le ..).trans hc) current (ok && checked.1) (work + checked.2 + 16)
termination_by counter.val
decreasing_by rw [decrement_val _ _ hz]; omega

private theorem wordLoop_eq (hw : 2 ≤ w) (read equal : α → α → Bool × ℕ) (expected : Option α)
    (buffer : Array α) (width : Word w) (hwidth : width.val = buffer.size)
    (k : ℕ) (hk : k ≤ buffer.size) (counter : Word w) (hc : counter ≤ width) (hcount : counter.val = k)
    (previous : α) (ok : Bool) (work : ℕ) :
    wordLoop hw read equal expected buffer width hwidth counter hc previous ok work =
      loop read equal expected (fun i : Fin buffer.size ↦ buffer[i.rev.val]) k hk previous ok work := by
  induction k generalizing counter previous ok work with
  | zero => rw [wordLoop, dite_eq_left hcount, loop]
  | succ k ih =>
    have hn : counter.val ≠ 0 := by omega
    rw [wordLoop, dite_eq_right hn, loop]
    have hn' : (decrement hw counter).val = k := by rw [decrement_val _ _ hn]; omega
    have hoff : (wordOffset width counter hc hn).val = (⟨k, hk⟩ : Fin buffer.size).rev.val := by
      rw [wordOffset_val, Fin.val_rev, hwidth, hcount]
    simp only [hoff]
    exact ih _ _ _ hn' _ _ _

/-- Scan the site's sorted slots in increasing order. The second argument is
absent at the final site. A present field can itself contain padding. -/
def scan (previous : Slot w) (expected : Option (Slot w)) (block : Fin B → Slot w) : Bool × ℕ :=
  loop readOK equalSlot expected (fun i ↦ block i.rev) B le_rfl previous true 0

/-- The status for independently supplied incoming and outgoing fields. -/
theorem scan_ok_iff (hB : 0 < B) (previous : Slot w) (expected : Option (Slot w))
    (block : Fin B → Slot w) :
    (scan previous expected block).1 = true ↔
      PaddedCheck previous (List.ofFn block) ∧ ∀ x ∈ expected, x = lastSlot hB block := by
  have hlast : (List.ofFn block).getLast? = some (lastSlot hB block) := by
    rw [List.getLast?_eq_some_getLast (mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)), List.getLast_ofFn]
    rfl
  simpa only [scan, remaining_full, hlast, Option.getD_some, true_and] using
    loop_spec readOK equalSlot readOK_spec equalSlot_spec expected (fun i ↦ block i.rev) B
      le_rfl previous true 0

/-- The counted local scan implements the boundary predicate of Lemma 10.1
on all message and record assignments. -/
theorem scan_spec (hB : 0 < B) (sent : Sends S (Word w)) (v : Fin S) (block : Fin B → Slot w) :
    (scan (receive sent v) (if v.val + 1 < S then some (outgoing sent v) else none) block).1 = true ↔
      checkAt hB sent v block := by
  rw [scan_ok_iff hB]
  by_cases hv : v.val + 1 < S <;> simp [checkAt, hv]

/-- Every slot is visited once, including slots after a failing read check. -/
theorem scan_cost (previous : Slot w) (expected : Option (Slot w)) (block : Fin B → Slot w) :
    (scan previous expected block).2 ≤ 64 * B + 64 := by
  simpa only [scan, Nat.zero_add] using
    loop_cost readOK equalSlot (fun p c ↦ (readOK_cost p c).trans (by decide))
      (fun a b ↦ (equalSlot_cost a b).trans (by decide)) expected (fun i ↦ block i.rev) B
      le_rfl previous true 0

/-- The five fields of a physical slot occupy a fixed-size array. -/
abbrev WordTuple (w : ℕ) := Vector (Word w) 5

/-- Execute the same pass directly on a finite array of five-word tuples.
The bound on the buffer length is the representability of the initial word
counter. Every subsequent counter and offset fits by construction. -/
def scanWords (hw : 2 ≤ w) (previous : WordTuple w) (expected : Option (WordTuple w))
    (buffer : Array (WordTuple w)) (hfit : buffer.size < 2 ^ w) : Bool × ℕ :=
  let width : Word w := ⟨buffer.size, hfit⟩
  wordLoop hw (fun p c ↦ readRaw hw p.get c.get) (fun a b ↦ equalRaw hw a.get b.get)
    expected buffer width rfl width le_rfl previous true 0

/-- Both decision and work agree with the parsed-slot scan. Unknown tags and
noncanonical payloads are included, with the parser's interpretation of each
tuple. Canonicality is enforced when loading shared messages. -/
theorem scanWords_eq (hw : 2 ≤ w) (previous : WordTuple w) (expected : Option (WordTuple w))
    (buffer : Array (WordTuple w)) (hfit : buffer.size < 2 ^ w) :
    let parse := fun r : WordTuple w ↦ (RAMSort.parsedSlot hw r.get).record
    scanWords hw previous expected buffer hfit =
      scan (parse previous) (expected.map parse) (fun i : Fin buffer.size ↦ parse buffer[i.val]) := by
  let width : Word w := ⟨buffer.size, hfit⟩
  let read := fun p c : WordTuple w ↦ readRaw hw p.get c.get
  let equal := fun a b : WordTuple w ↦ equalRaw hw a.get b.get
  exact (wordLoop_eq hw read equal expected buffer width rfl buffer.size
    le_rfl width le_rfl rfl previous true 0).trans
    (loop_map (fun r : WordTuple w ↦ (RAMSort.parsedSlot hw r.get).record) read equal readOK
      equalSlot (fun p c ↦ readRaw_eq hw p.get c.get) (fun a b ↦ equalRaw_eq hw a.get b.get)
      expected (fun i : Fin buffer.size ↦ buffer[i.rev.val]) buffer.size le_rfl previous true 0)

theorem scanWords_cost (hw : 2 ≤ w) (previous : WordTuple w) (expected : Option (WordTuple w))
    (buffer : Array (WordTuple w)) (hfit : buffer.size < 2 ^ w) :
    (scanWords hw previous expected buffer hfit).2 ≤ 64 * buffer.size + 64 := by
  rw [scanWords_eq]
  exact scan_cost ..

end RAMBoundary

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeBoundaryDecision.lean
section

/-!
# Decision of the RAM boundary tape pass

The pass retains the last physical record, including padding, and latches
every read check. Missing predecessor and successor fields are checked bit
by bit against zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary RAMMemory RAMSort

variable {w B : ℕ}

/-- Flatten the five word encodings of one physical slot into its bit stream. -/
def recordBytes (x : RawSlot w) : List Bool := (recordWords x).flatten

/-- Concatenate the physical slot encodings in block order. -/
def blockBytes (xs : List (RawSlot w)) : List Bool := xs.flatMap recordBytes

@[simp] theorem length_recordBytes (x : RawSlot w) : (recordBytes x).length = 5 * w := by
  simp [recordBytes, recordWords]
  omega

@[simp] theorem length_blockBytes (xs : List (RawSlot w)) :
    (blockBytes xs).length = xs.length * (5 * w) := by
  simp [blockBytes, List.length_flatMap]

/-- Each visited record replaces the predecessor, even after a failed check. -/
def rows (previous : RawSlot w) (records : List (RawSlot w)) (ok : Bool) : RawSlot w × Bool :=
  match records with
  | [] => (previous, ok)
  | current :: rest => rows current rest (ok && checked (foldRecord previous current))

/-- An interior send is compared with the last physical record. At either
missing edge the transmitted bits must all be zero. -/
def decision (hasPrev hasNext : Bool) (previous sent : RawSlot w)
    (records : List (RawSlot w)) : Bool :=
  let result := rows previous records (hasPrev || (recordBytes previous).all (!·))
  result.2 && if hasNext then equalChecked (foldRecord result.1 sent) else (recordBytes sent).all (!·)

private theorem rows_last (previous : RawSlot w) (records : List (RawSlot w)) (ok : Bool) :
    (rows previous records ok).1 = records.getLast?.getD previous := by
  induction records generalizing previous ok with
  | nil => rfl
  | cons current rest ih => simp [rows, ih, List.getLast?_cons]

private theorem rows_check (hw : 2 ≤ w) (previous : RawSlot w) (records : List (RawSlot w))
    (ok : Bool) :
    (rows previous records ok).2 = true ↔ ok = true ∧
      PaddedCheck (parsedSlot hw previous).record (records.map fun r ↦ (parsedSlot hw r).record) := by
  induction records generalizing previous ok with
  | nil => simp [rows, PaddedCheck]
  | cons current rest ih =>
    rw [rows, ih, Bool.and_eq_true, checked_foldRecord hw, readOK_spec, List.map_cons]
    cases h : (parsedSlot hw current).record <;> simp [PaddedCheck, and_assoc]

/-- The tape decision is the parsed-slot scan conjoined with a zero-bit
test on each missing endpoint. The raw records may use any tag or payload. -/
theorem decision_scan (hw : 2 ≤ w) (hasPrev hasNext : Bool) (previous sent : RawSlot w)
    (block : Fin B → RawSlot w) :
    decision hasPrev hasNext previous sent (List.ofFn block) =
      ((hasPrev || (recordBytes previous).all (!·)) &&
        (scan (parsedSlot hw previous).record (if hasNext then some (parsedSlot hw sent).record else none)
          (fun i ↦ (parsedSlot hw (block i)).record)).1 &&
        (hasNext || (recordBytes sent).all (!·))) := by
  cases B with
  | zero =>
    cases hasNext with
    | false =>
      change (_ && _) = (_ && true && _)
      simp [rows]
    | true =>
      change (_ && equalChecked (foldRecord previous sent)) =
        (_ && (true && (equalSlot (parsedSlot hw sent).record (parsedSlot hw previous).record).1) && true)
      apply Bool.eq_iff_iff.mpr
      simp [rows, equalChecked_foldRecord hw, equalSlot_spec]
      grind only
  | succ b =>
    have hB : 0 < b + 1 := Nat.succ_pos b
    have hlast : (List.ofFn block).getLast? = some (block ⟨(b + 1) - 1, by omega⟩) := by
      rw [List.getLast?_eq_some_getLast (mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)),
        List.getLast_ofFn]
    apply Bool.eq_iff_iff.mpr
    simp only [decision, Bool.and_eq_true, rows_check hw, rows_last, hlast, Option.getD_some,
      List.map_ofFn, Function.comp_def, scan_ok_iff hB]
    cases hasNext <;> simp [equalChecked_foldRecord hw, equalSlot_spec, lastSlot, and_assoc]
    grind only

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeBoundaryRecord.lean
section

/-!
# Scanning the five fields of a boundary record

The same field subroutine serves both the adjacent-row check and the outgoing
edge check. After the fifth return the saved stack contains the whole current
record in reverse order, ready for restoration as the next predecessor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary

/-- In row mode the right stream is the remaining block. In edge mode it is
the outgoing message. The other stream is left untouched by the field pass. -/
def recordView (m : Mode) (left right other width widthBack saved slots : List Bool) : Stacks Port :=
  match m with
  | .row => store right left other width widthBack saved slots
  | .edge => store other left right width widthBack saved slots

private theorem install_recordView (m : Mode) (left right other width widthBack saved slots : List Bool) :
    installStacks (fieldPorts m) (recordView m [] [] other [] [] [] slots)
      (Field.store width widthBack left right saved) =
    recordView m left right other width widthBack saved slots := by
  funext k
  by_cases hk : ∃ j, fieldPorts m j = k
  · obtain ⟨j, rfl⟩ := hk
    rw [installStacks_at (fieldPorts_injective m)]
    cases m <;> cases j <;> rfl
  · rw [installStacks_outside _ _ (not_exists.mp hk)]
    cases m <;> cases k <;> first
      | rfl
      | exact (hk ⟨.left, rfl⟩).elim
      | exact (hk ⟨.right, rfl⟩).elim
      | exact (hk ⟨.width, rfl⟩).elim
      | exact (hk ⟨.widthBack, rfl⟩).elim
      | exact (hk ⟨.saved, rfl⟩).elim

private theorem field_fold (j : Fin 5) (f : Flags) (xs ys : List Bool) :
    Field.fold (stepField j) f xs ys = foldField j f xs ys := by
  induction xs generalizing f ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => exact ih _ _

private theorem field_run (hasPrev hasNext : Bool) (m : Mode) (j : Fin 5) (ok : Bool)
    (f : Flags) {w : ℕ} (a b : RawSlot w) (leftTail rightTail other saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (7*w+3) (.field m j ok (.tick f))
      (recordView m (BurstRAM.wordBits (a j) ++ leftTail) (BurstRAM.wordBits (b j) ++ rightTail)
        other (List.replicate w true) [] saved slots)
      (afterField m j ok (foldField j f (BurstRAM.wordBits (a j)) (BurstRAM.wordBits (b j))))
      (recordView m leftTail rightTail other (List.replicate w true) []
        ((BurstRAM.wordBits (b j)).reverse ++ saved) slots) := by
  have h := Field.runs (stepField j) f (BurstRAM.wordBits (a j)) (BurstRAM.wordBits (b j))
    leftTail rightTail saved (by simp)
  have linked := h.lift (target := code hasPrev hasNext) (fieldPorts m) (fieldPorts_injective m)
    (.field m j ok) (recordView m [] [] other [] [] [] slots) (by
      intro q hq
      cases q <;> first | rfl | contradiction)
  simp only [BurstRAM.length_wordBits, install_recordView, field_fold] at linked
  exact linked.trans (.cons (.goto rfl) (.nil ..))

private theorem recordBytes_fields {w : ℕ} (a : RawSlot w) :
    recordBytes a = BurstRAM.wordBits (a 0) ++ (BurstRAM.wordBits (a 1) ++
      (BurstRAM.wordBits (a 2) ++ (BurstRAM.wordBits (a 3) ++ BurstRAM.wordBits (a 4)))) := by
  rw [recordBytes, recordWords, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- A whole record takes five field scans, including one continuation jump
per field. The last continuation chooses the check for the active mode. -/
theorem record_run (hasPrev hasNext : Bool) (m : Mode) (ok : Bool) {w : ℕ}
    (a b : RawSlot w) (leftTail rightTail other saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (5 * (7*w+3)) (.field m 0 ok (.tick initial))
      (recordView m (recordBytes a ++ leftTail) (recordBytes b ++ rightTail)
        other (List.replicate w true) [] saved slots)
      (.restoreSlot m (ok && if m = .row then checked (foldRecord a b) else equalChecked (foldRecord a b)))
      (recordView m leftTail rightTail other (List.replicate w true) []
        ((recordBytes b).reverse ++ saved) slots) := by
  let n := 7*w+3
  rw [show 5 * (7*w+3) = n + (n + (n + (n + n))) by omega]
  simp only [recordBytes_fields, List.append_assoc, List.reverse_append, foldRecord,
    show List.finRange 5 = [0, 1, 2, 3, 4] from rfl, foldFields]
  refine (field_run hasPrev hasNext m 0 ok initial a b _ _ other saved slots).trans ?_
  refine (field_run hasPrev hasNext m 1 ok _ a b _ _ other _ slots).trans ?_
  refine (field_run hasPrev hasNext m 2 ok _ a b _ _ other _ slots).trans ?_
  refine (field_run hasPrev hasNext m 3 ok _ a b _ _ other _ slots).trans ?_
  exact field_run hasPrev hasNext m 4 ok _ a b leftTail rightTail other _ slots

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMValidatorPost.lean
section

/-!
# Deterministic memory pass of the site validator

After a successful bucket simulation, the site fills its sorting buffer from
its header and the returned reports. It runs the bitonic layers on the incident
bit vector and checks every read and the outgoing last physical slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMLayout RAMSort RAMMemory

variable {d e w : ℕ}

/-- This computation accesses just the local header, reports, and incident
array. Its result includes the work on malformed sorting fields. -/
def checkSiteMemory (hw : 2 ≤ w) (v : Fin (2^d)) (header : Word w) (raw : ℕ → Bool)
    (edges : SiteSuccessors w) (rs : List (Report w)) : Bool × ℕ :=
  let records := recordBuffer e v.val header edges.input.cost rs
  let sorted := scanSort hw raw v records.1
  let boundary := RAMBoundary.scan edges.received
    (if v.val+1 < 2^d then some edges.sent else none) (fun i => (sorted.block i).record)
  (sorted.ok && boundary.1, records.2 + sorted.steps + boundary.2 + 8)

theorem checkSiteMemory_iff (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) (header : ℕ → Word w) (initial : Word w) (edges : SiteSuccessors w)
    (he : edges.Spec hw hc initial v a) (rs : List (Report w)) :
    (checkSiteMemory (e := e) hw v (header v) (sortIncident a v) edges rs).1 = true ↔
      SortCanonical hw hc a v ∧ MemoryAt (unpackMessages (parseMessages hw hc a)).memory v
        (localRecords header e v.val edges.input.cost rs) := by
  let records := localRecords header e v.val edges.input.cost rs
  let m := (unpackMessages (parseMessages hw hc a)).memory
  let sorted := scanStages hw (sortIncident a v) v (phases ((2+e)+d) ((2+e)+d) le_rfl) records
  simp only [checkSiteMemory, recordBuffer_data, Bool.and_eq_true, scanSort_ok, scanSort_block, he.received_eq, he.sent_eq]
  change (sorted.ok = true ∧ _) ↔ SortCanonical hw hc a v ∧ MemoryAt m v records
  rw [sortScan_messages hw hc a v records, RAMBoundary.scan_spec (Nat.two_pow_pos _)]
  constructor
  · rintro ⟨⟨hcan, hsort⟩, hbound⟩
    rw [sortScan_output hw hc a v records hcan] at hbound
    exact ⟨hcan, hsort, hbound⟩
  · rintro ⟨hcan, hsort, hbound⟩
    rw [sortScan_output hw hc a v records hcan]
    exact ⟨⟨hcan, hsort⟩, hbound⟩

/-- The memory pass runs only after the bucket simulation succeeded. Its
bound needs no validity hypothesis on the sorting or successor bits. -/
theorem checkSiteMemory_work {C : Type*} {P : Program w C} {fuel : ℕ} (hw : 2 ≤ w)
    (v : Fin (2^d)) (header : Word w) (raw : ℕ → Bool) (edges : SiteSuccessors w)
    (rs : List (Report w)) (hs : SiteRun P fuel (2^d) (2^e) v.val edges.input rs) :
    (checkSiteMemory (e := e) hw v header raw edges rs).2 ≤
      90 + (2 * 2^e) * (12 * fuel + 9) + 64 * (4 * 2^e) +
        (((2+e)+d)+1).choose 2 * (4*2^e * (1024*(w+1)) + 9) := by
  let records := recordBuffer e v.val header edges.input.cost rs
  let sorted := scanSort hw raw v records.1
  have hr := recordBuffer_work header hs
  have hsort := scanSort_cost hw raw v records.1
  have hb := RAMBoundary.scan_cost edges.received
    (if v.val+1 < 2^d then some edges.sent else none) (fun i => (sorted.block i).record)
  change records.2 ≤ _ at hr
  change sorted.steps ≤ _ at hsort
  rw [record_width] at hsort
  conv_rhs at hb => rw [record_width]
  change records.2 + sorted.steps + (RAMBoundary.scan edges.received
    (if v.val+1 < 2^d then some edges.sent else none) (fun i => (sorted.block i).record)).2 + 8 ≤ _
  omega

end BurstRAM

end VPVNP
end Computability
end OAI

end

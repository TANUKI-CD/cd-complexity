-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMTapeWordSimple
import OAI.Computability.VPVNP.RAMTapeWordMul
import OAI.Computability.VPVNP.RAMTapeWordShift
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.FlatteningKronecker
import OAI.Computability.VPVNP.StructuredStackCount
import OAI.Computability.VPVNP.LinearNormalizationTower
import Mathlib.Tactic.FinCases
import OAI.Computability.VPVNP.RAMSortBlockSlices
import OAI.Computability.VPVNP.RAMTapeISASemantics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.Computability.VPVNP.StructuredStackClock

-- OAI/Computability/VPVNP/RAMTapeWordISA.lean
section

/-!
# Finite stack routines for every binary word instruction

Every routine uses two distinct operand ports and an explicit result port.
Other local stacks start empty. At a successful return every local stack
contains at most one word's worth of bits, so the caller can reclaim all
scratch space in linear time. The port embeddings leave four of sixteen
workspace slots available for operand staging.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- Place the two operand bit strings on their ports and initialize scratch
ports to empty stacks. -/
def operandStacks {K : Type*} [DecidableEq K] (lhs rhs : K) (x y : List Bool) : Stacks K :=
  fun i => if i = lhs then x else if i = rhs then y else []

/-- The finite control table of a binary word routine and its call contract. -/
structure Kernel (op : BinaryOp) where
  /-- Finite type of local bit stacks used by the selected binary word kernel. -/
  K : Type
  /-- Finite control states of the binary word kernel, fixed independently of the operand
  width. -/
  Q : Type
  [decK : DecidableEq K]
  [finK : Fintype K]
  [decQ : DecidableEq Q]
  [finQ : Fintype Q]
  /-- Inject each kernel stack into one of the twelve reserved arithmetic stack positions. -/
  index : K → Fin 12
  index_injective : Function.Injective index
  /-- Local stack initially holding the first operand's little-endian bits. -/
  lhs : K
  /-- Distinct local stack initially holding the second operand's little-endian bits. -/
  rhs : K
  /-- Stack containing the fixed-width opcode result at an accepting return. -/
  out : K
  lhs_ne_rhs : lhs ≠ rhs
  /-- Initial control state for invoking the kernel on its two operand stacks. -/
  entry : Q
  /-- Bit-stack instructions implementing the selected binary operation at every word width. -/
  code : StackCode K Q
  run : ∀ {w : ℕ} (x y : Word w), ∃ (steps : ℕ) (exit : Q) (final : Stacks K),
    steps ≤ 40 * (w + 1)^2 ∧
    StackRuns code steps entry (operandStacks lhs rhs (wordBits x) (wordBits y)) exit final ∧
    code exit = .halt true ∧ final out = wordBits (op.eval x y) ∧ ∀ i, (final i).length ≤ w

attribute [instance] Kernel.decK Kernel.finK Kernel.decQ Kernel.finQ

/-- A successful subroutine halt serves as the caller's return boundary. -/
def Kernel.accepts {op : BinaryOp} (k : Kernel op) (q : k.Q) : Bool :=
  match k.code q with
  | .halt true => true
  | _ => false

theorem Kernel.accepts_iff {op : BinaryOp} (k : Kernel op) (q : k.Q) :
    k.accepts q = true ↔ k.code q = .halt true := by
  cases h : k.code q with
  | halt b => cases b <;> simp [Kernel.accepts, h]
  | push | pop | goto | choose => simp [Kernel.accepts, h]

private def scanIndex : ScanPort → Fin 12
  | .left => 0
  | .right => 1
  | .tmp => 2
  | .out => 3

private def scanKernel (op : ScanOp) : Kernel op.opcode where
  K := ScanPort
  Q := ScanState
  index := scanIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [scanIndex]
  lhs := .left
  rhs := .right
  out := .out
  lhs_ne_rhs := by decide
  entry := .left false
  code := scanCode op.step
  run := by
    intro w x y
    refine ⟨5 * w + 2, .done (scan op.step false (wordBits x) (wordBits y)).2,
      scanStacks [] [] [] (wordBits (op.opcode.eval x y)), ?_, ?_, rfl, rfl, ?_⟩
    · ring_nf; omega
    · convert op.word_run x y using 1
      funext i; cases i <;> rfl
    · intro i; cases i <;> simp [scanStacks]

private def mulIndex : Mul.Reg → Fin 12
  | .multiplicand => 0
  | .multiplier => 1
  | .accumulator => 2
  | .shifted => 3
  | .sum => 4

private def mulKernel : Kernel .mul where
  K := Mul.Reg
  Q := Mul.State
  index := mulIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [mulIndex]
  lhs := .multiplicand
  rhs := .multiplier
  out := .accumulator
  lhs_ne_rhs := by decide
  entry := .init
  code := Mul.code
  run := by
    intro w x y
    refine ⟨8 * w ^ 2 + 9 * w + 4, .done,
      Mul.store [] [] (wordBits (BinaryOp.mul.eval x y)) [] [], ?_, ?_, rfl, rfl, ?_⟩
    · ring_nf; omega
    · convert Mul.multiply_word_run x y using 1
      funext i; cases i <;> rfl
    · intro i; cases i <;> simp [Mul.store]

private def divisionIndex : DivisionStack.Port → Fin 12
  | .input => 0
  | .feed => 1
  | .divisor => 2
  | .remainder => 3
  | .quotient => 4
  | .saved => 5
  | .original => 6
  | .difference => 7

private def divisionKernel (quot : Bool) : Kernel (if quot then .div else .mod) where
  K := DivisionStack.Port
  Q := DivisionStack.State
  index := divisionIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [divisionIndex]
  lhs := .input
  rhs := .divisor
  out := if quot then .quotient else .remainder
  lhs_ne_rhs := by decide
  entry := .reverseInput
  code := DivisionStack.code
  run := by
    intro w x y
    let final : DivisionStack.Data := ⟨[], [], wordBits y, wordBits (BinaryOp.mod.eval x y),
      wordBits (BinaryOp.div.eval x y), [], [], []⟩
    refine ⟨DivisionStack.ticks (wordBits x) (wordBits y), .done, final.stacks,
      ?_, ?_, rfl, ?_, ?_⟩
    · have h := DivisionStack.ticks_le (x := wordBits x) (d := wordBits y) (by simp)
      rw [length_wordBits] at h
      omega
    · convert DivisionStack.divideWordRun x y using 1
      funext i; cases i <;> rfl
    · cases quot <;> rfl
    · intro i; cases i <;> simp [final, DivisionStack.Data.stacks]

private def shiftIndex : Shift.Reg → Fin 12
  | .amount => 0
  | .data => 1
  | .temp => 2
  | .output => 3
  | .scratch => 4

private def shiftKernel (left : Bool) : Kernel (if left then .shiftLeft else .shiftRight) where
  K := Shift.Reg
  Q := Shift.State
  index := shiftIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [shiftIndex]
  lhs := if left then .temp else .data
  rhs := .amount
  out := if left then .temp else .output
  lhs_ne_rhs := by cases left <;> decide
  entry := .start
  code := Shift.code left
  run := by
    intro w x y
    obtain ⟨steps, bound, run⟩ := Shift.shift_run left x y
    refine ⟨steps, .done, Shift.output left (wordBits ((if left then BinaryOp.shiftLeft else
      BinaryOp.shiftRight).eval x y)), bound, ?_, rfl, ?_, ?_⟩
    · convert run using 1
      funext i
      cases left <;> cases i <;> rfl
    · cases left <;> rfl
    · intro i
      cases left <;> cases i <;> simp [Shift.output, Shift.store]

/-- Select the fixed finite bit-stack implementation of a word RAM opcode. -/
def wordKernel : (op : BinaryOp) → Kernel op
  | .add => scanKernel .add
  | .sub => scanKernel .sub
  | .bitAnd => scanKernel .bitAnd
  | .bitOr => scanKernel .bitOr
  | .bitXor => scanKernel .bitXor
  | .mul => mulKernel
  | .div => divisionKernel true
  | .mod => divisionKernel false
  | .shiftLeft => shiftKernel true
  | .shiftRight => shiftKernel false

theorem wordKernel_entry (op : BinaryOp) :
    (wordKernel op).accepts (wordKernel op).entry = false := by cases op <;> rfl

theorem wordKernel_entry_continues (op : BinaryOp) :
    ((wordKernel op).code (wordKernel op).entry).returns = false := by cases op <;> rfl

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordISAStage.lean
section

/-!
# Register-level execution of the binary word instructions

The dispatcher stages both operands in separate stacks before executing the
arithmetic kernel. This supports every alias among the two input registers and
the destination. The result is written back, and the finite bank of temporary
stacks is cleared before the instruction returns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ} {op : BinaryOp}

/-- Map a local arithmetic stack to its reserved work port in the simulated instruction
machine. -/
def kernelPort (routine : Kernel op) (i : routine.K) : Port r k :=
  .work ((routine.index i).castLE (by decide))

private theorem kernelPort_inj (routine : Kernel op) :
    Function.Injective (kernelPort (r := r) (k := k) routine) := by
  intro i j h
  apply routine.index_injective
  exact Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) (Port.work.inj h))

private theorem kernel_safe (routine : Kernel op) (i : routine.K) :
    copySafe (kernelPort (r := r) (k := k) routine i) := by
  have h := (routine.index i).isLt
  constructor <;> intro he <;> apply Port.work.inj at he <;>
    apply congrArg Fin.val at he <;> change (routine.index i).val = _ at he <;> omega

private theorem reg_safe (i : Fin r) : copySafe (Port.reg i : Port r k) := by simp [copySafe]

/-- Execute the binary opcode's fixed stack program on the designated arithmetic work ports. -/
def arithmeticKernel (op : BinaryOp) : FiniteRoutine (Port r k) :=
  let routine := wordKernel op
  .ofStackCode routine.code (kernelPort routine) routine.entry routine.accepts

/-- All sixteen scratch ports cleared before control returns from the simulated instruction. -/
def workPorts (r k : ℕ) : List (Port r k) := List.ofFn (Port.work : Fin 16 → Port r k)

/-- A finite routine whose entry and control depend only on the opcode and
three register indices. Word width affects only the stack contents. -/
def binary (op : BinaryOp) (dst lhs rhs : Fin r) : FiniteRoutine (Port r k) :=
  let routine := wordKernel op
  let stageL := loadOperand (.reg lhs) (kernelPort routine routine.lhs)
  let stageR := loadOperand (.reg rhs) (kernelPort routine routine.rhs)
  let result := loadOperand (kernelPort routine routine.out) (.reg dst)
  ((((stageL.followedBy stageR).followedBy (arithmeticKernel op)).followedBy result).followedBy
    (clearList (workPorts r k)))

private theorem install_operands (routine : Kernel op) (s : Stacks (Port r k)) (x y : List Bool)
    (h : ∀ i, s (.work i) = []) :
    installStacks (kernelPort routine) s (operandStacks routine.lhs routine.rhs x y) =
      Function.update (Function.update s (kernelPort routine routine.lhs) x)
        (kernelPort routine routine.rhs) y := by
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  change installStacks p s _ = Function.update (Function.update s (p routine.lhs) x) (p routine.rhs) y
  funext j
  by_cases hm : ∃ i, p i = j
  · obtain ⟨i, rfl⟩ := hm
    rw [installStacks_at hi]
    have hpi : s (p i) = [] := h _
    by_cases he : i = routine.lhs
    · subst i
      simp [operandStacks, Function.update_of_ne (hi.ne routine.lhs_ne_rhs)]
    · by_cases hf : i = routine.rhs
      · subst i
        simp [operandStacks, he]
      · simp [operandStacks, he, hf, Function.update_of_ne (hi.ne he), Function.update_of_ne (hi.ne hf), hpi]
  · have hl : j ≠ p routine.lhs := fun he => hm ⟨_, he.symm⟩
    have hr : j ≠ p routine.rhs := fun he => hm ⟨_, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp hm), Function.update_of_ne hr, Function.update_of_ne hl]

private theorem clear_result (routine : Kernel op) (final : Stacks routine.K)
    (s : Stacks (Port r k)) (hwork : ∀ i, s (.work i) = []) (dst : Fin r) (value : List Bool) :
    cleared (workPorts r k) (Function.update (installStacks (kernelPort routine) s final) (.reg dst) value) =
      Function.update s (.reg dst) value := by
  funext j
  by_cases hm : j ∈ workPorts r k
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    simp [cleared, hm, hwork]
  · simp only [cleared, hm, ↓reduceIte]
    by_cases he : j = .reg dst
    · subst j
      simp
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact installStacks_outside _ _ fun i eq => hm (List.mem_ofFn.mpr ⟨_, eq⟩)

/-- Every binary opcode restores the architectural bank with exactly its
destination register updated. The bound covers staging, arithmetic, writeback
and cleanup of all sixteen work stacks, even for division by zero. -/
theorem binary_runs (op : BinaryOp) (dst lhs rhs : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 100 * (w + 1)^2, (binary op dst lhs rhs).Runs t (bank pub persistent reg log)
      (bank pub persistent (Function.update reg dst (op.eval (reg lhs) (reg rhs))) log) := by
  let routine := wordKernel op
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  have safe : ∀ i, copySafe (p i) := kernel_safe routine
  let s := bank pub persistent reg log
  let a := reg lhs
  let b := reg rhs
  let s₁ := Function.update s (p routine.lhs) (wordBits a)
  let s₂ := Function.update s₁ (p routine.rhs) (wordBits b)
  have h1 : (loadOperand (.reg lhs) (p routine.lhs)).Runs (7*w+3) s s₁ := by
    simpa [s, s₁, p, kernelPort, bank, a] using loadOperand_runs (src := .reg lhs) (dst := p routine.lhs)
      (by simp [p, kernelPort]) (reg_safe _) (safe _) s rfl rfl
  have h₁ : p routine.rhs ≠ p routine.lhs := hi.ne routine.lhs_ne_rhs.symm
  have s14 : s₁ (.work 14) = [] := Function.update_of_ne (safe _).1.symm ..
  have s15 : s₁ (.work 15) = [] := Function.update_of_ne (safe _).2.symm ..
  have h2 : (loadOperand (.reg rhs) (p routine.rhs)).Runs (7*w+3) s₁ s₂ := by
    have hs : s₁ (.reg rhs) = wordBits b := Function.update_of_ne (by simp [p, kernelPort]) ..
    have hd : s₁ (p routine.rhs) = [] := Function.update_of_ne h₁ ..
    simpa only [hs, hd, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg rhs) (dst := p routine.rhs) (by simp [p, kernelPort])
        (reg_safe _) (safe _) s₁ s14 s15
  obtain ⟨n, q, final, hn, run, hexit, hout, hbound⟩ := routine.run a b
  let s₃ := installStacks p s final
  have h3 : (arithmeticKernel op).Runs n s₂ s₃ := by
    have hr := FiniteRoutine.runs_ofStackCode hi (normal := routine.accepts) (wordKernel_entry op)
      ((routine.accepts_iff _).mpr hexit) (fun u hu => by rw [(routine.accepts_iff _).mp hu]; rfl) s run
    rw [install_operands routine s _ _ (fun _ => rfl)] at hr
    exact hr
  have hread : s₃ (p routine.out) = wordBits (op.eval a b) :=
    (installStacks_at hi s final _).trans hout
  have hdst : s₃ (.reg dst) = wordBits (reg dst) :=
    installStacks_outside _ _ (by simp [p, kernelPort])
  have h14 : s₃ (.work 14) = [] := installStacks_outside _ _ (fun i => (safe i).1)
  have h15 : s₃ (.work 15) = [] := installStacks_outside _ _ (fun i => (safe i).2)
  let s₄ := Function.update s₃ (.reg dst) (wordBits (op.eval a b))
  have h4 : (loadOperand (p routine.out) (.reg dst)).Runs (8*w+3) s₃ s₄ := by
    have hr := loadOperand_runs (src := p routine.out) (dst := .reg dst) (by simp [p, kernelPort])
      (safe _) (reg_safe _) s₃ h14 h15
    rw [hread, hdst, length_wordBits, length_wordBits] at hr
    convert hr using 1
    omega
  have hspace (j : Port r k) (hj : j ∈ workPorts r k) : (s₄ j).length ≤ w := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    change ((Function.update s₃ (.reg dst) _) (.work i)).length ≤ w
    rw [Function.update_of_ne (by simp)]
    by_cases hm : ∃ u, p u = .work i
    · obtain ⟨u, he⟩ := hm
      rw [← he, show s₃ (p u) = final u from installStacks_at hi ..]
      exact hbound u
    · rw [show s₃ (.work i) = s (.work i) from installStacks_outside _ _ (not_exists.mp hm)]
      exact Nat.zero_le _
  obtain ⟨m, hm, h5⟩ := clearList_runs (workPorts r k) s₄ w hspace
  have htarget : cleared (workPorts r k) s₄ =
      bank pub persistent (Function.update reg dst (op.eval a b)) log :=
    (clear_result routine final s (fun _ => rfl) dst _).trans (bank_updateReg ..)
  rw [htarget] at h5
  have result := (((h1.followedBy h2).followedBy h3).followedBy h4).followedBy h5
  refine ⟨_, ?_, result⟩
  simp only [workPorts, List.length_ofFn] at hm
  ring_nf at hn ⊢
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapePublicExprArithmetic.lean
section

/-! # Physical word operations for the length-only public expressions

All arithmetic uses the fixed RAM word kernels. Natural subtraction tests
the unsigned order first, since the expression language truncates at zero.
Powers of two shift a literal unit and constant division uses the physical
word divider.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicExprMachine

open BurstRAM PrivateRAM LiveProgram

/-- Represent a natural number as a word by reduction modulo two to the word width. -/
abbrev packed (w n : ℕ) : Word w := Fin.ofNat (2^w) n

/-- The four geometry inputs in register order, namely input length, site address width, bucket
capacity, and RAM word width. -/
def geometryNat (g : Geometry) : Fin 4 → ℕ := ![g.n, g.d, g.H, g.w]

/-- Encode the selected geometry parameter at the RAM word width. -/
def geometryWords (g : Geometry) (i : Fin 4) : Word g.w := packed g.w (geometryNat g i)

theorem packed_val {w n : ℕ} (h : n < 2^w) : (packed w n).val = n := Nat.mod_eq_of_lt h

variable {r k w : ℕ}

/-- Copy one geometry word into an arithmetic register. -/
def load (dst : Fin r) (i : Fin k) : FiniteRoutine (ISA.Port r k) :=
  ISA.loadOperand (.pub i) (.reg dst)

theorem load_runs (dst : Fin r) (i : Fin k) (pub : Fin k → Word w) (persist : Word w)
    (rs : Fin r → Word w) (log : WriteLog w) :
    (load dst i).Runs (8*w+3) (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (pub i)) log) := by
  let s := ISA.bank pub persist rs log
  have hr := ISA.loadOperand_runs (src := ISA.Port.pub i) (dst := .reg dst) (by simp)
    (by simp [ISA.copySafe]) (by simp [ISA.copySafe]) s rfl rfl
  change (load dst i).Runs ((wordBits (rs dst)).length + 7*(wordBits (pub i)).length+3)
    s (Function.update s (.reg dst) (wordBits (pub i))) at hr
  simpa only [length_wordBits, s, ISA.bank_updateReg, show w+7*w+3=8*w+3 by omega] using hr

/-- Compare unsigned operands and return zero on underflow, otherwise compute their word
difference. -/
def subtract (dst a b : Fin r) : FiniteRoutine (ISA.Port r k) :=
  (ISA.compareRegs .lt a b).followedBy (.ofRoutine (Routine.popCase (.work 0) (Routine.halt false)
    (ISA.binary .sub dst a b).body (ISA.loadLiteral 0 dst).body))

theorem subtract_runs (dst a b : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (subtract dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w ((rs a).val-(rs b).val))) log) := by
  let s := ISA.bank pub persist rs log
  have cmp := ISA.compareRegs_run .lt a b pub persist rs log
  let branch := Routine.popCase (ISA.Port.work 0) (Routine.halt false)
    (ISA.binary (k := k) .sub dst a b).body (ISA.loadLiteral 0 dst).body
  have back (bit : Bool) : Function.update (Function.update s (.work 0) [bit]) (.work 0) [] = s := by
    rw [Function.update_idem]
    exact Function.update_eq_self ..
  by_cases h : (rs a).val < (rs b).val
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = true := decide_eq_true h
    rw [hb] at cmp
    have val : (rs a).val - (rs b).val = 0 := Nat.sub_eq_zero_of_le h.le
    rw [val]
    have put := ISA.loadLiteral_run 0 dst pub persist rs log
    have select : branch.Runs ((8*w+3)+1) (Function.update s (.work 0) [true]) _ :=
      Routine.runs_popCase_true _ _ _ _ (Function.update_self ..) (by rw [back]; exact put)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith [Nat.zero_le (w*w)]
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = false := decide_eq_false h
    rw [hb] at cmp
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .sub dst a b pub persist rs log
    have he : BinaryOp.sub.eval (rs a) (rs b) = packed w ((rs a).val-(rs b).val) := by
      apply Fin.ext
      change ((2^w - (rs b).val + (rs a).val) % 2^w) = _
      have hlt := (rs b).isLt
      have hadd : 2^w - (rs b).val + (rs a).val = ((rs a).val-(rs b).val)+2^w := by omega
      rw [hadd, Nat.add_mod_right]
      rfl
    rw [he] at hr
    have select : branch.Runs (u+1) (Function.update s (.work 0) [false]) _ :=
      Routine.runs_popCase_false _ _ _ _ (Function.update_self ..) (by rw [back]; exact hr)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith [Nat.zero_le (w*w)]

/-- Binary operations of the public expression language, namely addition, truncated
subtraction, and multiplication. -/
inductive Arithmetic where | add | sub | mul
  deriving DecidableEq

/-- Interpret the binary operation on natural numbers, with subtraction truncated at zero. -/
def Arithmetic.eval : Arithmetic → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Compile the binary operation to a word routine, using an unsigned comparison for truncated
subtraction. -/
def Arithmetic.code (op : Arithmetic) (dst a b : Fin r) : FiniteRoutine (ISA.Port r k) :=
  match op with
  | .add => ISA.binary .add dst a b
  | .sub => subtract dst a b
  | .mul => ISA.binary .mul dst a b

theorem Arithmetic.runs (op : Arithmetic) (dst a b : Fin r) (pub : Fin k → Word w)
    (persist : Word w) (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (op.code dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w (op.eval (rs a).val (rs b).val))) log) := by
  cases op with
  | add =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .add dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩
  | sub => exact subtract_runs ..
  | mul =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .mul dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩

/-- Unary public-expression operations that need an auxiliary literal, namely division by a
fixed natural and raising two to a power. -/
inductive ConstantOp where
  | divConst (denominator : ℕ)
  | pow2

/-- The auxiliary literal loaded for a constant operation, either its divisor or the unit to
shift left. -/
def ConstantOp.literal : ConstantOp → ℕ
  | .divConst b => b
  | .pow2 => 1

/-- Interpret the fixed-divisor or power-of-two operation on a natural input. -/
def ConstantOp.eval : ConstantOp → ℕ → ℕ
  | .divConst b => (· / b)
  | .pow2 => (2^·)

/-- Load the auxiliary literal, then divide the destination word or shift a unit left by its
value. -/
def ConstantOp.code (op : ConstantOp) (dst tmp : Fin r) : FiniteRoutine (ISA.Port r k) :=
  (ISA.loadLiteral op.literal tmp).followedBy (match op with
    | .divConst _ => ISA.binary .div dst dst tmp
    | .pow2 => ISA.binary .shiftLeft dst tmp dst)

theorem ConstantOp.runs (op : ConstantOp) (dst tmp : Fin r) (hne : dst ≠ tmp)
    (pub : Fin k → Word w) (persist : Word w) (rs : Fin r → Word w) (log : WriteLog w)
    (hlit : op.literal < 2^w) (hout : op.eval (rs dst).val < 2^w) :
    ∃ t ≤ 150*(w+1)^2, (op.code dst tmp).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update (Function.update rs tmp (packed w op.literal))
        dst (packed w (op.eval (rs dst).val))) log) := by
  let mid := Function.update rs tmp (packed w op.literal)
  have load := ISA.loadLiteral_run op.literal tmp pub persist rs log
  have htmp : (mid tmp).val = op.literal := by simp only [mid, Function.update_self, packed_val hlit]
  have hdst : mid dst = rs dst := Function.update_of_ne hne ..
  cases op with
  | divConst b =>
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .div dst dst tmp pub persist mid log
    have he : BinaryOp.div.eval (mid dst) (mid tmp) = packed w ((rs dst).val / b) := by
      simp only [BinaryOp.eval, hdst, htmp, ConstantOp.literal, packed]
    rw [he] at hr
    exact ⟨_, by nlinarith [Nat.zero_le (w*w)], FiniteRoutine.Runs.followedBy load hr⟩
  | pow2 =>
    have hexp : (rs dst).val < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hout
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .shiftLeft dst tmp dst pub persist mid log
    have he : BinaryOp.shiftLeft.eval (mid tmp) (mid dst) = packed w (2^(rs dst).val) := by
      simp only [BinaryOp.eval, hdst, hexp, ↓reduceIte, htmp, ConstantOp.literal, Nat.shiftLeft_eq,
        Nat.one_mul, packed]
    rw [he] at hr
    exact ⟨_, by nlinarith [Nat.zero_le (w*w)], FiniteRoutine.Runs.followedBy load hr⟩

end RAMTape.PublicExprMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortDecodeCost.lean
section

/-!
# Word work to decode a sorting record

The validator of Lemma 10.1 receives five little-endian words per record. The scan below
visits the most significant remaining bit, doubles the accumulator, and adds the bit.
The decoder retains the five results, parses their tag and checks the resulting canonical
words. Its bound applies to every bit field, including unknown tags and malformed padding.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization

variable {w : ℕ}

/-- The first component is the decoded value. The second counts word operations. At each
bit charge the loop test, decrement, offset arithmetic, bit load, doubling, addition and
loop branch. Offset arithmetic has two operations, giving eight in total. The final zero
counter test costs one. -/
private def scanFrom (b : Fin w → Bool) : (k : ℕ) → k ≤ w → ℕ → ℕ × ℕ
  | 0, _, acc => (acc, 1)
  | k + 1, hk, acc =>
    let bit := b ⟨k, hk⟩
    let r := scanFrom b k (by omega) (acc + acc + bit.toNat)
    (r.1, 8 + r.2)

private theorem scanFrom_steps (b : Fin w → Bool) (k : ℕ) (hk : k ≤ w) (acc : ℕ) :
    (scanFrom b k hk acc).2 = 8 * k + 1 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih => simp only [scanFrom, ih]; omega

/-- After `w-k-1` bits, doubling the accumulator and adding a bit fits in `w-k` bits.
Thus all intermediate results of the scan from zero fit in a single `w`-bit word. -/
theorem scan_digit_fits {k acc : ℕ} (hk : k + 1 ≤ w) (ha : acc < 2 ^ (w - (k + 1))) (bit : Bool) :
    acc + acc + bit.toNat < 2 ^ (w - k) := by
  rw [show w - k = (w - (k + 1)) + 1 by omega, Nat.pow_succ]
  cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem scanFrom_value (b : Fin w → Bool) (k : ℕ) (hk : k ≤ w) (acc : ℕ) :
    (scanFrom b k hk acc).1 = acc * 2 ^ k + ∑ i : Fin k, (b ⟨i, i.isLt.trans_le hk⟩).toNat * 2 ^ (i : ℕ) := by
  induction k generalizing acc with
  | zero => simp [scanFrom]
  | succ k ih =>
    rw [scanFrom, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc]
    omega

private theorem inverse_word_value (b : Fin w → Bool) :
    ((wordBits w).symm b).val = ∑ i, (b i).toNat * 2 ^ (i : ℕ) := by
  change (finFunctionFinEquiv (fun i ↦ finTwoEquiv.symm (b i)) : ℕ) = _
  rw [finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases h : b i <;> rfl

/-- Decode a word once. Charge the initialization of the cursor and accumulator. -/
def scanWord (b : Fin w → Bool) : Word w × ℕ :=
  let result := scanFrom b w le_rfl 0
  (⟨result.1, by
      rw [scanFrom_value, Nat.zero_mul, Nat.zero_add, ← inverse_word_value b]
      exact ((wordBits w).symm b).isLt⟩, result.2 + 2)

theorem scanWord_eq (b : Fin w → Bool) : (scanWord b).1 = (wordBits w).symm b := by
  apply Fin.ext
  simp [scanWord, scanFrom_value, inverse_word_value]

@[simp] theorem scanWord_steps (b : Fin w → Bool) : (scanWord b).2 = 8 * w + 3 := by
  simp [scanWord, scanFrom_steps, Nat.add_assoc]

/-- Read the tag register, compare against up to three known tags, and copy four
payload registers into the parsed record. Each failed comparison costs a compare and a
branch. Unknown tags reach the empty-record candidate and are checked below. -/
private def parseSaved (a : Fin 5 → Word w) : Option (WordRecord w) × ℕ :=
  let tag := (a 0).val
  let mk := fun k ↦ some (WordRecord.mk k (a 1) (a 2) (a 3) (a 4))
  if tag = 1 then (mk .init, 8)
  else if tag = 2 then (mk .read, 10)
  else if tag = 3 then (mk .write, 12)
  else (none, 8)

private theorem parseSaved_eq (hw : 2 ≤ w) (a : Fin 5 → Word w) :
    (parseSaved a).1 = (recordFormat hw).parse a := by
  simp only [parseSaved, recordFormat]
  generalize (a 0).val = tag
  match tag with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

private theorem parseSaved_steps (a : Fin 5 → Word w) : (parseSaved a).2 ≤ 12 := by
  dsimp only [parseSaved]
  split_ifs <;> dsimp <;> decide

/-- Check canonical fields from the highest remaining register downwards. A failed word
comparison exits immediately. Charge the loop test, decrement, two loads, equality and
branch on each iteration, and one test for an empty prefix. -/
private def checkPrefix (a b : Fin 5 → Word w) : (k : ℕ) → k ≤ 5 → Bool × ℕ
  | 0, _ => (true, 1)
  | k + 1, hk =>
    if a ⟨k, hk⟩ = b ⟨k, hk⟩ then
      let r := checkPrefix a b k (by omega)
      (r.1, 6 + r.2)
    else (false, 6)

private theorem checkPrefix_spec (a b : Fin 5 → Word w) (k : ℕ) (hk : k ≤ 5) :
    (checkPrefix a b k hk).1 = true ↔ ∀ i : Fin 5, i.val < k → a i = b i := by
  induction k with
  | zero => simp [checkPrefix]
  | succ k ih =>
    rw [checkPrefix]
    split
    · rename_i he
      rw [ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
        · exact hall i h
        · exact (Fin.ext h : i = ⟨k, hk⟩) ▸ he
      · exact fun hall i hi ↦ hall i (Nat.lt_succ_of_lt hi)
    · rename_i hne
      simp only [Bool.false_eq_true, false_iff]
      exact fun hall ↦ hne (hall ⟨k, hk⟩ (Nat.lt_succ_self k))

private theorem checkPrefix_steps (a b : Fin 5 → Word w) (k : ℕ) (hk : k ≤ 5) :
    (checkPrefix a b k hk).2 ≤ 6 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [checkPrefix]
    split <;> dsimp
    · have := ih (by omega)
      omega
    · omega

/-- The `5*w` physical bits split into five successive word streams. -/
private def readField (b : Fin (5 * w) → Bool) (i : Fin 5) : Word w × ℕ :=
  scanWord (fun j ↦ b (finProdFinEquiv (i, j)))

private theorem readField_eq (b : Fin (5 * w) → Bool) (i : Fin 5) :
    (readField b i).1 = (arrayBits 5 w).symm b i := by
  rw [readField, scanWord_eq]
  apply (wordBits w).injective
  funext j
  rw [Equiv.apply_symm_apply]
  rw [← arrayBits_at, Equiv.apply_symm_apply]

/-- Scan the five words into registers and run the tag and canonical-field checks.
In addition to their measured costs, charge five register writes, ten operations for
dispatch and writing the five canonical words, and two for the final branch and return.
`some none` is the canonical empty record, and `none` rejects. -/
def decodeSlot (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) : Option (Option (WordRecord w)) × ℕ :=
  let f₀ := readField b 0
  let f₁ := readField b 1
  let f₂ := readField b 2
  let f₃ := readField b 3
  let f₄ := readField b 4
  let a := ![f₀.1, f₁.1, f₂.1, f₃.1, f₄.1]
  let parsed := parseSaved a
  let check := checkPrefix ((recordFormat hw).words parsed.1) a 5 le_rfl
  (if check.1 then some parsed.1 else none,
    f₀.2 + f₁.2 + f₂.2 + f₃.2 + f₄.2 + 5 + parsed.2 + 10 + check.2 + 2)

/-- The bounded decoder and the message format agree for every input bit string. -/
theorem decodeSlot_eq (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) :
    (decodeSlot hw b).1 = (recordFormat hw).decode b := by
  let a := (arrayBits 5 w).symm b
  have hv : ![(readField b 0).1, (readField b 1).1, (readField b 2).1, (readField b 3).1,
      (readField b 4).1] = a := by
    funext i
    fin_cases i <;> apply readField_eq
  have hcheck (u v : Fin 5 → Word w) : (checkPrefix u v 5 le_rfl).1 = true ↔ u = v := by
    rw [checkPrefix_spec]
    exact ⟨fun h ↦ funext (fun i ↦ h i i.isLt), fun h _ _ ↦ congrFun h _⟩
  simp only [decodeSlot, hv, Format.decode, hcheck, parseSaved_eq hw, Format.encode]
  have hc (x : Fin 5 → Word w) : arrayBits 5 w x = b ↔ x = a :=
    (arrayBits 5 w).eq_symm_apply.symm
  simp only [hc]
  rfl

theorem decodeSlot_cost (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) :
    (decodeSlot hw b).2 ≤ 64 * (w + 1) := by
  simp only [decodeSlot, readField, scanWord_steps]
  have hp := parseSaved_steps (w := w)
  have hc (a b : Fin 5 → Word w) := checkPrefix_steps a b 5 le_rfl
  grw [hp, hc]
  omega

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSuccessorDecodeCost.lean
section

/-!
# Word work to decode a successor message

The successor field of Lemma 10.1 comprises three control words and a five-word
record. The validator scans each word into a register once. It returns the parsed
successor together with a flag for equality with the canonical eight registers.
This separates parsing from rejection, including when the input is a clamped field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMSort

variable {w cap : ℕ}

private def scanFieldWord (b : Fin (8 * w) → Bool) (i : Fin 8) : Word w × ℕ :=
  scanWord fun j ↦ b (finProdFinEquiv (i, j))

private theorem scanFieldWord_value (b : Fin (8 * w) → Bool) (i : Fin 8) :
    (scanFieldWord b i).1 = (arrayBits 8 w).symm b i := by
  rw [scanFieldWord, scanWord_eq]
  apply (wordBits w).injective
  funext j
  rw [Equiv.apply_symm_apply, ← arrayBits_at, Equiv.apply_symm_apply]

/-- Each scan returns its word and operation count. The eight register writes are
charged once when saving the results. -/
private def scanEight (b : Fin (8 * w) → Bool) : (Fin 8 → Word w) × ℕ :=
  let f₀ := scanFieldWord b 0
  let f₁ := scanFieldWord b 1
  let f₂ := scanFieldWord b 2
  let f₃ := scanFieldWord b 3
  let f₄ := scanFieldWord b 4
  let f₅ := scanFieldWord b 5
  let f₆ := scanFieldWord b 6
  let f₇ := scanFieldWord b 7
  (![f₀.1, f₁.1, f₂.1, f₃.1, f₄.1, f₅.1, f₆.1, f₇.1],
    f₀.2 + f₁.2 + f₂.2 + f₃.2 + f₄.2 + f₅.2 + f₆.2 + f₇.2 + 8)

private theorem scanEight_value (b : Fin (8 * w) → Bool) :
    (scanEight b).1 = (arrayBits 8 w).symm b := by
  funext i
  fin_cases i <;> apply scanFieldWord_value

private def checkEight (a c : Fin 8 → Word w) : Bool :=
  (List.finRange 8).all fun i ↦ decide (a i = c i)

private theorem checkEight_valid (a c : Fin 8 → Word w) :
    checkEight a c = true ↔ a = c := by
  simp [checkEight, funext_iff]

/-- Parse the saved control and record fields and compare with the canonical words.
Allow 24 operations for dispatch (status, cost cap and up to three record tags)
and copying the payload. Allow 24 for forming the canonical control and record
words. Comparing eight registers costs at most six operations per register
(loop test, advance, two loads, equality and branch) plus the final test.
Returning the successor and flag costs two more writes. -/
def scanSuccessor (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (Successor w cap × Bool) × ℕ :=
  let saved := scanEight b
  let f := successorFormat hw hc
  let parsed := f.parse saved.1
  ((parsed, checkEight saved.1 (f.words parsed)), saved.2 + 24 + 24 + (6 * 8 + 1) + 2)

theorem scanSuccessor_value (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (scanSuccessor hw hc b).1.1 = (successorFormat hw hc).parse ((arrayBits 8 w).symm b) := by
  simp only [scanSuccessor, scanEight_value]

theorem scanSuccessor_valid (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (scanSuccessor hw hc b).1.2 = true ↔
      b = (successorFormat hw hc).encode ((successorFormat hw hc).parse ((arrayBits 8 w).symm b)) := by
  simp only [scanSuccessor, scanEight_value, checkEight_valid, Format.encode]
  exact (arrayBits 8 w).symm_apply_eq

theorem scanSuccessor_cost (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (scanSuccessor hw hc b).2 ≤ 224 * (w + 1) := by
  simp only [scanSuccessor, scanEight, scanFieldWord, scanWord_steps]
  omega

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortCost.lean
section

/-!
# Word work of the local bitonic validator

A site materializes its next block in a second array, scanning every local
offset once per layer. At a cross-site stride it reads both five-word fields
from the site's incident bit array. It validates both encodings, checks the
send against the current record, and uses the receive in the comparator.
Malformed fields set a failure flag. All loop lengths are public, including
on paths that have already set this flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization RAMMemory

variable {h d w : ℕ}

private abbrev Slot (w : ℕ) := OrderedSlot (Word w)

private def orderedRecord (r : Option (WordRecord w)) : Slot w := ⟨r.map WordRecord.record⟩

/-- Parse one record at its exact linear address in the incident bit array.
In addition to the word scan, each of its `5*w` reads adds the record's base
to the within-record bit index. -/
def readSlot (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2 ^ h)) : Option (OrderedSlot (Word w)) × ℕ :=
  let start := fieldStart h w s.phase s.stride dir.val i.val
  let decoded := decodeSlot hw (fun bit ↦ incident (start.eval + bit.val))
  (decoded.1.map orderedRecord, start.work + 5*w + decoded.2)

theorem readSlot_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2 ^ h)) : (readSlot hw incident s dir i).2 ≤ 21 + 5*w + 64*(w+1) := by
  unfold readSlot
  simp only [fieldStart_work]
  exact Nat.add_le_add_left (decodeSlot_cost ..) _

private def emptySlot : Slot w := ⟨none⟩

private def exchange (keepMin : Bool) (x y : Slot w) : Slot w × ℕ :=
  let cmp := compareSlots x y
  -- One Boolean equality, a branch and five word copies.
  (if cmp.1 == keepMin then x else y, cmp.2 + 7)

private theorem exchange_value (keepMin : Bool) (x y : Slot w) :
    (exchange keepMin x y).1 = if keepMin then min x y else max x y := by
  by_cases hle : x ≤ y
  · cases keepMin <;> simp [exchange, compareSlots_result, hle]
  · have hy := le_of_not_ge hle
    cases keepMin <;> simp [exchange, compareSlots_result, hle, min_eq_right hy, max_eq_left hy]

/-- Result of processing one wire offset in a local sorting layer, with its selected record,
validation flag, and work charge. -/
structure SiteRow (w : ℕ) where
  /-- Padded record selected by the comparator for this wire in the next layer. -/
  slot : OrderedSlot (Word w)
  /-- Per-offset validation flag. At a cross-site layer it checks both encodings and agreement
  of the outgoing record with the current wire. -/
  ok : Bool
  /-- Word operations charged to addressing, reading, checking, and comparing the records at
  this offset. -/
  steps : ℕ

/-- One bounded per-offset operation. Local strides have no incident fields.
The additional constant steps cover tag-presence checks, Boolean operations,
five output writes and offset-loop control. -/
def scanRow (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
    (current : Wires h (Slot w)) (i : Fin (2^h)) : SiteRow w :=
  let g := wireIndex h v.val i.val
  let p := wirePartner h v.val i.val s.stride
  let dir := directionBit h v.val i.val s.phase
  let keepMin := decide (g.eval < p.eval) == decide (dir.eval = 0)
  let addressWork := g.work + p.work + dir.work + 2
  if hc : h ≤ s.stride then
    let out := readSlot hw incident s 0 i
    let inc := readSlot hw incident s 1 i
    let sent := out.1.getD emptySlot
    let ab := compareSlots sent (current i)
    let ba := compareSlots (current i) sent
    let next := exchange keepMin (current i) (inc.1.getD emptySlot)
    ⟨next.1, out.1.isSome && inc.1.isSome && ab.1 && ba.1,
      addressWork + out.2 + inc.2 + ab.2 + ba.2 + next.2 + 20⟩
  else
    let other := current ⟨partner s.stride i, partner_lt i.isLt (Nat.lt_of_not_ge hc)⟩
    let next := exchange keepMin (current i) other
    -- Shift/xor for the local partner, plus writes and loop control.
    ⟨next.1, true, addressWork + next.2 + 12⟩

/-- What the local send and receive field parsers return for this layer.
The receive field comes from the unique designated partner. -/
def Loads (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (send : Sends h d s (Slot w))
    (v : Fin (2^d)) : Prop :=
  ∀ hc : h ≤ s.stride, ∀ i,
    (readSlot hw incident s 0 i).1 = some (send hc v i) ∧
    (readSlot hw incident s 1 i).1 = some (send hc (sourceSite s hc v) i)

private theorem exchange_orientation (first up : Bool) (x y : Slot w) :
    (exchange (first == up) x y).1 = if first then lower up x y else upper up y x := by
  rw [exchange_value]
  cases first <;> cases up <;> simp [lower, upper, min_comm, max_comm]

private theorem scanRow_spec (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (send : Sends h d s (Slot w)) (v : Fin (2^d)) (current : Wires h (Slot w))
    (i : Fin (2^h)) (hs : Loads hw incident s send v) :
    (scanRow hw incident s v current i).slot = localLayer s send v current i ∧
      ((scanRow hw incident s v current i).ok = true ↔ ∀ hc, send hc v i = current i) := by
  by_cases hc : h ≤ s.stride
  · obtain ⟨h₀, h₁⟩ := hs hc i
    simp only [scanRow, localLayer, hc, dite_true, h₀, h₁, Option.getD_some, Option.isSome_some,
      wireIndex_eval, wirePartner_eval, directionBit_eval, exchange_orientation, compareSlots_result,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    simp only [true_and]
    exact ⟨fun h _ ↦ le_antisymm h.1 h.2, fun he ↦ ⟨(he trivial).le, (he trivial).ge⟩⟩
  · simp [scanRow, localLayer, hc, exchange_orientation]

/-- Output array, status flag and work accumulated during a materialized
scan of one site block or of several consecutive layers. -/
structure Scan (h w : ℕ) where
  /-- The site’s array of padded records after the scanned sorting layers. -/
  block : Wires h (Slot w)
  /-- Conjunction of the per-offset validation flags over the layers processed by the scan. -/
  ok : Bool
  /-- Accumulated word work of the site’s scan, including the row charges and public loop
  overhead. -/
  steps : ℕ

/-- Tabulate all offsets into the next buffer, retaining the conjunction of
their flags. Each row is computed once. The two buffers can swap roles. -/
def scanLayer (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (v : Fin (2^d)) (current : Wires h (Slot w)) : Scan h w :=
  let rows := Vector.ofFn (scanRow hw incident s v current)
  ⟨fun i ↦ rows[i.val].slot, (List.ofFn (fun i : Fin (2^h) ↦ rows[i.val].ok)).all id,
    (∑ i : Fin (2^h), rows[i.val].steps) + 4⟩

/-- Public phase and stride loops. Rejection is latched, so the upper bound
also covers arbitrary messages after the first failing check. -/
def scanStages (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d)) :
    List (Stage (h+d)) → Wires h (Slot w) → Scan h w
  | [], current => ⟨current, true, 1⟩
  | s :: ss, current =>
    let step := scanLayer hw incident s v current
    let rest := scanStages hw incident v ss step.block
    ⟨rest.block, step.ok && rest.ok, step.steps + rest.steps + 5⟩

/-- Successful raw parsing of all chronological send/receive fields into
the corresponding records of a replay assignment. -/
def LoadsStages (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d)) :
    (ss : List (Stage (h+d))) → Fields h d (Slot w) ss → Prop
  | [], _ => True
  | s :: ss, fields => Loads hw incident s fields.1 v ∧ LoadsStages hw incident v ss fields.2

/-- Whenever the physical fields parse, this costed scan runs exactly the
local validator: it gives the same resulting records and the same decision. -/
theorem scanStages_spec (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (fields : Fields h d (Slot w) ss) (current : Wires h (Slot w))
    (hs : LoadsStages hw incident v ss fields) :
    (scanStages hw incident v ss current).block = replay v ss fields current ∧
      ((scanStages hw incident v ss current).ok = true ↔ checks v ss fields current) := by
  induction ss generalizing current with
  | nil => simp [scanStages, replay, checks]
  | cons s ss ih =>
    have hr := fun i ↦ scanRow_spec hw incident s fields.1 v current i hs.1
    have hblock : (scanLayer hw incident s v current).block = localLayer s fields.1 v current :=
      funext fun i ↦ by simpa [scanLayer] using (hr i).1
    have hok : (scanLayer hw incident s v current).ok = true ↔ ∀ hc, fields.1 hc v = current := by
      simp only [scanLayer, Vector.getElem_ofFn, List.all_eq_true, List.mem_ofFn, id_eq]
      constructor
      · intro hh hc
        funext i
        exact ((hr i).2.mp (hh _ ⟨i, rfl⟩)) hc
      · rintro hh _ ⟨i, rfl⟩
        exact (hr i).2.mpr fun hc ↦ congrFun (hh hc) i
    have ht := ih fields.2 (localLayer s fields.1 v current) hs.2
    simp only [scanStages, replay, checks, hblock, Bool.and_eq_true, hok, ht.1, ht.2, true_and]

private theorem canonical_of_readSlot (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (dir : Fin 2) (i : Fin (2 ^ h)) (hp : (readSlot hw incident s dir i).1.isSome = true) :
    ∃ r : Option (WordRecord w),
      (fun bit : Fin (5*w) ↦ incident ((fieldStart h w s.phase s.stride dir.val i.val).eval +
        bit.val)) = (recordFormat hw).encode r := by
  let bits := fun bit : Fin (5*w) ↦
    incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val)
  change ((decodeSlot hw bits).1.map orderedRecord).isSome = true at hp
  rw [decodeSlot_eq] at hp
  cases hp' : (recordFormat hw).decode bits with
  | none => simp [hp'] at hp
  | some r => exact ⟨r, ((recordFormat hw).decode_iff bits r).mp hp'⟩

/-- Passing the costed scan forces every raw send and receive field used by
this site to be a canonical encoding. A malformed tag or noncanonical
padding at any layer prevents acceptance. -/
theorem scanStages_canonical (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (current : Wires h (Slot w))
    (hp : (scanStages hw incident v ss current).ok = true) :
    ∀ s ∈ ss, h ≤ s.stride → ∀ dir : Fin 2, ∀ i : Fin (2^h), ∃ r : Option (WordRecord w),
      (fun bit : Fin (5*w) ↦ incident ((fieldStart h w s.phase s.stride dir.val i.val).eval +
        bit.val)) = (recordFormat hw).encode r := by
  induction ss generalizing current with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨hfirst, htail⟩ := Bool.and_eq_true_iff.mp hp
    intro t ht hc dir i
    rcases List.mem_cons.mp ht with rfl | hmem
    · have hr : (scanRow hw incident t v current i).ok = true := by
        simp only [scanLayer, Vector.getElem_ofFn] at hfirst
        exact List.all_eq_true.mp hfirst _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [scanRow, hc, dite_true, Bool.and_eq_true] at hr
      apply canonical_of_readSlot
      have hdir : dir = 0 ∨ dir = 1 := by
        have hv : dir.val = 0 ∨ dir.val = 1 := by have := dir.isLt; omega
        rcases hv with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hdir with rfl | rfl
      · exact hr.1.1.1
      · exact hr.1.1.2
    · exact ih _ htail t hmem hc dir i

/-- Work bound for one offset, including two arbitrary five-word fields on
a cross-site layer. -/
theorem scanRow_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
    (current : Wires h (Slot w)) (i : Fin (2^h)) :
    (scanRow hw incident s v current i).steps ≤ 1000 * (w+1) := by
  by_cases hc : h ≤ s.stride
  · have ho := readSlot_cost hw incident s 0 i
    have hi := readSlot_cost hw incident s 1 i
    simp only [scanRow, hc, dite_true, wireAddress_work, exchange, compareSlots_steps]
    omega
  · simp only [scanRow, hc, dite_false, wireAddress_work, exchange, compareSlots_steps]
    omega

theorem scanStages_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (current : Wires h (Slot w)) :
    (scanStages hw incident v ss current).steps ≤ 1 + ss.length * (2^h * (1000*(w+1)) + 9) := by
  induction ss generalizing current with
  | nil => simp [scanStages]
  | cons s ss ih =>
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ scanRow_cost hw incident s v current i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
    have ht := ih (scanLayer hw incident s v current).block
    simp only [scanStages, scanLayer, Vector.getElem_ofFn, List.length_cons, Nat.add_mul,
      Nat.one_mul, Fin.eta] at ht ⊢
    omega

/-- Exact public loop bound. The slot bound applies even when a field
encodes a bad tag or nonzero padding. -/
theorem sortScan_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).steps ≤
      1 + (h+d+1).choose 2 * (2^h * (1000*(w+1)) + 9) := by
  simpa using scanStages_cost hw incident v (phases (h+d) (h+d) le_rfl) current

/-- Emit the `k` stride entries of a phase directly onto a supplied suffix.
Each iteration tests and decrements the counter, writes the two stage words,
and links the new entry. -/
def emitStrides (b a : ℕ) (ha : a ≤ b) :
    (k : ℕ) → k ≤ a → List (Stage b) → List (Stage b) × ℕ
  | 0, _, tail => (tail, 1)
  | k+1, hk, tail =>
    let rest := emitStrides b a ha k (Nat.le_of_succ_le hk) tail
    (⟨a,k,hk,ha⟩ :: rest.1, rest.2 + 5)

private theorem emitStrides_spec (b a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    (tail : List (Stage b)) :
    emitStrides b a ha k hk tail = (strides b a ha k hk ++ tail, 1 + 5*k) := by
  induction k with
  | zero => simp [emitStrides, strides]
  | succ k ih => simp [emitStrides, strides, ih, Nat.mul_add, Nat.add_assoc]

/-- Generate the public chronological layer schedule in a single pass,
using a suffix accumulator. The construction copies each stage only once. -/
def emitPhases (b : ℕ) : (a : ℕ) → a ≤ b → List (Stage b) → List (Stage b) × ℕ
  | 0, _, tail => (tail, 1)
  | a+1, ha, tail =>
    let suffix := emitStrides b (a+1) ha (a+1) le_rfl tail
    let result := emitPhases b a (Nat.le_of_succ_le ha) suffix.1
    (result.1, suffix.2 + result.2 + 4)

/-- Exact word charge for emitting the public phase and stride schedule. -/
theorem emitPhases_spec (b a : ℕ) (ha : a ≤ b) (tail : List (Stage b)) :
    emitPhases b a ha tail = (phases b a ha ++ tail, 1 + 5*a + 5*(a+1).choose 2) := by
  induction a generalizing tail with
  | zero => simp [emitPhases, phases]
  | succ a ih =>
    simp only [emitPhases, emitStrides_spec, ih, phases, List.append_assoc,
      Nat.choose_succ_succ (a+1) 1, Nat.choose_one_right, Nat.reduceSucc, Prod.mk.injEq, true_and]
    omega

/-- Complete costed sorting subroutine, including the linear-time generation
of all comparator layers. -/
def scanSort (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) : Scan h w :=
  if h+d = 0 then ⟨current, true, 1⟩
  else
    let stages := emitPhases (h+d) (h+d) le_rfl []
    let run := scanStages hw incident v stages.1 current
    ⟨run.block, run.ok, stages.2 + run.steps + 1⟩

@[simp] theorem scanSort_block (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).block =
      (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).block := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    rfl
  · simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]

@[simp] theorem scanSort_ok (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).ok =
      (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).ok := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    rfl
  · simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]

private theorem layers_ge_phase (b : ℕ) : b ≤ (b+1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.choose_succ_succ (b+1) 1, Nat.choose_one_right]
    exact Nat.le_add_right ..

/-- All parsing, address computations, comparator applications and public
schedule generation in the sorting subroutine have a uniform word bound. -/
theorem scanSort_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).steps ≤
      1 + (h+d+1).choose 2 * (2^h * (1024*(w+1)) + 9) := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    simp [scanSort]
  · let L := (h+d+1).choose 2
    have hL : h+d ≤ L := layers_ge_phase (h+d)
    have hwork := sortScan_cost hw incident v current
    have hscale : 1 ≤ 2^h * (w+1) := Nat.mul_pos (Nat.two_pow_pos h) (Nat.succ_pos _)
    have hslack : 2^h * (1000*(w+1)) + 9 + 12 ≤ 2^h * (1024*(w+1)) + 9 := by
      rw [Nat.mul_left_comm (2^h) 1000, Nat.mul_left_comm (2^h) 1024]
      omega
    have hmain := Nat.mul_le_mul_left L hslack
    rw [Nat.mul_add L _ 12] at hmain
    simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]
    change _ ≤ 1 + L * (2^h * (1024*(w+1)) + 9)
    change _ ≤ 1 + L * (2^h * (1000*(w+1)) + 9) at hwork
    change 1 + 5*(h+d) + 5*L + _ + 1 ≤ _
    omega

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMValidatorSuccessor.lean
section

/-!
# Reading both successor fields at a site

The two eight-word fields occupy the first `16*w` incident bits in Lemma 10.1.
On an internal edge the site parses and checks the candidate successor. On a
missing edge it checks the zero clamp. The initial site supplies its own start
state, and the terminal site has no target cut. The same fields supply the
two records used in the predecessor check after sorting.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMLayout RAMSerialization

variable {d e w : ℕ}

/-- Read the contiguous field at base address `8*w*dir`. -/
def successorField (w : ℕ) (raw : ℕ → Bool) (dir : Fin 2) : Fin (8 * w) → Bool :=
  fun j ↦ raw (8 * w * dir.val + j.val)

private def zeroPrefix {n : ℕ} (b : Fin n → Bool) : (k : ℕ) → k ≤ n → Bool × ℕ
  | 0, _ => (true, 1)
  | k+1, hk =>
    if b ⟨k, hk⟩ then (false, 6)
    else
      let next := zeroPrefix b k (by omega)
      (next.1, 6 + next.2)

private theorem zeroPrefix_spec {n : ℕ} (b : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    (zeroPrefix b k hk).1 = true ↔ ∀ i : Fin n, i.val < k → b i = false := by
  induction k with
  | zero => simp [zeroPrefix]
  | succ k ih =>
    cases h : b ⟨k, hk⟩ with
    | true =>
      simp only [zeroPrefix, h, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact fun hall ↦ Bool.noConfusion (h.symm.trans (hall ⟨k, hk⟩ (by simp)))
    | false =>
      simp only [zeroPrefix, h, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
        · exact hall i hi
        · exact (Fin.ext hi : i = ⟨k, hk⟩) ▸ h
      · exact fun hall i hi ↦ hall i (Nat.lt_succ_of_lt hi)

private theorem zeroPrefix_all {n : ℕ} (b : Fin n → Bool) :
    (zeroPrefix b n le_rfl).1 = true ↔ b = fun _ ↦ false := by
  rw [zeroPrefix_spec]
  exact ⟨fun h ↦ funext fun i ↦ h i i.isLt, fun h i _ ↦ congrFun h i⟩

private theorem zeroPrefix_steps {n : ℕ} (b : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    (zeroPrefix b k hk).2 ≤ 6 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih (by omega)
    rw [zeroPrefix]
    split <;> dsimp <;> omega

private structure EdgeRead (w cap : ℕ) where
  value : Option (Successor w cap)
  valid : Bool
  steps : ℕ

/-- Computing the base costs two multiplications. Each decoder bit read adds
the base to its within-field offset. In the zero test this addition is already
included in the six operations per iteration (test, decrement, address, load,
branch on bit, loop branch). The four fixed operations cover base setup,
dispatch and return. -/
private def readEdge {cap : ℕ} (hw : 2 ≤ w) (hc : cap < 2 ^ w) (raw : ℕ → Bool)
    (dir : Fin 2) (present : Bool) : EdgeRead w cap :=
  let bits := successorField w raw dir
  if present then
    let decoded := scanSuccessor hw hc bits
    ⟨some decoded.1.1, decoded.1.2, decoded.2 + 8 * w + 4⟩
  else
    let check := zeroPrefix bits (8 * w) le_rfl
    ⟨none, check.1, check.2 + 4⟩

private theorem readEdge_cost {cap : ℕ} (hw : 2 ≤ w) (hc : cap < 2 ^ w)
    (raw : ℕ → Bool) (dir : Fin 2) (present : Bool) :
    (readEdge hw hc raw dir present).steps ≤ 236 * (w+1) := by
  cases present
  · have := zeroPrefix_steps (successorField w raw dir) _ le_rfl
    simp only [readEdge, Bool.false_eq_true, ↓reduceIte]
    omega
  · have := scanSuccessor_cost hw hc (successorField w raw dir)
    simp only [readEdge, ↓reduceIte]
    omega

private def successorCut {cap : ℕ} (s : Successor w cap) : Cut w :=
  ⟨s.cost.val, s.state⟩

private def successorRecord {cap : ℕ} (s : Successor w cap) : Option (Record (Word w)) :=
  s.lastRecord.map WordRecord.record

/-- The parts of the successor fields needed before and after the local sort. -/
structure SiteSuccessors (w : ℕ) where
  /-- Incoming cumulative cost and persistent state for the site, using the prescribed initial
  cut at the first site. -/
  input : Cut w
  /-- Outgoing successor cut when the site has a following processor in the chain. -/
  output : Option (Cut w)
  /-- Predecessor's final record recovered from the incoming successor field for the boundary
  check. -/
  received : Option (Record (Word w))
  /-- Final record carried by the site's outgoing successor field and checked against its local
  record sequence. -/
  sent : Option (Record (Word w))
  /-- Whether both successor fields pass their decoding checks, including the zero clamp where
  an edge is absent. -/
  valid : Bool

/-- Check both fields even on malformed input. The fixed allowance covers
site endpoint tests, copies of the selected cut and record registers, and
combining the two success flags. -/
def scanSuccessors (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (initial : Word w) (v : Fin (2^d))
    (raw : ℕ → Bool) : SiteSuccessors w × ℕ :=
  let inc := readEdge hw hc raw 1 (decide (0 < v.val))
  let out := readEdge hw hc raw 0 (decide (v.val + 1 < 2^d))
  (⟨(inc.value.map successorCut).getD ⟨0, some initial⟩, out.value.map successorCut,
    inc.value.bind successorRecord, out.value.bind successorRecord, out.valid && inc.valid⟩,
    inc.steps + out.steps + 32)

/-- A uniform bound on raw incident arrays, including nonzero end fields
and unrecognized tags. -/
theorem scanSuccessors_cost (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (initial : Word w)
    (v : Fin (2^d)) (raw : ℕ → Bool) :
    (scanSuccessors hw hc initial v raw).2 ≤ 512 * (w+1) := by
  simp only [scanSuccessors]
  have := readEdge_cost hw hc raw 1 (decide (0 < v.val))
  have := readEdge_cost hw hc raw 0 (decide (v.val + 1 < 2^d))
  omega

/-- The first conjunct of the outgoing encoding check. -/
def SuccessorSendOK (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  if h : v.val + 1 < 2^d then
    a.1 ⟨v.val, by omega⟩ = (messageBits hw hc (parseMessages hw hc a)).1 ⟨v.val, by omega⟩
  else True

/-- The first conjunct of the incoming encoding check. -/
def SuccessorReceiveOK (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  if h : 0 < v.val then
    a.1 ⟨v.val - 1, by have := v.isLt; omega⟩ =
      (messageBits hw hc (parseMessages hw hc a)).1 ⟨v.val - 1, by have := v.isLt; omega⟩
  else True

private theorem successorField_at (raw : ℕ → Bool) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) (hraw : ∀ slot, raw (offset d (2^e) w slot).val =
      (incidentEquiv d (2^e) w a).val (v, slot)) (dir : Fin 2) (j : Fin (8*w)) :
    successorField w raw dir j = (incidentEquiv d (2^e) w a).val (v, .inl (dir, j)) := by
  simpa [successorField, offset_successor] using hraw (.inl (dir, j))

private theorem send_read_spec (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : SendArrays d (2^e) w) (v : Fin (2^d)) (raw : ℕ → Bool)
    (hraw : ∀ slot, raw (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w a).val (v,slot)) :
    let out := readEdge hw hc raw 0 (decide (v.val + 1 < 2^d))
    (out.value = if h : v.val + 1 < 2^d then some ((parseMessages hw hc a).1 ⟨v.val, by omega⟩)
      else none) ∧ (out.valid = true ↔ SuccessorSendOK hw hc a v) := by
  by_cases hv : v.val + 1 < 2^d
  · let edge : Fin (2^d-1) := ⟨v.val, by omega⟩
    have he : successorField w raw 0 = a.1 edge := funext fun j ↦
      (successorField_at raw a v hraw 0 j).trans (incident_send a (.inl (edge, j)))
    simp only [hv, decide_true, readEdge, ↓reduceIte, ↓reduceDIte, he, scanSuccessor_value,
      scanSuccessor_valid, SuccessorSendOK]
    exact ⟨rfl, Iff.rfl⟩
  · have he : successorField w raw 0 = fun _ ↦ false := funext fun j ↦
      (successorField_at raw a v hraw 0 j).trans (incident_clamp a _ (peer_send_end v (by
        have := v.isLt; omega) j))
    simp [hv, readEdge, he, zeroPrefix_all, SuccessorSendOK]

private theorem receive_read_spec (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : SendArrays d (2^e) w) (v : Fin (2^d)) (raw : ℕ → Bool)
    (hraw : ∀ slot, raw (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w a).val (v,slot)) :
    let inc := readEdge hw hc raw 1 (decide (0 < v.val))
    (inc.value = if h : 0 < v.val then
      some ((parseMessages hw hc a).1 ⟨v.val-1, by have := v.isLt; omega⟩) else none) ∧
      (inc.valid = true ↔ SuccessorReceiveOK hw hc a v) := by
  by_cases hv : 0 < v.val
  · let edge : Fin (2^d-1) := ⟨v.val-1, by have := v.isLt; omega⟩
    have he : successorField w raw 1 = a.1 edge := funext fun j ↦
      (successorField_at raw a v hraw 1 j).trans (incident_receive_successor a v hv j)
    simp only [hv, decide_true, readEdge, ↓reduceIte, ↓reduceDIte, he, scanSuccessor_value,
      scanSuccessor_valid, SuccessorReceiveOK]
    exact ⟨rfl, Iff.rfl⟩
  · have he : successorField w raw 1 = fun _ ↦ false := funext fun j ↦
      (successorField_at raw a v hraw 1 j).trans (incident_clamp a _ (peer_receive_start v (by omega) j))
    simp [hv, readEdge, he, zeroPrefix_all, SuccessorReceiveOK]

/-- Match both cut registers, both record registers and the validity flag
to the typed site validator on its incident shared-bit assignment. -/
structure SiteSuccessors.Spec (s : SiteSuccessors w) (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (initial : Word w) (v : Fin (2^d)) (a : SendArrays d (2^e) w) : Prop where
  input_eq : s.input = inputCut ⟨0, some initial⟩ (unpackMessages (parseMessages hw hc a)).chain v
  output_eq : s.output = outputCut (unpackMessages (parseMessages hw hc a)).chain v
  received_eq : s.received = RAMBoundary.receive (unpackMessages (parseMessages hw hc a)).memory.lastRecords v
  sent_eq : s.sent = RAMBoundary.outgoing (unpackMessages (parseMessages hw hc a)).memory.lastRecords v
  valid_iff : s.valid = true ↔ SuccessorSendOK hw hc a v ∧ SuccessorReceiveOK hw hc a v

theorem scanSuccessors_spec (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (initial : Word w)
    (v : Fin (2^d)) (raw : ℕ → Bool) (a : SendArrays d (2^e) w)
    (hraw : ∀ slot, raw (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w a).val (v,slot)) :
    (scanSuccessors hw hc initial v raw).1.Spec hw hc initial v a := by
  obtain ⟨hout, hvalidOut⟩ := send_read_spec hw hc a v raw hraw
  obtain ⟨hin, hvalidIn⟩ := receive_read_spec hw hc a v raw hraw
  constructor
  · simp only [scanSuccessors, hin, inputCut]
    by_cases hv : 0 < v.val
    · simp [hv, Nat.ne_of_gt hv, successorCut, unpackMessages]
    · simp [show v.val = 0 by omega]
  · simp only [scanSuccessors, hout, outputCut]
    split <;> rfl
  · simp only [scanSuccessors, hin]
    rcases v with ⟨i, hi⟩
    cases i <;> rfl
  · simp only [scanSuccessors, hout, RAMBoundary.outgoing]
    split <;> rfl
  · simp only [scanSuccessors, Bool.and_eq_true, hvalidOut, hvalidIn]

end BurstRAM

end VPVNP
end Computability
end OAI

end

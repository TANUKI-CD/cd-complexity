-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMTapeSortRowAddressUnary
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.EvaluatorRadixDivision
import OAI.Computability.VPVNP.RAMTapeWordOperands
import OAI.Computability.VPVNP.StructuredStackCount
import OAI.Computability.VPVNP.StructuredStackClock
import Mathlib.Data.Fin.Tuple.Basic
import OAI.Computability.VPVNP.RAMSortBlockSlices
import OAI.Computability.VPVNP.QueryProgram
import OAI.Computability.VPVNP.RAMTapeSuccessorFields
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Basic

-- OAI/Computability/VPVNP/AffinePinIndex.lean
section

/-! # Computing packed pin-table offsets from the live binary row index

The little-endian index is consumed once. Its unary value is multiplied by
the stride of the table on scratch stacks. The multiplication preserves the
unary index and stride for the next table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace AffinePin.Index

open RAMTape EvaluatorRadixDivision

/-- The binary input, reversed bit stream, unary output, and scratch stacks for decoding a
coordinate index. -/
inductive Port where | bits | high | index | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Initialize the index decoder with the supplied bit streams, a unary index tally, and empty
scratch. -/
def bank (bits high : List Bool) (index : ℕ) : Stacks Port
  | .bits => bits | .high => high | .index => List.replicate index true | .tmp => []

private def unaryPorts : SortRowAddress.Unary.Port → Port
  | .bits => .high | .out => .index | .tmp => .tmp

/-- Reverse the little-endian index bits and decode them into a tally with one true marker per
unit of the index. -/
def decode : FiniteRoutine Port :=
  (reverseOnto .bits .high).followedBy (SortRowAddress.Unary.routine.onPorts unaryPorts)

theorem decode_runs (xs : List Bool) : ∃ k ≤ 7*TapeWord.value xs + 6*xs.length+2,
    decode.Runs k (bank xs [] 0) (bank [] [] (TapeWord.value xs)) := by
  have rev := reverseOnto_runs (src := Port.bits) (dst := .high) (by decide)
    (bank xs [] 0) (bank [] xs.reverse 0) rfl (by simp [bank])
    (by intro j h h'; cases j <;> first | rfl | exact (h rfl).elim | exact (h' rfl).elim)
  obtain ⟨k,hk,hr⟩ := SortRowAddress.Unary.runs xs
  have dec : (SortRowAddress.Unary.routine.onPorts unaryPorts).Runs k (bank [] xs.reverse 0)
      (bank [] [] (TapeWord.value xs)) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) hr
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · intro j hj; cases j <;> first | rfl | exact (hj .bits rfl).elim | exact (hj .out rfl).elim
  refine ⟨_, ?_, rev.followedBy dec⟩
  change 2*xs.length+1+k ≤ _
  omega

/-- Tally stacks for an index, stride, and accumulated offset together with the two work stacks
for multiplication. -/
inductive OffsetPort where | index | stride | offset | outer | tmp
  deriving DecidableEq

instance : Fintype OffsetPort := derive_fintype% _

/-- Set the index, stride, and offset tallies to the supplied natural numbers and initialize
the two work tallies to zero. -/
def tallies (index stride offset : ℕ) : Tally.State OffsetPort
  | .index => index | .stride => stride | .offset => offset | _ => 0

/-- Add the product of the unary index and stride to the offset tally while preserving the
index and stride. -/
def scale : FiniteRoutine OffsetPort :=
  .ofRoutine (Tally.mulAdd .index .stride .offset .outer .tmp)

theorem scale_runs (i w : ℕ) : scale.Runs (i*(5*w+6)+2)
    (Tally.encode (tallies i w 0)) (Tally.encode (tallies i w (i*w))) := by
  have h := Tally.mulAdd_runs (K := OffsetPort) .index .stride .offset .outer .tmp
    (by decide) (tallies i w 0) rfl rfl
  have upd : Function.update (tallies i w 0) OffsetPort.offset
      ((tallies i w 0) .offset + (tallies i w 0) .index * (tallies i w 0) .stride) =
      tallies i w (i*w) := by
    funext j; cases j <;> simp [tallies]
  rwa [upd] at h

end AffinePin.Index

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeISAOperand.lean
section

/-!
# Architectural operand staging and scratch cleanup

Copies may read architectural, public, or temporary stacks. Two reserved
work stacks hold the reversed source and output during a copy. A same-register
copy is a separate no-op in the instruction dispatcher. Other instructions
stage their inputs before writing a destination that aliases an input.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM

variable {r k w : ℕ}

/-- The port avoids work stacks 14 and 15, both reserved by operand copying. -/
def copySafe (i : Port r k) := i ≠ .work 14 ∧ i ≠ .work 15

/-- Route a copying scan to the source, destination, and the two reserved work stacks. -/
def copyPorts (src dst : Port r k) : ScanPort → Port r k
  | .left => src
  | .right => .work 14
  | .tmp => .work 15
  | .out => dst

theorem copyPorts_injective {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src)
    (ht : copySafe dst) : Function.Injective (copyPorts src dst) := by
  obtain ⟨hs₁, hs₂⟩ := hs
  obtain ⟨ht₁, ht₂⟩ := ht
  have hw : (Port.work 14 : Port r k) ≠ .work 15 := fun he => (by decide : (14 : Fin 16) ≠ 15) (Port.work.inj he)
  intro i j he
  cases i <;> cases j <;> simp_all [copyPorts]

private theorem install_copy {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) (out : List Bool) :
    installStacks (copyPorts src dst) s (scanStacks (s src) [] [] out) = Function.update s dst out := by
  have hp := copyPorts_injective hd hs ht
  funext j
  by_cases h : ∃ i, copyPorts src dst i = j
  · obtain ⟨i, rfl⟩ := h
    rw [installStacks_at hp]
    cases i <;> simp [copyPorts, scanStacks, Function.update, hd, Ne.symm ht.1, Ne.symm ht.2, h14, h15]
  · have hj : j ≠ dst := fun he => h ⟨.out, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp h), Function.update_of_ne hj]

private def operandReturn {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

private theorem operandReturn_halts {A : Type} (step : A → Bool → Bool × A) :
    ∀ q, operandReturn q = true → ((Operand.code step) q).returns = true := by
  intro q h
  cases q <;> simp_all [operandReturn, Operand.code]

/-- Copy a word from the source port to the destination with the finite operand scan. -/
def loadOperand (src dst : Port r k) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code Operand.copyBit) (copyPorts src dst) (.clear ()) operandReturn

theorem loadOperand_runs {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) :
    (loadOperand src dst).Runs ((s dst).length + 7 * (s src).length + 3) s (Function.update s dst (s src)) := by
  have h := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl rfl (operandReturn_halts _) s (Operand.copy_run (s src) (s dst))
  rwa [install_copy hd hs ht s h14 h15, Function.update_eq_self, install_copy hd hs ht s h14 h15] at h

/-- Clear a stack by popping until the first empty test. -/
def clearPort (i : Port r k) : FiniteRoutine (Port r k) := FiniteRoutine.ofRoutine {
  entry := ()
  code := fun _ => .pop i fun b => b.map fun _ => () }

theorem clearPort_runs (i : Port r k) (s : Stacks (Port r k)) :
    (clearPort i).Runs ((s i).length + 1) s (Function.update s i []) := by
  suffices h : ∀ xs (t : Stacks (Port r k)), t i = xs →
      (clearPort i).Runs (xs.length + 1) t (Function.update t i []) by exact h _ s rfl
  intro xs
  induction xs with
  | nil =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    exact .cons hs (.nil ..)
  | cons b xs ih =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    have hr := ih (Function.update t i xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hs hr

/-- Load a fixed natural literal into the destination register using the persistent word to
determine the bit width. -/
def loadLiteral (n : ℕ) (dst : Fin r) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code (Operand.literalBit n)) (copyPorts .persistent (.reg dst))
    (.clear (Fin.last n)) operandReturn

theorem loadLiteral_run (n : ℕ) (dst : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (reg : Fin r → Word w) (log : PrivateRAM.WriteLog w) :
    (loadLiteral n dst).Runs (8*w+3) (bank pub persist reg log)
      (bank pub persist (Function.update reg dst (Fin.ofNat (2^w) n)) log) := by
  let s := bank pub persist reg log
  obtain ⟨exit, h⟩ := Operand.literal_run n persist (s (.reg dst))
  have hd : (Port.persistent : Port r k) ≠ .reg dst := by simp
  have hs : copySafe (Port.persistent : Port r k) := by simp [copySafe]
  have ht : copySafe (Port.reg dst : Port r k) := by simp [copySafe]
  have hr := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl (exit := .done exit) rfl (operandReturn_halts _) s h
  change (loadLiteral n dst).Runs ((s (.reg dst)).length + 7*w+3)
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (s (.reg dst))))
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (wordBits (Fin.ofNat _ n)))) at hr
  rw [install_copy hd hs ht s rfl rfl, Function.update_eq_self, install_copy hd hs ht s rfl rfl] at hr
  dsimp only [s] at hr
  rw [bank_updateReg] at hr
  convert hr using 1
  change 8*w+3 = (wordBits (reg dst)).length + 7*w+3
  rw [length_wordBits]
  omega

/-- A fresh call may initially have empty registers. The width template in
the persistent port determines the literal independently of the old register. -/
theorem loadLiteral_at (n : ℕ) (dst : Fin r) (s : Stacks (Port r k)) (persist : Word w)
    (hp : s .persistent = wordBits persist) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) :
    (loadLiteral n dst).Runs ((s (.reg dst)).length + 7*w+3) s
      (Function.update s (.reg dst) (wordBits (Fin.ofNat (2^w) n))) := by
  obtain ⟨exit, h⟩ := Operand.literal_run n persist (s (.reg dst))
  have hd : (Port.persistent : Port r k) ≠ .reg dst := by simp
  have hs : copySafe (Port.persistent : Port r k) := by simp [copySafe]
  have ht : copySafe (Port.reg dst : Port r k) := by simp [copySafe]
  have hr := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl (exit := .done exit) rfl (operandReturn_halts _) s h
  rw [← hp] at hr
  rw [install_copy hd hs ht s h14 h15, Function.update_eq_self, install_copy hd hs ht s h14 h15] at hr
  exact hr

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordISAClear.lean
section

/-!
# Clearing a finite set of work stacks

An opcode may retain intermediate words at its return boundary. The caller
clears those stacks before the next instruction, using one pop per bit and
one empty-stack test per selected stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

variable {r k : ℕ}

/-- Clear each listed port by popping its bits until the stack is empty, then return. -/
def clearList : List (Port r k) → FiniteRoutine (Port r k)
  | [] => .ret
  | k :: ks => (clearPort k).followedBy (clearList ks)

/-- Clearing a stack twice has the same result as clearing it once. -/
def cleared (ks : List (Port r k)) (s : Stacks (Port r k)) : Stacks (Port r k) := fun i => if i ∈ ks then [] else s i

theorem clearList_runs (ks : List (Port r k)) (s : Stacks (Port r k)) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ n ≤ ks.length * (bound + 1) + 1, (clearList ks).Runs n s (cleared ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : cleared [] s = s := by funext i; simp [cleared]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨t, ht, run⟩ := ih (Function.update s k []) (by
      intro i hi
      by_cases he : i = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h i (List.mem_cons_of_mem _ hi))
    have he : cleared ks (Function.update s k []) = cleared (k :: ks) s := by
      funext i
      by_cases hk : i = k <;> by_cases hi : i ∈ ks <;> simp [cleared, hk, hi]
    rw [he] at run
    refine ⟨(s k).length + 1 + t, ?_, (clearPort_runs k s).followedBy run⟩
    have hh := h k (by simp)
    simp only [List.length_cons, Nat.succ_mul]
    omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeISAComparison.lean
section

/-!
# Register comparisons for the conditional-jump dispatcher

The two operands are copied into independent work stacks before the scan,
even if both names refer to the same register. The scan returns one Boolean
at work port zero and empties the rest of its scratch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ}

private def comparisonPorts : ScanPort → Port r k
  | .left => .work 0
  | .right => .work 1
  | .tmp => .work 2
  | .out => .work 3

private theorem comparisonPorts_injective : Function.Injective (comparisonPorts (r := r) (k := k)) := by
  intro i j h
  cases i <;> cases j <;> first | rfl | exact False.elim (of_decide_eq_false rfl (Port.work.inj h))

private def testRoutine (op : Comparison.Op) : FiniteRoutine (Port r k) := FiniteRoutine.ofRoutine {
  entry := Comparison.State.scan (.left op.initial)
  code := fun
    | .done bit => .push (.work 0) bit none
    | q@(.scan _) => (Comparison.code op q).rename comparisonPorts some }

/-- Stage both operands, run the comparison, and return with one decision bit. -/
def compareRegs (op : Comparison.Op) (x y : Fin r) : FiniteRoutine (Port r k) :=
  ((loadOperand (.reg x) (.work 0)).followedBy (loadOperand (.reg y) (.work 1))).followedBy
    (testRoutine op)

theorem compareRegs_run (op : Comparison.Op) (x y : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    (compareRegs op x y).Runs (20 * w + 10) (bank pub persistent reg log)
      (Function.update (bank pub persistent reg log) (.work 0) [op.eval (reg x) (reg y)]) := by
  let s := bank pub persistent reg log
  let s₁ := Function.update s (.work 0) (wordBits (reg x))
  let s₂ := Function.update s₁ (.work 1) (wordBits (reg y))
  have hx : (loadOperand (.reg x) (.work 0)).Runs (7*w+3) s s₁ := by
    simpa only [s, s₁, bank, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg x) (dst := .work 0) (by simp)
        (by simp [copySafe]) (by simp [copySafe]) s rfl rfl
  have hy : (loadOperand (.reg y) (.work 1)).Runs (7*w+3) s₁ s₂ := by
    have h := loadOperand_runs (src := .reg y) (dst := .work 1) (by simp)
      (by simp [copySafe]) (by simp [copySafe]) s₁ (by rfl) (by rfl)
    change (loadOperand _ _).Runs (0 + 7 * (wordBits (reg y)).length + 3) s₁ s₂ at h
    simpa only [length_wordBits, Nat.zero_add] using h
  let kernel := testRoutine (r := r) (k := k) op
  let flag := op.eval (reg x) (reg y)
  have rows (q : Comparison.State) (hq : (Comparison.code op q).returns = false) :
      kernel.body.standalone (some q) = (Comparison.code op q).rename comparisonPorts some := by
    cases q with
    | scan => rfl
    | done => contradiction
  have scan := (Comparison.word_run op (reg x) (reg y)).lift comparisonPorts
    comparisonPorts_injective some s rows
  have hin : installStacks comparisonPorts s (scanStacks (wordBits (reg x)) (wordBits (reg y)) [] []) =
      s₂ := by
    apply installStacks_frame comparisonPorts_injective
    · intro i
      cases i <;> rfl
    · intro j hj
      exact (Function.update_of_ne (Ne.symm (hj .right)) ..).trans
        (Function.update_of_ne (Ne.symm (hj .left)) ..)
  have hout : installStacks comparisonPorts s (scanStacks [] [] [] []) = s :=
    installStacks_eq comparisonPorts_injective s _ (fun i => by cases i <;> rfl)
  rw [hin, hout] at scan
  have push : StackRuns kernel.body.standalone 1 (some (.done flag)) s none
      (Function.update s (.work 0) [flag]) := .cons (.push rfl) (.nil ..)
  have test : kernel.Runs ((6*w+3)+1) s₂ (Function.update s (.work 0) [flag]) := scan.trans push
  rw [show 20 * w + 10 = (7*w+3 + (7*w+3)) + ((6*w+3)+1) by omega]
  exact FiniteRoutine.Runs.followedBy (FiniteRoutine.Runs.followedBy hx hy) test

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeStackAccess.lean
section

/-!
# A literal stack operation at any address

The machine returns to the beginning of the packed stack bank with empty
scratch. The exact cost depends on the number of preceding cells, not on
the value stored in the addressed stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

/-- The primary tape's complete representation of a finite stack bank. -/
def packed (s : Stacks (Fin k)) := fields (List.ofFn s)

/-- Stack fields before the selected ordinal in the packed bank. -/
def before (s : Stacks (Fin k)) (i : Fin k) := (List.ofFn s).take i.val
/-- Stack fields after the selected ordinal in the packed bank. -/
def later (s : Stacks (Fin k)) (i : Fin k) := (List.ofFn s).drop (i.val+1)

theorem length_before (s : Stacks (Fin k)) (i : Fin k) : (before s i).length = i.val := by
  simp [before]

private theorem fields_append (ss tt : List (List Bool)) :
    fields (ss ++ tt) = fields ss ++ fields tt := List.flatMap_append ..

private theorem ofFn_set (s : Stacks (Fin k)) (i : Fin k) (a : List Bool) :
    List.ofFn (Function.update s i a) = (List.ofFn s).set i.val a := by
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [List.getElem_ofFn, List.getElem_set]
  by_cases he : i.val = j
  · subst j
    simp
  · simp [he, Function.update_of_ne (show (⟨j, by simpa using hj⟩ : Fin k) ≠ i by
      intro h; exact he (congrArg Fin.val h).symm)]

theorem packed_set (s : Stacks (Fin k)) (i : Fin k) (a : List Bool) :
    packed (Function.update s i a) = fields (before s i) ++ a.map bit ++ 0 :: fields (later s i) := by
  simp only [packed, ofFn_set, List.set_eq_take_append_cons_drop, List.length_ofFn,
    i.isLt, ↓reduceIte, fields_append, fields_cons, List.append_assoc, before, later]

theorem packed_split (s : Stacks (Fin k)) (i : Fin k) :
    packed s = fields (before s i) ++ (s i).map bit ++ 0 :: fields (later s i) := by
  simpa using packed_set s i (s i)

private theorem reach (q : Q) (s : Stacks (Fin k)) (i : Fin k)
    (h : ∀ a b, rows code (.ready q) a b = .one (.next (.seek q i.castSucc) a 0 b 0)) :
    Runs (rows code) (3 * (fields (before s i)).length + 1) (.ready q) (tapeList (packed s))
      (tapeList []) (.seek q 0) (tapeList ((s i).map bit ++ 0 :: fields (later s i)))
      (tapeList (scratch (fields (before s i)).reverse)) := by
  apply Runs.cons (h _ _)
  simp only [update_stay]
  rw [packed_split s i, List.append_assoc]
  have hp := seek_run code q (before s i) (by simp [length_before]) ((s i).map bit ++ 0 :: fields (later s i)) []
  have hi : (⟨(before s i).length, by rw [length_before]; omega⟩ : Fin (k+1)) = i.castSucc :=
    Fin.ext (length_before s i)
  rw [hi] at hp
  simpa [scratch] using hp

theorem push_run {q q' : Q} {i : Fin k} {b : Bool} (h : code q = .push i b q')
    (s : Stacks (Fin k)) :
    Runs (rows code) (6 * (fields (before s i)).length + 4) (.ready q) (tapeList (packed s)) (tapeList [])
      (.ready q') (tapeList (packed (Function.update s i (b :: s i)))) (tapeList []) := by
  let pre := fields (before s i)
  let data := (s i).map bit ++ 0 :: fields (later s i)
  have hr := reach code q s i (by simp [rows, h])
  have hp : Runs (rows code) 2 (.seek q 0) (tapeList data) (tapeList (scratch pre.reverse))
      (.restore q') (tapeList (bit b :: data)) (tapeList (scratch pre.reverse)) := by
    apply Runs.cons (show rows code (.seek q 0) _ _ = .one (.next (.pushing q' b) (tapeList data).head 1 (tapeList (scratch pre.reverse)).head 0)
      by simp [rows, h])
    simp only [left_for_push, update_stay]
    apply Runs.cons rfl
    simp only [replace_top, update_stay]
    exact .nil ..
  have hs := (hr.trans hp).trans (restore_run code q' pre.reverse (bit b :: data))
  simp only [List.length_reverse, List.reverse_reverse] at hs
  rw [packed_set, List.append_assoc, List.map_cons, List.cons_append]
  convert hs using 1
  dsimp [pre]
  omega

theorem pop_run {q : Q} {i : Fin k} {f : Option Bool → Q} (h : code q = .pop i f)
    (s : Stacks (Fin k)) :
    Runs (rows code) (6 * (fields (before s i)).length + 3) (.ready q) (tapeList (packed s)) (tapeList [])
      (.ready (f (s i).head?)) (tapeList (packed (Function.update s i (s i).tail))) (tapeList []) := by
  let pre := fields (before s i)
  let suffix := 0 :: fields (later s i)
  have hr := reach code q s i (by simp [rows, h])
  have hp : Runs (rows code) 1 (.seek q 0) (tapeList ((s i).map bit ++ suffix))
      (tapeList (scratch pre.reverse)) (.restore (f (s i).head?))
      (tapeList ((s i).tail.map bit ++ suffix)) (tapeList (scratch pre.reverse)) := by
    cases hh : s i with
    | nil =>
      have hs := Runs.single (code := rows code) (q := .seek q 0) (t := tapeList suffix)
        (u := tapeList (scratch pre.reverse))
        (show rows code (.seek q 0) _ _ = .one (.next (.restore (f none)) (tapeList suffix).head 0 (tapeList (scratch pre.reverse)).head 0) by simp [rows, h, suffix])
      simpa [update_stay] using hs
    | cons b bs =>
      have hs := Runs.single (code := rows code) (q := .seek q 0)
        (t := tapeList (bit b :: (bs.map bit ++ suffix))) (u := tapeList (scratch pre.reverse))
        (show rows code (.seek q 0) _ _ = .one (.next (.restore (f (some b))) 0 2 (tapeList (scratch pre.reverse)).head 0)
          by cases b <;> simp [rows, h, bit])
      simpa [pop_cell, update_stay] using hs
  have hs := (hr.trans hp).trans (restore_run code (f (s i).head?) pre.reverse ((s i).tail.map bit ++ suffix))
  simp only [List.length_reverse, List.reverse_reverse] at hs
  rw [packed_set, List.append_assoc]
  convert hs using 1
  dsimp [pre]
  omega

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeStackClock.lean
section

/-!
# Path counts and clock of the physical stack interpreter

At most one packed cell is added by each stack instruction. Seeking and
restoring any stack costs at most six transitions per preceding cell, plus
four for dispatch and the operation itself. Every virtual choice is a
single literal two-record row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

private theorem before_le (s : Stacks (Fin k)) (i : Fin k) :
    (fields (before s i)).length ≤ (packed s).length := by
  rw [packed_split s i]
  simp

theorem step_size {s s' : Stacks (Fin k)} {q q' : Q} (h : StackStep code q s q' s') :
    (packed s').length ≤ (packed s).length + 1 := by
  cases h with
  | goto => omega
  | push =>
    rename_i i b _
    rw [packed_set, packed_split s i]
    simp
    omega
  | pop =>
    rename_i i _ _
    rw [packed_set, packed_split s i]
    simp
    omega

theorem step_run {s s' : Stacks (Fin k)} {q q' : Q} (h : StackStep code q s q' s') :
    ∃ ticks ≤ 6*(packed s).length+4, Runs (rows code) ticks
      (.ready q) (tapeList (packed s)) (tapeList []) (.ready q') (tapeList (packed s')) (tapeList []) := by
  cases h with
  | push h =>
    exact ⟨_, Nat.add_le_add_right (Nat.mul_le_mul_left 6 (before_le ..)) _, push_run code h s⟩
  | pop h =>
    rename_i i f
    have hb := before_le s i
    exact ⟨_, by omega, pop_run code h s⟩
  | goto h =>
    refine ⟨1, by omega, ?_⟩
    apply Runs.cons (show rows code (.ready q) _ _ =
      .one (.next (.ready q') (tapeList (packed s)).head 0 (tapeList []).head 0) by simp [rows, h])
    simp only [update_stay]
    exact .nil ..

variable [Fintype Q]

/-- Accepting path count on the packed primary tape and initially empty scratch tape. -/
noncomputable abbrev physical (start : Q) (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) :=
  count (.ready start) (rows code) ticks (.ready q) (tapeList (packed s)) (tapeList [])

private theorem count_step (start : Q) {t B ticks : ℕ} {q s q' s'}
    (h : StackStep code q s q' s') (hsize : (packed s).length+t+1 ≤ B)
    (hclock : (t+1)*(6*B+4) ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4) ≤ left →
      physical code start left q' s' = stackPaths code t q' s') :
    physical code start ticks q s = stackPaths code t q' s' := by
  obtain ⟨d, hd, run⟩ := step_run code h
  have hg := step_size code h
  have hb : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at hclock
  have he : ticks - d + d = ticks := by omega
  have hr := run.count (.ready start) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- All virtual leaves have been reached by the indicated physical clock.
This compares the actual integer path counts, with repeated targets counted
once per incoming branch slot. -/
theorem physical_eq (start : Q) (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (hsize : (packed s).length+t ≤ B)
    (hclock : t*(6*B+4) ≤ ticks) :
    physical code start ticks q s = stackPaths code t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [stackPaths, h]
      exact count_step code start (.push h) (by omega) hclock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [stackPaths, h]
      exact count_step code start (.pop h) (by omega) hclock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [stackPaths, h]
      exact count_step code start (.goto h) (by omega) hclock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at hclock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      change count _ _ (ticks+1) _ _ _ = _
      rw [paths_step]
      simp only [rows, h, after, update_stay, stackPaths]
      exact congrArg₂ Nat.add (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at hclock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      change count _ _ (ticks+1) _ _ _ = _
      rw [paths_step]
      simp only [rows, h, after, stackPaths]

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeCoefficient.lean
section

/-!
# Fixed bit-stack processors as literal coefficients of the integer family

The original raw input is already the contents of stack zero. The blank tail
of that tape supplies the separators of every unused stack. Consequently the
table reads its own prefix in exactly the same way as any subsequent bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine Turing BurstRAM

variable {k : ℕ} {Q : Type*} [Fintype Q]

/-- The concrete universal-machine program that simulates the indexed stack code. -/
noncomputable abbrev program (code : StackCode (Fin (k+1)) Q) (start : Q) : Program :=
  compile (.ready start) (rows code)

/-- Put the input word on the first stack and initialize the others to empty. -/
def inputStacks (input : Word) : Stacks (Fin (k+1)) := Fin.cons input (fun _ => [])

private theorem empty_fields (n : ℕ) : fields (List.replicate n []) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem packed_input (input : Word) :
    packed (inputStacks (k := k) input) = input.map bit ++ List.replicate (k+1) 0 := by
  simp [packed, inputStacks, List.ofFn_succ, empty_fields, List.replicate_succ]

theorem physical_initial (code : StackCode (Fin (k+1)) Q) (start : Q) (input : Word) :
    initial (program code start) input = running (.ready start) (.ready start)
      (tapeList (packed (inputStacks (k := k) input))) (tapeList []) := by
  rw [initial_eq_running, packed_input]
  have he : ListBlank.mk (input.map bit ++ List.replicate (k+1) 0) = ListBlank.mk (input.map bit) :=
    Quotient.sound (Or.inr ⟨k+1, rfl⟩)
  exact congrArg (fun r => running (Phase.ready (k := k+1) start) (.ready start) (Tape.mk' (ListBlank.mk []) r) (tapeList [])) he.symm

theorem input_count (code : StackCode (Fin (k+1)) Q) (start : Q) (input : Word) (T ticks : ℕ)
    (stops : StopsWithin code T start (inputStacks input))
    (clock : T * (6 * (input.length + (k+1) + T) + 4) ≤ ticks) :
    paths (program code start) ticks (initial (program code start) input) =
      stackPaths code T start (inputStacks input) := by
  rw [physical_initial]
  apply physical_eq code start T start _ _ ticks stops _ clock
  simp [packed_input]

/-- The same prefix serves every length and every payload that fits the
clock. All branch counts include the literal table's prefix in the input. -/
theorem prefix_count (code : StackCode (Fin (k+1)) Q) (start : Q) (payload : Word) (T : ℕ)
    (stops : StopsWithin code T start (inputStacks (programPrefix (program code start) ++ payload)))
    (clock : let n := (programPrefix (program code start)).length + payload.length
      T * (6 * (n + (k+1) + T) + 4) ≤ n^clockExponent) :
    acceptingCount ((programPrefix (program code start) ++ payload).get) =
      stackPaths code T start (inputStacks (programPrefix (program code start) ++ payload)) := by
  simp only [acceptingCount, List.ofFn_get, decode_programPrefix]
  apply input_count _ _ _ _ _ stops
  simpa only [List.length_append] using clock

/-- The processor receives exactly its local fields and the shared prefix
under the length-`n` site encoding used by the contraction. -/
theorem site_count (code : StackCode (Fin (k+1)) Q) (start : Q) (n T : ℕ) {d H w : ℕ}
    (v : Fin (2^d)) (hdr : ProcessorInput.Header) (inc : Fin (RAMLayout.width d H w) → Bool)
    (fits : ProcessorInput.Fits (program code start) n d H w)
    (stops : StopsWithin code T start (inputStacks (ProcessorInput.tape (program code start) n v hdr inc)))
    (clock : T * (6 * (n + (k+1) + T) + 4) ≤ n^clockExponent) :
    acceptingCount (ProcessorInput.encode (program code start) n v hdr inc fits) =
      stackPaths code T start (inputStacks (ProcessorInput.tape (program code start) n v hdr inc)) := by
  rw [ProcessorInput.coefficient]
  apply input_count _ _ _ _ _ stops
  simpa only [ProcessorInput.length_tape _ _ _ _ fits] using clock

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeNamed.lean
section

/-!
# Named stack ports for the literal coefficient machine

Port zero receives the raw input tape. All other labels in the finite bank
are sent to distinct positive ports, so a program can be compiled directly
from its named stack control. Renaming preserves each branch's halting bound
and the integer count of accepting paths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Relabel a finite-control machine with all instructions preserved,
including both targets of each binary choice. -/
theorem stopsWithin_lift {K L Q R : Type*} [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {target : StackCode L R} (ports : K → L)
    (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels)
    (n : ℕ) (q : Q) (s : Stacks K) :
    StopsWithin target n (labels q) (installStacks ports base s) ↔ StopsWithin src n q s := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    rw [StopsWithin, hc, StopsWithin]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih]

namespace StackCompiler

open UniversalMachine BurstRAM

variable {K Q : Type*} [Fintype K] [DecidableEq K]

/-- The physical compiler uses a spare positive port to avoid subtracting
one from the bank size when moving the designated input to port zero. -/
noncomputable def labeledPort (inputPort p : K) : Fin (Fintype.card K + 1) :=
  if p = inputPort then 0 else (Fintype.equivFin K p).succ

theorem labeledPort_injective (inputPort : K) : Function.Injective (labeledPort inputPort) := by
  intro i j h
  by_cases hi : i = inputPort <;> by_cases hj : j = inputPort <;>
    simp_all [labeledPort, Fin.succ_inj]
  exact (Fin.succ_ne_zero _ h.symm).elim

/-- Relocate the named stack instructions to numerical stack indices. -/
noncomputable def labeledCode (inputPort : K) (code : StackCode K Q) : StackCode (Fin (Fintype.card K + 1)) Q :=
  fun q => (code q).rename (labeledPort inputPort) id

/-- Initialize the designated input stack with the raw input word. -/
def labeledInput (inputPort : K) (raw : Word) : Stacks K :=
  fun p => if p = inputPort then raw else []

theorem installedInput (inputPort : K) (raw : Word) :
    installStacks (labeledPort inputPort) (inputStacks raw) (labeledInput inputPort raw) = inputStacks raw := by
  apply installStacks_eq (labeledPort_injective inputPort)
  intro p
  by_cases h : p = inputPort <;> simp [h, labeledPort, labeledInput, inputStacks]

variable [Fintype Q]

/-- The literal universal-machine program for the named stack machine. -/
noncomputable abbrev labeledProgram (inputPort : K) (code : StackCode K Q) (start : Q) : Program :=
  program (labeledCode inputPort code) start

/-- The fixed two-tape table for a labeled stack program computes its exact
bounded accepting-path count from a raw input. -/
theorem input_count_labeled (inputPort : K) (code : StackCode K Q) (start : Q) (raw : Word)
    (T ticks : ℕ) (stops : StopsWithin code T start (labeledInput inputPort raw))
    (clock : T * (6 * (raw.length + (Fintype.card K + 1) + T) + 4) ≤ ticks) :
    paths (labeledProgram inputPort code start) ticks (initial (labeledProgram inputPort code start) raw) =
      stackPaths code T start (labeledInput inputPort raw) := by
  have halt := (stopsWithin_lift (target := labeledCode inputPort code) (labeledPort inputPort)
    (labeledPort_injective inputPort) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have count := stackPaths_lift (src := code) (target := labeledCode inputPort code) (labeledPort inputPort)
    (labeledPort_injective inputPort) id (inputStacks raw) (fun _ => rfl) T start (labeledInput inputPort raw)
  rw [installedInput] at halt count
  exact (input_count _ _ _ _ _ halt clock).trans count

/-- At a site, the input on the designated named port contains the fixed
program's own prefix, header, incidence messages, and padding to length n. -/
theorem site_count_labeled (inputPort : K) (code : StackCode K Q) (start : Q) (n T : ℕ) {d H w : ℕ}
    (v : Fin (2^d)) (hdr : ProcessorInput.Header) (inc : Fin (RAMLayout.width d H w) → Bool)
    (fits : ProcessorInput.Fits (labeledProgram inputPort code start) n d H w)
    (stops : StopsWithin code T start (labeledInput inputPort
      (ProcessorInput.tape (labeledProgram inputPort code start) n v hdr inc)))
    (clock : T * (6 * (n + (Fintype.card K + 1) + T) + 4) ≤ n^clockExponent) :
    acceptingCount (ProcessorInput.encode (labeledProgram inputPort code start) n v hdr inc fits) =
      stackPaths code T start (labeledInput inputPort
        (ProcessorInput.tape (labeledProgram inputPort code start) n v hdr inc)) := by
  rw [ProcessorInput.coefficient]
  apply input_count_labeled _ _ _ _ _ _ stops
  simpa only [ProcessorInput.length_tape _ _ _ _ fits] using clock

end StackCompiler
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortSchedule.lean
section

/-!
# Finite control for the bitonic phase and stride loops

Start with one unary mark for each bit of the global wire address. Each
outer pop advances the phase. A preserved copy of the new phase drives
the inner loop, which presents the exponents in descending order. The
layer routine sees the actual unary phase and stride while it works on
the site's bit stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort Routine

/-- Unary loop counters and scratch stack for the phase and descending-stride loops of bitonic
sorting. -/
inductive Control | remaining | phase | stride | tmp
  deriving DecidableEq

instance : Fintype Control := derive_fintype% _

/-- Sorting schedule registers formed from the loop-control stacks and the caller's layer
registers. -/
abbrev Port (K : Type) := Control ⊕ K

/-- Initialize the remaining, phase, and stride stacks with unary marks, clear the temporary
stack, and retain the caller's data. -/
def bank {K : Type} (s : Stacks K) (left a j : ℕ) : Stacks (Port K)
  | .inl .remaining => List.replicate left true
  | .inl .phase => List.replicate a true
  | .inl .stride => List.replicate j true
  | .inl .tmp => []
  | .inr k => s k

variable {K : Type} [DecidableEq K]

private def copyPhase : FiniteRoutine (Port K) :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd Control.phase .stride .tmp)).onPorts Sum.inl

private theorem copyPhase_run (s : Stacks K) (left a : ℕ) :
    copyPhase.Runs (5*a+2) (bank s left a 0) (bank s left a a) := by
  let registers : Tally.State Control
    | .remaining => left
    | .phase => a
    | _ => 0
  have h := Tally.copyAdd_runs Control.phase .stride .tmp (by decide) (by decide) (by decide) registers rfl
  apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [bank, Tally.encode, registers, Function.update]
  · rintro (i|k) h
    · exact (h i rfl).elim
    · rfl

private theorem change_left (s : Stacks K) (left next a j : ℕ) :
    Function.update (bank s left a j) (.inl .remaining) (List.replicate next true) = bank s next a j := by
  funext k; rcases k with c | k; cases c <;> simp [bank]; simp [bank]

private theorem change_stride (s : Stacks K) (left a j next : ℕ) :
    Function.update (bank s left a j) (.inl .stride) (List.replicate next true) = bank s left a next := by
  funext k; rcases k with c | k; cases c <;> simp [bank]; simp [bank]

private theorem incPhase_run (s : Stacks K) (left a : ℕ) :
    (push (Sum.inl Control.phase) true).Runs 1 (bank s left a 0) (bank s left (a+1) 0) := by
  convert runs_push (Sum.inl Control.phase) true (bank s left a 0) using 1
  funext i; rcases i with c | k; cases c <;> simp [bank, List.replicate_succ]; simp [bank]

variable (layer : FiniteRoutine (Port K))

private def eachStride : FiniteRoutine (Port K) :=
  .ofRoutine (popLoop (.inl .stride) (fun _ => true) (halt false) layer.body)

private def phaseBody : FiniteRoutine (Port K) :=
  ((FiniteRoutine.ofRoutine (push (Sum.inl Control.phase) true)).followedBy copyPhase).followedBy (eachStride layer)

/-- The stage counter lives on four bit stacks. Only the finite layer
control is incorporated into the surrounding transition table. -/
def program : FiniteRoutine (Port K) :=
  .ofRoutine (popLoop (.inl .remaining) (fun _ => true) (halt false) (phaseBody layer).body)

variable {X : Type*} {b : ℕ} (view : X → Stacks K) (next : X → Stage b → X) (limit : ℕ)

/-- The callback updates its data and preserves the phase and stride ports. -/
def LayerRuns : Prop :=
  ∀ (s : Stage b) (left : ℕ) (x : X), ∃ t ≤ limit,
    layer.Runs t (bank (view x) left s.phase s.stride) (bank (view (next x s)) left s.phase s.stride)

private theorem strides_run (h : LayerRuns layer view next limit) (a left : ℕ) (ha : a ≤ b)
    (k : ℕ) (hk : k ≤ a) (x : X) :
    ∃ t ≤ k*(limit+1)+1, (eachStride layer).Runs t (bank (view x) left a k)
      (bank (view ((strides b a ha k hk).foldl next x)) left a 0) := by
  induction k generalizing x with
  | zero =>
    simp only [strides, List.foldl_nil, eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine]
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body
      (s := bank (view x) left a 0) rfl⟩
  | succ k ih =>
    let s : Stage b := ⟨a, k, hk, ha⟩
    obtain ⟨u, hu, hc⟩ := h s left x
    obtain ⟨t, ht, htail⟩ := ih (by omega) (next x s)
    simp only [eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at htail
    have hh : (bank (view x) left a (k+1)) (.inl .stride) = true :: List.replicate k true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body hh rfl
      (by rw [change_stride]; exact hc) htail
    refine ⟨_, ?_, run⟩
    rw [Nat.succ_mul]
    omega

private theorem phase_run (h : LayerRuns layer view next limit) (a left : ℕ) (ha : a+1 ≤ b) (x : X) :
    ∃ t ≤ 1 + (5*(a+1)+2) + ((a+1)*(limit+1)+1),
      (phaseBody layer).Runs t (bank (view x) left a 0)
        (bank (view ((strides b (a+1) ha (a+1) le_rfl).foldl next x)) left (a+1) 0) := by
  obtain ⟨t, ht, hh⟩ := strides_run layer view next limit h (a+1) left ha (a+1) le_rfl x
  have inc : (FiniteRoutine.ofRoutine (push (.inl Control.phase) true)).Runs 1
      (bank (view x) left a 0) (bank (view x) left (a+1) 0) := incPhase_run ..
  exact ⟨_, by omega, (inc.followedBy (copyPhase_run (view x) left (a+1))).followedBy hh⟩

private theorem remaining_run (h : LayerRuns layer view next limit) (x : X) (left a : ℕ) (htotal : a+left=b) :
    ∃ t ≤ left*((limit+6)*b+5)+1,
      (program layer).Runs t (bank (view ((phases b a (by omega)).foldl next x)) left a 0)
        (bank (view ((phases b b le_rfl).foldl next x)) 0 b 0) := by
  induction left generalizing a with
  | zero =>
    simp only [Nat.add_zero] at htotal
    subst b
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body (s := bank (view ((phases a a le_rfl).foldl next x)) 0 a 0) rfl⟩
  | succ left ih =>
    let y := (phases b a (by omega)).foldl next x
    obtain ⟨u, hu, hc⟩ := phase_run layer view next limit h a left (by omega) y
    obtain ⟨t, ht, tail⟩ := ih (a+1) (by omega)
    simp only [program, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
    have hs : (phases b (a+1) (by omega)).foldl next x = (strides b (a+1) (by omega) (a+1) le_rfl).foldl next y := by rw [phases, List.foldl_append]
    rw [hs] at tail
    have hh : bank (view y) (left+1) a 0 (.inl .remaining) = true :: List.replicate left true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body hh rfl (by rw [change_left]; exact hc) tail
    refine ⟨_, ?_, run⟩
    have hbound : 1+(1+(5*(a+1)+2)+((a+1)*(limit+1)+1)) ≤ (limit+6)*b+5 := calc
      _ = (limit+6)*(a+1)+5 := by ring
      _ ≤ _ := by gcongr; omega
    rw [Nat.succ_mul]
    omega

/-- From the initial unary global width, run every prescribed layer once
in chronological order. No address-width-dependent transition table is used. -/
theorem runs (h : LayerRuns layer view next limit) (x : X) :
    ∃ t ≤ b*((limit+6)*b+5)+1,
      (program layer).Runs t (bank (view x) b 0 0)
        (bank (view ((phases b b le_rfl).foldl next x)) 0 b 0) :=
  remaining_run layer view next limit h x b 0 (by omega)


/-- A bounded execution of each callback on the successive actual buffers.
This version permits callbacks whose run depends on having the appropriate
send and receive blocks at the front of the stream. -/
inductive Visits {b : ℕ} (layer : FiniteRoutine (Port K)) (limit : ℕ) :
    List (Stage b) → Stacks K → Stacks K → Prop
  | nil (x) : Visits layer limit [] x x
  | cons {s ss x y z t} (ht : t ≤ limit)
      (run : layer.Runs t (bank x (b-s.phase) s.phase s.stride) (bank y (b-s.phase) s.phase s.stride))
      (rest : Visits layer limit ss y z) : Visits layer limit (s::ss) x z

private theorem Visits.split {b : ℕ} {layer : FiniteRoutine (Port K)} {limit : ℕ}
    (ls rs : List (Stage b)) {x z : Stacks K} (h : Visits layer limit (ls++rs) x z) :
    ∃ y, Visits layer limit ls x y ∧ Visits layer limit rs y z := by
  induction ls generalizing x with
  | nil => exact ⟨x, .nil _, h⟩
  | cons s ss ih =>
    cases h with
    | cons ht run rest =>
      obtain ⟨y, first, tail⟩ := ih rest
      exact ⟨y, .cons ht run first, tail⟩

private theorem traceStrides {b limit : ℕ} (a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    {x z : Stacks K} (h : Visits layer limit (strides b a ha k hk) x z) :
    ∃ t ≤ k*(limit+1)+1, (eachStride layer).Runs t (bank x (b-a) a k) (bank z (b-a) a 0) := by
  induction k generalizing x with
  | zero =>
    cases h
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body
      (s := bank z (b-a) a 0) rfl⟩
  | succ k ih =>
    cases h with
    | @cons _ _ _ y _ u hu hc rest =>
      obtain ⟨t, ht, tail⟩ := ih (by omega) rest
      simp only [eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
      have hh : bank x (b-a) a (k+1) (.inl .stride) = true :: List.replicate k true := List.replicate_succ
      have run := Runs.popLoop_true_continue (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body hh rfl
        (by rw [change_stride]; exact hc) tail
      refine ⟨_, ?_, run⟩
      rw [Nat.succ_mul]
      omega

/-- The unvisited phase suffix after finishing phase `a`. -/
private def future (b a : ℕ) : (k : ℕ) → a+k ≤ b → List (Stage b)
  | 0, _ => []
  | k+1, h =>
    strides b (a+1) (by omega) (a+1) le_rfl ++ future b (a+1) k (by omega)

private theorem phases_future (b a k : ℕ) (h : a+k ≤ b) :
    phases b a (by omega) ++ future b a k h = phases b (a+k) h := by
  induction k generalizing a with
  | zero => simp [future]
  | succ k ih =>
    rw [future, ← List.append_assoc, ← phases]
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (a+1) (by omega)

private theorem traceFuture {b limit : ℕ} (a k : ℕ) (hk : a+k=b) {x z : Stacks K}
    (h : Visits layer limit (future b a k hk.le) x z) :
    ∃ t ≤ k*((limit+6)*b+5)+1, (program layer).Runs t (bank x k a 0) (bank z 0 b 0) := by
  induction k generalizing a x with
  | zero =>
    cases h
    simp only [Nat.add_zero] at hk
    subst b
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body (s := bank z 0 a 0) rfl⟩
  | succ k ih =>
    rw [future] at h
    obtain ⟨y, first, rest⟩ := h.split _ _
    obtain ⟨t, ht, hstr⟩ := traceStrides layer (a+1) (by omega) (a+1) le_rfl first
    rw [show b-(a+1)=k by omega] at hstr
    have inc : (FiniteRoutine.ofRoutine (push (.inl Control.phase) true)).Runs 1
        (bank x k a 0) (bank x k (a+1) 0) := incPhase_run ..
    have body := (inc.followedBy (copyPhase_run x k (a+1))).followedBy hstr
    obtain ⟨v, hv, tail⟩ := ih (a+1) (by omega) rest
    simp only [program, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
    have hh : bank x (k+1) a 0 (.inl .remaining) = true :: List.replicate k true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body hh rfl (by rw [change_left]; exact body) tail
    refine ⟨_, ?_, run⟩
    have hbound : 1+(1+(5*(a+1)+2)+((a+1)*(limit+1)+1)) ≤ (limit+6)*b+5 := calc
      _ = (limit+6)*(a+1)+5 := by ring
      _ ≤ _ := by gcongr; omega
    rw [Nat.succ_mul k]
    omega

/-- Each callback need only run on the state it actually receives. -/
theorem runs_of_visits {b limit : ℕ} {x z : Stacks K} (h : Visits layer limit (phases b b le_rfl) x z) :
    ∃ t ≤ b*((limit+6)*b+5)+1, (program layer).Runs t (bank x b 0 0) (bank z 0 b 0) := by
  have eq : future b 0 b (by omega) = phases b b le_rfl := by
    simpa only [phases, List.nil_append, Nat.zero_add] using phases_future b 0 b (by omega)
  apply traceFuture layer 0 b (by omega)
  rwa [eq]


/-- Compose stage computations that consume a chronological suffix of the
incident stream. Local stages take an empty prefix. The final stage returns
whatever tail the caller placed after the sorting fields. -/
theorem Visits.of_stream {b limit : ℕ} (layer : FiniteRoutine (Port K)) {A : Type*}
    (data : A → List Bool → Stacks K) (update : A → Stage b → A) (field : Stage b → List Bool)
    (one : ∀ (x : A) (s : Stage b) (tail : List Bool), ∃ t ≤ limit,
      layer.Runs t (bank (data x (field s ++ tail)) (b-s.phase) s.phase s.stride)
        (bank (data (update x s) tail) (b-s.phase) s.phase s.stride))
    (ss : List (Stage b)) (x : A) (tail : List Bool) :
    Visits layer limit ss (data x (ss.flatMap field ++ tail)) (data (ss.foldl update x) tail) := by
  induction ss generalizing x with
  | nil => exact .nil _
  | cons s ss ih =>
    obtain ⟨t, ht, h⟩ := one x s (ss.flatMap field ++ tail)
    rw [List.flatMap_cons, List.append_assoc]
    exact .cons ht h (ih (update x s))

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeInputFields.lean
section

/-!
# Reading fixed-width fields with a finite stack control

The reader consumes one unary count mark and one input bit at a time. It
collects the bits in reverse order and restores them to their destination in
a second pass. Both passes use the same finite control at every input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open Routine

/-- Fixed-width fields following the prefix on a site tape, namely the address, four-bit
header, and incident vector. -/
inductive Field where
  | address | header | incident
  deriving DecidableEq

/-- Select the unary width counter for the address, header, or incident vector. -/
def Field.counter : Field → InputPort
  | .address => .addressCount
  | .header => .count
  | .incident => .incidentCount

/-- Select the stack on which the reader deposits the requested field. -/
def Field.output : Field → InputPort
  | .address => .address
  | .header => .header
  | .incident => .incident

private def copyBit :=
  popCase InputPort.input (Routine.halt false) (Routine.push .tmp false) (Routine.push .tmp true)

/-- Consume one input bit per true width mark, pushing the bits onto a temporary stack in
reverse order. -/
def collect (f : Field) :=
  popLoop f.counter (fun _ => true) (Routine.halt false) copyBit

/-- Move the collected field bits from the temporary stack to their output stack in original
order. -/
def restore (f : Field) :=
  popLoop .tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true)

/-- Read one fixed-width field by collecting its bits and then restoring their order. -/
def readField (f : Field) := (collect f).followedBy (restore f)

/-- The unrelated registers are carried through all field instructions. -/
private def frame (s : Stacks InputPort) (f : Field) (input count tmp output : List Bool) :
    Stacks InputPort := fun j =>
  if j = .input then input else if j = f.counter then count else
    if j = .tmp then tmp else if j = f.output then output else s j

private theorem frame_eq (s : Stacks InputPort) (f : Field) :
    frame s f (s .input) (s f.counter) (s .tmp) (s f.output) = s := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_in (s : Stacks InputPort) (f : Field) (x c t o x' : List Bool) :
    Function.update (frame s f x c t o) .input x' = frame s f x' c t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_count (s : Stacks InputPort) (f : Field) (x c t o c' : List Bool) :
    Function.update (frame s f x c t o) f.counter c' = frame s f x c' t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_tmp (s : Stacks InputPort) (f : Field) (x c t o t' : List Bool) :
    Function.update (frame s f x c t o) .tmp t' = frame s f x c t' o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_out (s : Stacks InputPort) (f : Field) (x c t o o' : List Bool) :
    Function.update (frame s f x c t o) f.output o' = frame s f x c t o' := by
  funext j
  cases j <;> cases f <;> rfl

private theorem at_count (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.counter = c := by cases f <;> rfl

private theorem at_tmp (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o .tmp = t := by cases f <;> rfl

private theorem at_out (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.output = o := by cases f <;> rfl

private theorem copyBit_runs (s : Stacks InputPort) (f : Field) (b : Bool) (x c t o : List Bool) :
    copyBit.Runs 2 (frame s f (b::x) c t o) (frame s f x c (b::t) o) := by
  have put := runs_push InputPort.tmp b (frame s f x c t o)
  rw [at_tmp, write_tmp] at put
  have hi : frame s f (b::x) c t o .input = b :: x := rfl
  cases b with
  | false => exact runs_popCase_false InputPort.input _ _ _ hi (by rw [write_in]; exact put)
  | true => exact runs_popCase_true InputPort.input _ _ _ hi (by rw [write_in]; exact put)

private theorem collect_runs (s : Stacks InputPort) (f : Field) (xs suffix t o : List Bool) :
    (collect f).Runs (3*xs.length+1) (frame s f (xs++suffix) (List.replicate xs.length true) t o)
      (frame s f suffix [] (xs.reverse ++ t) o) := by
  induction xs generalizing t with
  | nil =>
    exact Runs.popLoop_empty f.counter (fun _ => true) (Routine.halt false) copyBit (at_count s f suffix [] t o)
  | cons b bs ih =>
    let c := List.replicate bs.length true
    let x := bs ++ suffix
    have h := Runs.popLoop_true_continue (mid := frame s f x c (b::t) o) (n := 2) f.counter (fun _ => true) (Routine.halt false) copyBit
      (at_count s f (b::x) (true::c) t o) rfl
      (by rw [write_count]; exact copyBit_runs s f b x c t o) (ih (b::t))
    simpa [collect, c, x, List.replicate_succ, List.reverse_cons, List.append_assoc,
      Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem restore_runs (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    (restore f).Runs (2*t.length+1) (frame s f x c t o) (frame s f x c [] (t.reverse++o)) := by
  induction t generalizing o with
  | nil => exact Runs.popLoop_empty .tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true) (at_tmp s f x c [] o)
  | cons b bs ih =>
    have put : (Routine.push f.output b).Runs 1 (frame s f x c bs o) (frame s f x c bs (b::o)) := by
      rw [← write_out s f x c bs o (b::o)]
      have hs : StackStep (Routine.push f.output b).standalone (some ()) (frame s f x c bs o)
          none (Function.update (frame s f x c bs o) f.output (b :: frame s f x c bs o f.output)) :=
        .push rfl
      rw [at_out] at hs
      exact .cons hs (.nil ..)
    have h := Runs.popLoop_continue (mid := frame s f x c bs (b::o)) (n := 1) InputPort.tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true)
      (at_tmp s f x c (b::bs) o) rfl (by rw [write_tmp]; cases b <;> exact put) (ih (b::o))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

/-- Deterministic stack update after a field has been read. -/
def fieldResult (s : Stacks InputPort) (f : Field) (data suffix : List Bool) : Stacks InputPort :=
  Function.update (Function.update (Function.update s .input suffix) f.counter []) f.output (data ++ s f.output)

/-- One counter mark and one input bit are consumed in three stack steps,
then two steps restore each bit to its original order. -/
theorem readField_runs (s : Stacks InputPort) (f : Field) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hc : s f.counter = List.replicate data.length true)
    (ht : s .tmp = []) :
    (readField f).Runs (5*data.length+2) s (fieldResult s f data suffix) := by
  have h₁ := collect_runs s f data suffix [] (s f.output)
  simp only [List.append_nil] at h₁
  have h₂ := restore_runs s f suffix [] data.reverse (s f.output)
  simp only [List.length_reverse, List.reverse_reverse] at h₂
  have hs := frame_eq s f
  rw [hin, hc, ht] at hs
  have he : frame s f suffix [] [] (data ++ s f.output) = fieldResult s f data suffix := by
    funext i
    cases f <;> cases i <;> first | rfl | exact ht.symm
  rw [hs] at h₁
  rw [he] at h₂
  exact (show 3*data.length+1+(2*data.length+1) = 5*data.length+2 by omega) ▸ h₁.followedBy h₂

/-- A zero padding bit consumes a pop and a return. A one in this region
executes a rejecting halt. -/
def padding := popLoop InputPort.input (fun _ => true) Routine.ret (Routine.halt false)

theorem padding_runs (s : Stacks InputPort) (n : ℕ) (hi : s .input = List.replicate n false) :
    padding.Runs (2*n+1) s (Function.update s .input []) := by
  induction n generalizing s with
  | zero =>
    change s .input = [] at hi
    have he : Function.update s .input [] = s := by rw [← hi]; exact Function.update_eq_self _ _
    rw [he]
    exact Runs.popLoop_empty InputPort.input _ _ _ hi
  | succ n ih =>
    rw [List.replicate_succ] at hi
    let t := Function.update s InputPort.input (List.replicate n false)
    have hh := Runs.popLoop_false_continue InputPort.input (fun _ => true) Routine.ret (Routine.halt false)
      hi rfl (runs_ret t) (ih t (Function.update_self ..))
    have he : Function.update t .input [] = Function.update s .input [] := by
      simp [t, Function.update_idem]
    rw [he] at hh
    exact (show 1+1+(2*n+1) = 2*(n+1)+1 by omega) ▸ hh

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortScheduleFields.lean
section

/-!
# Streaming the physical exchange blocks in stage order

Local strides leave the incident stream untouched. At every cross-site
stride its next two whole blocks are the outgoing and incoming fields for
that layer. Thus one forward pass over the stream implements the address
formula of Lemma 10.1 without storing a numerical global wire address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort RAMLayout

/-- Physical layer number, present only for cross-site comparisons. -/
def exchangeNumber {b : ℕ} (h : ℕ) (s : Stage b) : Option ℕ :=
  if h ≤ s.stride then some (layerCount (s.phase-h-1) + (s.phase-s.stride-1)) else none

theorem exchangeNumber_eq {h d : ℕ} (s : Stage (h+d)) (hc : h ≤ s.stride) :
    exchangeNumber h s = some (((crossStageEquiv h d).symm ⟨s,hc⟩).ordinal.val) := by
  simp [exchangeNumber, hc, crossStageEquiv, Layer.ordinal]

private theorem strides_numbers {b : ℕ} (h a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a) :
    (strides b a ha k hk).filterMap (exchangeNumber h) =
      List.range' (layerCount (a-h-1)+(a-k)) (k-h) := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.filterMap_cons]
    by_cases hc : h ≤ k
    · have hcount : k+1-h = (k-h)+1 := by omega
      have hpos : layerCount (a-h-1)+(a-(k+1))+1 = layerCount (a-h-1)+(a-k) := by omega
      simp only [exchangeNumber, hc, ite_true, ih (by omega), hcount, List.range', hpos]
      congr 2
    · simp only [exchangeNumber, hc, ite_false, ih (by omega)]
      rw [show k-h=0 by omega, show k+1-h=0 by omega]
      rfl

private theorem phases_numbers {b : ℕ} (h a : ℕ) (ha : a ≤ b) :
    (phases b a ha).filterMap (exchangeNumber h) = List.range' 0 (layerCount (a-h)) := by
  induction a with
  | zero => simp [phases, layerCount]
  | succ a ih =>
    rw [phases, List.filterMap_append, ih, strides_numbers]
    simp only [Nat.sub_self, Nat.add_zero]
    by_cases hle : h ≤ a
    · have he : a+1-h=(a-h)+1 := by omega
      rw [he, Nat.add_sub_cancel]
      have ht (v : ℕ) : layerCount (v+1) = layerCount v + (v+1) := by
        rw [layerCount, layerCount, Nat.choose_succ_succ (v+1) 1, Nat.choose_one_right, Nat.add_comm]
      rw [ht]
      simpa only [Nat.zero_add] using
        (List.range'_append_1 (s := 0) (m := layerCount (a-h)) (n := a-h+1))
    · rw [show a+1-h=0 by omega, show a-h=0 by omega]
      rfl

/-- Reading two consecutive blocks per cross stride visits physical layer
ordinals from zero up to the full incident width, in exactly that order. -/
theorem exchangeNumbers (h d : ℕ) :
    (phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h) = List.range (layerCount d) := by
  simpa only [Nat.add_sub_cancel_left, List.range_eq_range'] using phases_numbers h (h+d) le_rfl

/-- Concatenating the blocks in execution order gives the same input stream
as iterating over their physical field indices. -/
theorem exchangeStream (h d : ℕ) (field : ℕ → List Bool) :
    ((phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h)).flatMap field =
      (List.range (layerCount d)).flatMap field := by rw [exchangeNumbers]


variable {d H w : ℕ}

/-- The two contiguous directions reserved for a physical layer ordinal. -/
def fieldPair (incident : Fin (width d H w) → Bool) (i : ℕ) : List Bool :=
  if hi : i < layerCount d then
    let layer := (layerEquiv d).symm ⟨i, hi⟩
    (List.ofFn fun j : Fin (blockBits H w) => incident (offset d H w (.inr (layer, 0, j)))) ++
      (List.ofFn fun j : Fin (blockBits H w) => incident (offset d H w (.inr (layer, 1, j))))
  else []

private theorem two_fields {n : ℕ} (f : Fin (2*n) → Bool) :
    List.ofFn f = (List.ofFn fun j : Fin n => f (finProdFinEquiv (0, j))) ++
      (List.ofFn fun j : Fin n => f (finProdFinEquiv (1, j))) := by
  rw [SuccessorFields.raw_eq_flatten]
  simp [List.ofFn_succ]

private theorem ordinal_map {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intros
  simp

/-- The tape bytes consumed by the successor pass and by the chronological
stage loop are exactly the supplied incident bit vector, including for
arbitrary malformed record encodings. -/
theorem incident_stream (h : ℕ) (incident : Fin (width d H w) → Bool) :
    List.ofFn incident =
      (List.ofFn fun j : Fin (8*w) => incident (offset d H w (.inl (0,j)))) ++
      (List.ofFn fun j : Fin (8*w) => incident (offset d H w (.inl (1,j)))) ++
      ((phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h)).flatMap (fieldPair incident) := by
  rw [exchangeNumbers, List.flatMap_def, ← ordinal_map]
  apply (List.ofFn_add (n := 2*(8*w)) (m := layerCount d * (2*blockBits H w)) (f := incident)).trans
  congr 1
  · exact two_fields _
  · rw [SuccessorFields.raw_eq_flatten]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    rw [fieldPair, dite_eq_left i.isLt]
    have he : layerEquiv d ((layerEquiv d).symm i) = i := Equiv.apply_symm_apply _ _
    have pair (dir : Fin 2) (j : Fin (blockBits H w)) :
        offset d H w (.inr ((layerEquiv d).symm i, dir, j)) =
          Fin.natAdd (2*(8*w)) (finProdFinEquiv (i,finProdFinEquiv (dir,j))) := by
      change Fin.natAdd _ (finProdFinEquiv (layerEquiv d ((layerEquiv d).symm i), _)) = _
      rw [he]
    simpa only [pair] using
      (two_fields (fun j : Fin (2*blockBits H w) =>
        incident (Fin.natAdd (2*(8*w)) (finProdFinEquiv (i,j)))))

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/FlatteningKronecker.lean
section

/-!
# Rank of a product flattening

The Kronecker product acts as the tensor product of the associated linear maps.
Its range identifies with the tensor product of the two ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- Ranks multiply under Kronecker products of rectangular matrices over any field. -/
theorem rank_kronecker {k m n i j : Type*} [Field k]
    [Fintype m] [Fintype n] [Fintype i] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.kronecker A B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun k m
  let bn := Pi.basisFun k n
  let bi := Pi.basisFun k i
  let bj := Pi.basisFun k j
  rw [Matrix.rank_eq_finrank_range_toLin _ (bm.tensorProduct bi) (bn.tensorProduct bj),
    Matrix.kronecker, Matrix.toLin_kronecker, Matrix.rank_eq_finrank_range_toLin A bm bn,
    Matrix.rank_eq_finrank_range_toLin B bi bj, TensorProduct.range_map,
    ← TensorProduct.range_mapIncl, LinearMap.finrank_range_of_inj, Module.finrank_tensorProduct]
  exact Module.Flat.tensorProduct_mapIncl_injective_of_right _ _

end WireTensor

end VPVNP
end Computability
end OAI

end

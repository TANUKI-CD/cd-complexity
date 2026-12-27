-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CellBytecode
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.BorderVNP.ParseBooleanPhysical
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Fin
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros

-- OAI/Computability/BorderVNP/CellStackTape.lean
section

/-! # Calling a named-stack cell validator as a private multitape routine

The head of each tape scans the top of one named stack. A blank terminates that stack.
Push moves to the left, then writes. Pop erases the scanned digit and moves right.
Each instruction takes two native steps, with just one binary choice for a guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.StackTape

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue

variable {K Q : Type} {m : ℕ} [DecidableEq K]

/-- Read the occupied portion of a stack tape, stopping at its first blank. -/
def digits : List (Option Bool) → List Bool
  | [] | none :: _ => []
  | some b :: xs => b :: digits xs

/-- Abstract stack bank seen at an instruction boundary. -/
def values (e : K ≃ Fin m) (t : Fin m → SymbolTape (Option Bool)) : Stacks K :=
  fun k => digits ((t (e k)).head :: (t (e k)).right)

/-- Two native transitions per continuing stack instruction. -/
inductive Control (Q : Type) (m : ℕ) where
  | ready (q : Q)
  | idle (q : Q)
  | write (i : Fin m) (bit : Bool) (q : Q)
  deriving Fintype

private abbrev Head (m : ℕ) := Fin m → Option Bool
private abbrev Tapes (m : ℕ) := Fin m → SymbolTape (Option Bool)

private def stay (q : Control Q m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨q, h, fun _ => none⟩

private def seek (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.write i b q, h, Function.update (fun _ => none) i (some false)⟩

private def write (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.ready q, Function.update h i (some b), fun _ => none⟩

private def pop (f : Option Bool → Q) (i : Fin m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.idle (f (h i)), Function.update h i none, Function.update (fun _ => none) i ((h i).map fun _ => true)⟩

/-- A fixed native private tape table for any signed validator on finitely many named stacks. -/
def table (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool) :
    TapeTable (Control Q m) (Option Bool) m
  | .idle q, h => .one (stay (.ready q) h)
  | .write i b q, h => .one (write q i b h)
  | .ready q, h => match program q with
    | .halt ok => .halt ok (neg q)
    | .goto q' => .one (stay (.idle q') h)
    | .choose l r => .two (stay (.idle l) h) (stay (.idle r) h)
    | .push k b q' => .one (seek q' (e k) b h)
    | .pop k f => .one (pop f (e k) h)

private def head (t : Tapes m) : Head m := fun i => (t i).head

private theorem stay_eq (t : Tapes m) (q : Control Q m) :
    (stay q (head t)).apply none t = t := by funext i; rfl

private theorem push_eq (e : K ≃ Fin m) (k : K) (b : Bool) (q : Q) (t : Tapes m) :
    let u := (seek q (e k) b (head t)).apply none t
    values e ((write q (e k) b (head u)).apply none u) =
      Function.update (values e t) k (b :: values e t k) := by
  dsimp only
  funext j
  by_cases hj : j = k
  · subst j
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, hj, hn]

private theorem tail_digits (xs : List (Option Bool)) :
    digits (xs.head?.getD none :: xs.tail) = digits xs := by
  cases xs <;> rfl

private theorem pop_eq (e : K ≃ Fin m) (k : K) (f : Option Bool → Q) (t : Tapes m) :
    values e ((pop f (e k) (head t)).apply none t) =
      Function.update (values e t) k (values e t k).tail := by
  funext j
  by_cases hj : j = k
  · subst j
    cases h : (t (e k)).head <;>
      simp [values, pop, TapeCommand.apply, head, SymbolTape.move, digits, h, tail_digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, pop, TapeCommand.apply, head, SymbolTape.move, hj, hn]

omit [DecidableEq K] in
private theorem head_eq (e : K ≃ Fin m) (k : K) (t : Tapes m) :
    (values e t k).head? = (t (e k)).head := by cases h : (t (e k)).head <;> simp [values, h, digits]

/-- At twice the stack clock the native machine has precisely the same signed count and
stops on every branch exactly when the stack machine does. -/
theorem simulation (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool)
    (fuel : ℕ) (q : Q) (t : Tapes m) :
    (TapeStops (table e program neg) none (2*fuel) (.ready q) t ↔
      StopsWithin program fuel q (values e t)) ∧
    tapePaths (table e program neg) none (2*fuel) (.ready q) t =
      TeamStack.paths program neg fuel q (values e t) := by
  induction fuel generalizing q t with
  | zero => exact ⟨Iff.rfl,rfl⟩
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : program q with
    | halt ok => simp [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h]
    | goto r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ih r t
    | choose l r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ⟨and_congr (ih l t).1 (ih r t).1, congrArg₂ (· + ·) (ih l t).2 (ih r t).2⟩
    | pop k f =>
      let u := (pop f (e k) (head t)).apply none t
      have hp := ih (f (head t (e k))) u
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, pop, stay]
      rw [← pop_eq e k f t, head_eq]
      exact hp
    | push k b r =>
      let u := (seek r (e k) b (head t)).apply none t
      have hp := ih r ((write r (e k) b (head u)).apply none u)
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, seek, write]
      rw [← push_eq e k b r t]
      exact hp

private theorem digits_map (xs : List Bool) : digits (xs.map some) = xs := by
  induction xs with | nil => rfl | cons b xs ih => simp [digits, ih]

/-- Loading the ordinary private input tape places exactly the incoming bit string on its
named port, with all the other stacks empty. -/
theorem values_input (e : K ≃ Fin m) (i : K) (xs : List Bool) :
    values e (input none some (e i) xs) = Function.update (fun _ => []) i xs := by
  funext k
  by_cases h : k = i
  · subst k
    cases xs with
    | nil => simp [values, input, digits]
    | cons b xs => simp [values, input, digits, digits_map]
  · have he : e k ≠ e i := fun eq => h (e.injective eq)
    simp [values, input, h, he, digits]

end CellMacro.StackTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTraceNative.lean
section

/-! # Individual field returns of the cell's private stack-to-tape compiler

Each continuing stack instruction takes two native steps. The middle step
never branches. Hence each particular consumed binary tape, including an empty
tape and a successful scalar zero, has exactly its original stack return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open VPVNP.RAMTape TeamPrivateTape CellMacro.StackTape
open OAI.Computability.BorderVNP.CellMacro.StackTape (stay seek write pop head stay_eq push_eq pop_eq head_eq)

variable {K Q : Type} {m : ℕ} [DecidableEq K] {F : Type*}

/-- Lift a stack terminal output to the native finite-state machine. Successful
terminal instructions occur only in a ready state. -/
def terminalOutput (weight : Q → F) : FieldSelect.Return (Control Q m) (Option Bool) F m
  | .ready q, _, _ => weight q
  | .idle q, _, _ | .write _ _ q, _, _ => weight q

/-- At twice the stack clock, each individual consumed choice tape gives exactly
the indicated field output in the installed multitape instruction table. -/
theorem nativeReturn_iff (e : K ≃ Fin m) (C : StackCode K Q) (neg : Q → Bool) (weight : Q → F)
    (fuel : ℕ) (q : Q) (t : Fin m → SymbolTape (Option Bool)) (bs : List Bool) (z : F) :
    FieldSelect.nativeReturn (table e C neg) none (terminalOutput weight) (2*fuel) (.ready q) t bs = some z ↔
      (bs,z) ∈ FieldReplay.leaves C weight fuel q (values e t) := by
  classical
  have idle (q : Control Q m) (t : Fin m → SymbolTape (Option Bool)) :
      (⟨q,fun i => (t i).head,fun _ => none⟩ : TapeCommand _ _ m).apply none t = t := stay_eq t q
  induction fuel generalizing q t bs with
  | zero => simp [FieldSelect.nativeReturn,FieldReplay.leaves]
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : C q with
    | halt ok =>
      cases ok <;> cases bs <;> simp [FieldSelect.nativeReturn,FieldReplay.leaves,table,h,terminalOutput,eq_comm]
    | goto r =>
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves,stay]
      exact ih r t bs
    | choose l r =>
      rw [FieldReplay.mem_choose_iff C weight fuel q _ l r h]
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,table,h]
      | cons b bs =>
        cases b
        · simpa [FieldSelect.nativeReturn,table,h,stay,idle] using ih l t bs
        · simpa [FieldSelect.nativeReturn,table,h,stay,idle] using ih r t bs
    | pop k f =>
      let u := (pop f (e k) (head t)).apply none t
      have hp := ih (f (head t (e k))) u bs
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves]
      rw [← pop_eq e k f t,head_eq]
      exact hp
    | push k b r =>
      let u := (seek r (e k) b (head t)).apply none t
      have hp := ih r ((write r (e k) b (head u)).apply none u) bs
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves]
      rw [← push_eq e k b r t]
      exact hp

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseGenerator.lean
section

/-! # Private bounded-loop generators for sparse cell records

Loop variables are lexical indices, with index zero for the innermost copy or lane.
The generator describes private instructions before their reads are expanded into unary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)

/-- An integer expression over constants and enclosing loop counters. -/
inductive NatExpr where
  | lit (n : ℕ)
  | index (depth : ℕ)
  | add (a b : NatExpr)
  | mul (a b : NatExpr)
  | sub (a b : NatExpr)
  deriving DecidableEq

/-- Evaluate a generator address without reading any nondeterministic wire bits. -/
def NatExpr.eval (env : List ℕ) : NatExpr → ℕ
  | .lit n => n
  | .index i => env.getD i 0
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .sub a b => a.eval env - b.eval env

/-- Instructions in the private generator, with lexical bounds and addresses.
`bit` extracts a bit of an index or a parameter at expansion time. `fixed` emits
one instruction without inspecting the value bank. -/
inductive Stmt where
  | nil
  | fixed (op : Op)
  | read (address : NatExpr)
  | bit (value index : NatExpr)
  | seq (left right : Stmt)
  | loop (bound : NatExpr) (body : Stmt)
  | ifEq (a b : NatExpr) (yes no : Stmt)
  deriving DecidableEq

/-- Privately unfold the loops, emitting the elementary stack instructions in order. -/
def Stmt.expand (s : Stmt) (env : List ℕ) : List Op :=
  match s with
  | .nil => []
  | .fixed op => [op]
  | .read a => [.read (a.eval env)]
  | .bit v i => [.literal ((v.eval env).testBit (i.eval env))]
  | .seq a b => a.expand env ++ b.expand env
  | .loop bound body => (List.range (bound.eval env)).flatMap fun i => body.expand (i :: env)
  | .ifEq a b yes no => if a.eval env = b.eval env then yes.expand env else no.expand env

/-- Concatenate generator fragments without duplicating either branch of an iteration. -/
def sequence (fs : List Stmt) : Stmt := fs.foldr Stmt.seq .nil

/-- Concatenation emits each component's working bytecode consecutively. -/
theorem expand_sequence (fs : List Stmt) (env : List ℕ) :
    (sequence fs).expand env = fs.flatMap (fun s => s.expand env) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [sequence, Stmt.expand] at ih ⊢; exact ih

/-- Prefix framing used for natural-number fields in private generator literals. -/
def encodeNat (n : ℕ) : List Bool := n.bits.flatMap (fun b => [true, b]) ++ [false]

/-- Binary-tagged prefix representation of an address expression. -/
def NatExpr.code : NatExpr → List Bool
  | .lit n => [false, false, false] ++ encodeNat n
  | .index d => [false, false, true] ++ encodeNat d
  | .add a b => [false, true, false] ++ a.code ++ b.code
  | .mul a b => [false, true, true] ++ a.code ++ b.code
  | .sub a b => [true, false, false] ++ a.code ++ b.code

/-- Compact command encoding. A loop stores its body only once and uses binary
integer fields in read offsets, including offsets of fixed read instructions. -/
def Stmt.code : Stmt → List Bool
  | .nil => [false, false, false]
  | .fixed (.read k) => [false, true, false] ++ (NatExpr.lit k).code
  | .fixed op => [false, false, true] ++ op.bits
  | .read a => [false, true, false] ++ a.code
  | .bit a b => [false, true, true] ++ a.code ++ b.code
  | .seq a b => [true, false, false] ++ a.code ++ b.code
  | .loop n body => [true, false, true] ++ n.code ++ body.code
  | .ifEq a b yes no => [true, true, false] ++ a.code ++ b.code ++ yes.code ++ no.code

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellBooleanBytecode.lean
section

/-! # Boolean constraints in the bounded-loop cell compiler

A formula leaves one result above the original bank. Every argument is evaluated once.
Negation duplicates the result by a read of stack offset zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Boolean expressions used in a sparse guard, with parameter-dependent static addresses. -/
inductive Term where
  | lit (b : Bool)
  | wire (a : NatExpr)
  | paramBit (a i : NatExpr)
  | not (a : Term)
  | and (a b : Term)
  | or (a b : Term)
  deriving DecidableEq

/-- Value of a guard at its lexical counters and immutable wire bank. -/
def Term.eval (env : List ℕ) (bank : ℕ → Bool) : Term → Bool
  | .lit b => b
  | .wire a => bank (a.eval env)
  | .paramBit a i => (a.eval env).testBit (i.eval env)
  | .not a => !(a.eval env bank)
  | .and a b => a.eval env bank && b.eval env bank
  | .or a b => a.eval env bank || b.eval env bank

/-- Value of the named wire, with the zero extension used by the private machine. -/
def lookup (v : List Bool) (i : ℕ) : Bool := (v.drop i).head?.getD false

/-- Negate the top of the value stack. -/
def flip : Stmt := .seq (.fixed (.read 0)) (.fixed .nand)

/-- Emit an arithmetic-indexed Boolean expression above `d` scratch values. -/
def Term.emit : Term → ℕ → Stmt
  | .lit b, _ => .fixed (.literal b)
  | .wire a, d => .read (.add (.lit d) a)
  | .paramBit a i, _ => .bit a i
  | .not a, d => .seq (a.emit d) flip
  | .and a b, d => sequence [a.emit d, b.emit (d + 1), .fixed .nand, flip]
  | .or a b, d => sequence [a.emit d, flip, b.emit (d + 1), flip, .fixed .nand]

private theorem value_flip (ops : List Op) (f : Flags) (b : Bool) (v : List Bool) :
    value (.read 0 :: .nand :: ops) f (b :: v) = value ops f ((!b) :: v) := by
  cases b <;> rfl

private theorem drop_prefix (tmp v : List Bool) (i : ℕ) :
    (tmp ++ v).drop (tmp.length + i) = v.drop i := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp

/-- The emitted instructions produce exactly one result and restore every earlier
stack bit. The continuation can be arbitrary, including further private choices. -/
theorem Term.value_emit (a : Term) (env : List ℕ) (ops : List Op)
    (f : Flags) (tmp bank : List Bool) :
    value (((a.emit tmp.length).expand env) ++ ops) f (tmp ++ bank) =
      value ops f (a.eval env (lookup bank) :: (tmp ++ bank)) := by
  induction a generalizing tmp ops with
  | lit b => rfl
  | paramBit a i => rfl
  | wire a =>
    change value ops f (((tmp ++ bank).drop (tmp.length + a.eval env)).head?.getD false :: _) = _
    rw [drop_prefix]
    rfl
  | not a ih =>
    simp only [emit, Stmt.expand, List.append_assoc, flip, List.singleton_append, eval]
    rw [ih]
    apply value_flip
  | and a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha]
    have h := hb (.nand :: .read 0 :: .nand :: ops) (a.eval env (lookup bank) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl
  | or a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha, value_flip]
    have h := hb (.read 0 :: .nand :: .nand :: ops) ((!(a.eval env (lookup bank))) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h, value_flip]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl

/-- Boolean equality, used for cable and transcript checks. -/
def Term.equal (a b : Term) : Term := .or (.and a b) (.and (.not a) (.not b))

/-- Boolean implication, used to guard a routing equality by a selector code. -/
def Term.implies (a b : Term) : Term := .or (.not a) b

/-- Conjunction of a list of local tests. -/
def Term.all (xs : List Term) : Term := xs.foldr Term.and (.lit true)

/-- Disjunction of a list of local tests. -/
def Term.any (xs : List Term) : Term := xs.foldr Term.or (.lit false)

@[simp] theorem Term.eval_equal (a b : Term) (env : List ℕ) (bank : ℕ → Bool) :
    (a.equal b).eval env bank = decide (a.eval env bank = b.eval env bank) := by
  simp only [equal, eval]
  cases a.eval env bank <;> cases b.eval env bank <;> rfl

@[simp] theorem Term.eval_all (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.all xs).eval env bank = xs.all (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.all, eval] at ih ⊢; rw [ih]

@[simp] theorem Term.eval_any (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.any xs).eval env bank = xs.any (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.any, eval] at ih ⊢; rw [ih]

/-- Compile a guard while preserving the immutable bank. -/
def Term.guard (a : Term) : Stmt := .seq (a.emit 0) (.fixed .guard)

/-- Multiply the private sign by minus one exactly when the expression holds. -/
def Term.sign (a : Term) : Stmt := .seq (a.emit 0) (.fixed .sign)

/-- Failed guards propagate to the signed halt, with all input bits restored. -/
theorem Term.value_guard (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.guard.expand env) ++ ops) f v =
      value ops ⟨f.ok && a.eval env (lookup v), f.minus⟩ v := by
  simpa [guard, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.guard :: ops) f [] v

/-- A sign instruction toggles parity without consuming a wire assignment. -/
theorem Term.value_sign (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.sign.expand env) ++ ops) f v =
      value ops ⟨f.ok, f.minus ^^ a.eval env (lookup v)⟩ v := by
  simpa [sign, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.sign :: ops) f [] v

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTermCost.lean
section

/-! # Costs of Boolean tests in a private cell program

The private interpreter pays for the unary representation of every read offset.
Temporary stack positions are included in the read bound. Boolean syntax is
compiled linearly without expanding an already-emitted subterm twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in a local Boolean expression. -/
def Term.nodes : Term → ℕ
  | .lit _ | .wire _ | .paramBit .. => 1
  | .not a => a.nodes+1
  | .and a b | .or a b => a.nodes+b.nodes+1

/-- Every named wire read by the expression lies at most at address `A`. -/
def Term.Bounded (e : List ℕ) (A : ℕ) : Term → Prop
  | .lit _ | .paramBit .. => True
  | .wire x => x.eval e ≤ A
  | .not a => a.Bounded e A
  | .and a b | .or a b => a.Bounded e A ∧ b.Bounded e A

/-- Length of the fully expanded private instruction stream in binary symbols. -/
def work (s : Stmt) (e : List ℕ) := (stream (s.expand e)).length

@[simp] theorem work_seq (a b : Stmt) (e : List ℕ) : work (.seq a b) e = work a e + work b e := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_fixed (o : Op) (e : List ℕ) : work (.fixed o) e = o.bits.length := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_flip (e : List ℕ) : work flip e = 8 := rfl

private theorem stream_flatMap {α : Type*} (l : List α) (f : α → List Op) :
    (stream (l.flatMap f)).length = (l.map fun i => (stream (f i)).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [stream] at ih ⊢; omega

/-- Public sequence concatenation adds the lengths of the emitted binary programs. -/
theorem work_sequence (l : List Stmt) (e : List ℕ) :
    work (sequence l) e = (l.map fun s => work s e).sum := by
  simp [work,expand_sequence,stream_flatMap]

/-- The cost of a private lexical loop is the sum over its concrete iterations. -/
theorem work_loop (bound : NatExpr) (s : Stmt) (e : List ℕ) :
    work (.loop bound s) e = ((List.range (bound.eval e)).map (fun i => work s (i::e))).sum := by
  simp [work,Stmt.expand,stream_flatMap]

/-- Uniform per-element cost implies a linear bound on the summed loop work. -/
theorem sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ i ∈ l, f i ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun a ha => h _ (.tail _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

/-- Bound a compiled loop by its number of iterations times a uniform body bound. -/
theorem work_loop_le (bound : NatExpr) (s : Stmt) (e : List ℕ) (B : ℕ)
    (h : ∀ i < bound.eval e, work s (i::e) ≤ B) : work (.loop bound s) e ≤ bound.eval e * B := by
  rw [work_loop]
  simpa using sum_map_le (List.range (bound.eval e)) _ B (fun i hi => h _ (List.mem_range.mp hi))

/-- Every emitted wire read is at the true offset including all pushed scratch
values. The private binary program has the following uniform length bound. -/
theorem Term.work_emit_le (t : Term) (e : List ℕ) (A d : ℕ) (h : t.Bounded e A) :
    work (t.emit d) e ≤ t.nodes * (A+d+t.nodes+20) := by
  induction t generalizing d with
  | lit b => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | paramBit a i => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | wire a =>
    change a.eval e ≤ A at h
    simp [emit,work,Stmt.expand,stream,Op.bits,NatExpr.eval,nodes]; omega
  | not a ih =>
    rw [emit,work_seq,work_flip]
    have ha := ih d h
    simp only [nodes]; nlinarith
  | and a b ha hb | or a b ha hb =>
    have h₁ := ha d h.1
    have h₂ := hb (d+1) h.2
    simp only [emit,work_sequence,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      work_fixed,work_flip,nodes]
    change _ ≤ (a.nodes+b.nodes+1)*(A+d+(a.nodes+b.nodes+1)+20)
    simp [Op.bits]
    nlinarith

/-- In a guard, all expression operands are private instructions; the final test adds
five binary symbols and does not move an external cable. -/
theorem Term.work_guard_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.guard e ≤ N*(A+N+20)+5 := by
  rw [guard,work_seq,work_fixed]
  have h := t.work_emit_le e A 0 hA
  have hh := Nat.mul_le_mul hN (show A+0+t.nodes+20 ≤ A+N+20 by omega)
  change _ + 5 ≤ _
  omega

/-- A conjunction or disjunction of independently bounded tests has the same
address bound as its constituent tests. -/
theorem Term.bounded_any (ts : List Term) (e : List ℕ) (A : ℕ)
    (h : ∀ t ∈ ts, t.Bounded e A) : (Term.any ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun j hj => h _ (.tail _ hj))⟩

/-- Node count for a disjunction with its terminal false leaf. -/
theorem Term.nodes_any (ts : List Term) : (Term.any ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.nodes] at ih ⊢; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellCompactSize.lean
section

/-! # Binary descriptor length for the private bounded-loop language

Each syntax node has a fixed tag and at most one binary numeric field. A loop
contributes one copy of its body, independent of the run-time iteration count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in an address expression, with binary fields counted as leaves. -/
def NatExpr.mass : NatExpr → ℕ
  | .lit _ | .index _ => 1
  | .add a b | .mul a b | .sub a b => 1+a.mass+b.mass

/-- Largest numeral or lexical depth in an address expression. -/
def NatExpr.field : NatExpr → ℕ
  | .lit n | .index n => n
  | .add a b | .mul a b | .sub a b => max a.field b.field

/-- Node count in the serialized command tree; address subtrees are included. -/
def Stmt.mass : Stmt → ℕ
  | .nil | .fixed _ => 1
  | .read a => 1+a.mass
  | .bit a i => 1+a.mass+i.mass
  | .seq a b => 1+a.mass+b.mass
  | .loop a s => 1+a.mass+s.mass
  | .ifEq a b s t => 1+a.mass+b.mass+s.mass+t.mass

/-- Largest binary literal in the finite descriptor. -/
def Stmt.field : Stmt → ℕ
  | .nil => 0
  | .fixed (.read j) => j
  | .fixed _ => 0
  | .read a => a.field
  | .bit a b => max a.field b.field
  | .seq a b => max a.field b.field
  | .loop a b => max a.field b.field
  | .ifEq a b s t => max (max a.field b.field) (max s.field t.field)

/-- The self-delimiting field uses two symbols per binary digit and an end marker. -/
theorem encodeNat_length (n : ℕ) : (encodeNat n).length = 2*n.size+1 := by
  have h (xs : List Bool) : (xs.flatMap (fun b => [true,b])).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [ih,Nat.mul_succ]
  simp [encodeNat,h,Nat.size_eq_bits_len]

private theorem nat_code_le (a : NatExpr) (M : ℕ) (h : a.field ≤ M) :
    a.code.length ≤ a.mass * (2*M.size+10) := by
  induction a with
  | lit n | index n =>
    change n ≤ M at h
    have hs := Nat.size_le_size h
    simp [NatExpr.code, NatExpr.mass, encodeNat_length]; omega
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have he := ha h₁
    have hf := hb h₂
    simp [NatExpr.code,NatExpr.mass,Nat.add_mul]; omega

private theorem stmt_code_le (s : Stmt) (M : ℕ) (h : s.field ≤ M) :
    s.code.length ≤ s.mass * (2*M.size+10) := by
  induction s with
  | nil => simp [Stmt.code,Stmt.mass]
  | fixed op =>
    cases op <;> simp [Stmt.code,Stmt.mass,Op.bits,NatExpr.code,encodeNat_length]
    case read k => exact (by have := Nat.size_le_size (show k ≤ M from h); omega)
  | read a =>
    have hh := nat_code_le a M h
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | bit a b =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := nat_code_le a M h₁
    have f := nat_code_le b M h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | seq a b ha hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := ha h₁
    have f := hb h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | loop a b hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := nat_code_le a M h₁
    have f := hb h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | ifEq a b s t hs ht =>
    obtain ⟨hab,hst⟩ := max_le_iff.mp h
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hab
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp hst
    have e := nat_code_le a M h₁
    have f := nat_code_le b M h₂
    have g := hs h₃
    have j := ht h₄
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega

/-- Binary public descriptor size is linear in static syntax times the binary
length of the largest numeric field. -/
theorem Stmt.code_length_le (s : Stmt) : s.code.length ≤ s.mass*(2*s.field.size+10) :=
  stmt_code_le s _ le_rfl

/-- Static size of a list of compiled fragments counts only their single copies. -/
theorem mass_sequence (xs : List Stmt) : (sequence xs).mass = xs.length + (xs.map Stmt.mass).sum + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sequence,Stmt.mass] at ih ⊢; omega

/-- Boolean syntax including all named arithmetic address expressions. -/
def Term.mass : Term → ℕ
  | .lit _ => 1
  | .wire a => 1+a.mass
  | .paramBit a b => 1+a.mass+b.mass
  | .not a => 1+a.mass
  | .and a b | .or a b => 1+a.mass+b.mass

/-- The compiled syntax contains only a constant number of nodes per source node,
even inside an expression with dynamic addresses. -/
theorem Term.emit_mass_le (t : Term) (d : ℕ) : (t.emit d).mass ≤ 14*t.mass := by
  induction t generalizing d with
  | lit b => simp [emit,Stmt.mass,Term.mass]
  | wire a => simp [emit,Stmt.mass,Term.mass,NatExpr.mass]; omega
  | paramBit a b => simp [emit,Stmt.mass,Term.mass]
  | not a ha =>
    have h := ha d
    simp [emit,Term.mass,Stmt.mass,flip]; omega
  | and a b ha hb | or a b ha hb =>
    have he := ha d
    have hf := hb (d+1)
    simp [emit,Term.mass,Stmt.mass,mass_sequence,flip]; omega

/-- Compiling a guard adds its test and sequence nodes to the local expression. -/
theorem Term.guard_mass_le (t : Term) : t.guard.mass ≤ 14*t.mass+2 := by
  have h := t.emit_mass_le 0
  simp [guard,Stmt.mass]; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellGuessBlock.lean
section

/-! # Guessing and discharging finite private flag blocks

Guesses push bits in temporal order. Enumerating the resulting stacks instead
of the temporal words is a bijection. After checking a block the deterministic
discard code removes its slots without changing the sign or guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

/-- A block of actual binary guess instructions sums once over every physical
top-of-stack vector, in the order in which offsets subsequently address it. -/
theorem value_guessBlock (n : ℕ) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (List.replicate n .guess ++ ops) f bank =
      ∑ x : Fin n → Bool, value ops f (List.ofFn x ++ bank) := by
  induction n generalizing ops with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, ih,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [value, Fin.consEquiv, Finset.sum_add_distrib, add_comm]

/-- Failed acceptance remains zero through arbitrary guesses and later tests. -/
theorem value_failed (ops : List Op) (minus : Bool) (v : List Bool) :
    value ops ⟨false, minus⟩ v = 0 := by
  induction ops generalizing minus v with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [value, Op.effect, ih]

/-- One three-instruction fragment discards a top slot by replacing it with
the constant truth value and consuming that truth value as a successful guard. -/
def discardBlock (n : ℕ) : List Op :=
  (List.replicate n [.literal false, .nand, .guard]).flatten

/-- Discarding a block restores the untouched data and preserves both flags. -/
theorem value_discardBlock (pushed bank : List Bool) (ops : List Op) (f : Flags) :
    value (discardBlock pushed.length ++ ops) f (pushed ++ bank) = value ops f bank := by
  induction pushed with
  | nil => rfl
  | cons b xs ih =>
    change value (([.literal false, .nand, .guard] ++ discardBlock xs.length) ++ ops) f
      (b :: xs ++ bank) = _
    rw [List.append_assoc]
    cases b <;> cases f with | mk ok minus => cases ok <;> exact ih

end CellMacro

namespace CellSparse

/-- Stack lookup agrees with a finite vector at every address in the freshly
guessed prefix. The remaining stack may have arbitrary contents. -/
theorem lookup_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : Fin n) :
    lookup (List.ofFn x ++ tail) i.val = x i := by
  simp [lookup, List.head?_drop, List.getElem?_append_left, i.isLt]

/-- An offset past the guessed prefix reads the untouched continuation bank,
including the zero extension past its end. -/
theorem lookup_after_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : ℕ) :
    lookup (List.ofFn x ++ tail) (n + i) = lookup tail i := by
  simp [lookup, List.drop_append, List.drop_eq_nil_of_le]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellAuxSlabs.lean
section

/-!
# Disjoint exhaustive auxiliary flag storage

A cell puts the finite flag slabs consecutively at the top of its value stack.
The row-major equivalence occupies exactly the sum of the slab sizes. Every
guessed bit belongs to a checked slab, including when some slab sizes vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.AuxSlabs

variable {n : ℕ}

/-- Starting stack offset of a slab, after all preceding slabs in row order. -/
def offset (size : Fin n → ℕ) (r : Fin n) : ℕ :=
  ∑ i : Fin r.val, size (Fin.castLE r.isLt.le i)

/-- The slab view of a single full physical flag vector. -/
def view (size : Fin n → ℕ) (x : Fin (∑ r, size r) → Bool) (r : Fin n) (i : Fin (size r)) : Bool :=
  x (finSigmaFinEquiv ⟨r,i⟩)

/-- Pack all prescribed slab values into the unique physical bit vector. -/
def pack (size : Fin n → ℕ) (values : ∀ r, Fin (size r) → Bool) (k : Fin (∑ r, size r)) : Bool :=
  let q := (finSigmaFinEquiv (n := size)).symm k
  values q.1 q.2

/-- Natural-address reads from the prepended physical stack agree with the slab view. -/
theorem lookup_slab (size : Fin n → ℕ) (x : Fin (∑ r, size r) → Bool) (tail : List Bool)
    (r : Fin n) (i : Fin (size r)) :
    lookup (List.ofFn x ++ tail) (offset size r + i.val) = view size x r i := by
  rw [show offset size r + i.val = (finSigmaFinEquiv (n := size) ⟨r,i⟩).val from
    (finSigmaFinEquiv_apply (n := size) ⟨r,i⟩).symm]
  exact lookup_prefix x tail _

/-- All rows of the packed vector return exactly their stipulated flags. -/
theorem view_pack (size : Fin n → ℕ) (values : ∀ r, Fin (size r) → Bool) (r : Fin n) :
    view size (pack size values) r = values r := by
  funext i
  exact congrArg (fun (q : Σ r, Fin (size r)) => values q.1 q.2)
    ((finSigmaFinEquiv (n := size)).symm_apply_apply ⟨r, i⟩)

/-- Checking every slab fixes the entire vector, with no unexamined padding slots. -/
theorem valid_iff (size : Fin n → ℕ) (canonical : ∀ r, Fin (size r) → Bool)
    (valid : Fin n → Prop) (check : ∀ r, (Fin (size r) → Bool) → Prop)
    (hcheck : ∀ r y, check r y ↔ valid r ∧ y = canonical r)
    (x : Fin (∑ r, size r) → Bool) :
    (∀ r, check r (view size x r)) ↔ (∀ r, valid r) ∧ x = pack size canonical := by
  constructor
  · intro h
    refine ⟨fun r => ((hcheck r _).1 (h r)).1, ?_⟩
    funext k
    obtain ⟨⟨r,i⟩, rfl⟩ := (finSigmaFinEquiv (n := size)).surjective k
    change view size x r i = view size (pack size canonical) r i
    rw [view_pack, ((hcheck r _).1 (h r)).2]
  · rintro ⟨h, rfl⟩ r
    exact (hcheck r _).2 ⟨h r, view_pack size canonical r⟩

open scoped Classical in
/-- The signed (or more general additive) sum over all slab guesses retains
one continuation value exactly when every original row is valid. -/
theorem sum_checked {M : Type*} [AddCommMonoid M] (size : Fin n → ℕ)
    (canonical : ∀ r, Fin (size r) → Bool) (valid : Fin n → Prop)
    (check : ∀ r, (Fin (size r) → Bool) → Prop)
    (hcheck : ∀ r y, check r y ↔ valid r ∧ y = canonical r)
    (weight : (Fin (∑ r, size r) → Bool) → M) :
    (∑ x, if ∀ r, check r (view size x r) then weight x else 0) =
      if ∀ r, valid r then weight (pack size canonical) else 0 := by
  classical
  by_cases h : ∀ r, valid r <;> simp [valid_iff size canonical valid check hcheck, h]

end CellSparse.AuxSlabs

namespace CellMacro

open scoped Classical

/-- Execute the actual guesses, checker, and deterministic flag disposal before
an arbitrary signed continuation. A forced vector contributes exactly once. -/
theorem value_uniqueBlock (n : ℕ) (canonical : Fin n → Bool) (test : Prop) (check : List Op)
    (ops : List Op) (f : Flags) (bank : List Bool)
    (hcheck : ∀ (x : Fin n → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ bank) =
        value tail ⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ (List.ofFn x ++ bank)) :
    value (List.replicate n .guess ++ check ++ discardBlock n ++ ops) f bank =
      if test then value ops f bank else 0 := by
  classical
  simp only [List.append_assoc]
  rw [value_guessBlock]
  have step (x : Fin n → Bool) :
      value (check ++ (discardBlock n ++ ops)) f (List.ofFn x ++ bank) =
        if test ∧ x = canonical then value ops f bank else 0 := by
    rw [hcheck]
    have hd := value_discardBlock (List.ofFn x) bank ops
      (⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ : Flags)
    rw [List.length_ofFn] at hd
    rw [hd]
    by_cases h : test ∧ x = canonical
    · cases f
      simp [h]
    · simp [h, value_failed]
  simp_rw [step]
  by_cases h : test <;> simp [h]

/-- Sum over the actual internal wire guesses, followed by the exhaustive auxiliary
flag block. A successful continuation sees the original wire bank and its supplied
external suffix. Every rejected wire assignment contributes zero. -/
theorem value_wireAndAux (wires aux : ℕ)
    (canonical : (Fin wires → Bool) → Fin aux → Bool) (test : (Fin wires → Bool) → Prop)
    (check ops : List Op) (f : Flags) (external : List Bool)
    (hcheck : ∀ (w : Fin wires → Bool) (x : Fin aux → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ (List.ofFn w ++ external)) =
        value tail ⟨f.ok && decide (test w ∧ x = canonical w), f.minus⟩
          (List.ofFn x ++ (List.ofFn w ++ external))) :
    value (List.replicate wires .guess ++ (List.replicate aux .guess ++ check ++ discardBlock aux ++ ops))
        f external =
      ∑ w, if test w then value ops f (List.ofFn w ++ external) else 0 := by
  rw [value_guessBlock]
  exact Finset.sum_congr rfl fun w _ =>
    value_uniqueBlock aux (canonical w) (test w) check ops f (List.ofFn w ++ external) (hcheck w)

end CellMacro

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseChecks.lean
section

/-! # Compiling sparse equality ranges and zero pins into private instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Symbolic bit address of a copy and lane inside a bounded generator loop. -/
def Port.expr (p : Port) (i k : NatExpr) : NatExpr :=
  .add (.add (.lit p.base) (.mul i (.lit p.copyStride))) (.mul k (.lit p.laneStride))

@[simp] theorem Port.eval_expr (p : Port) (i k : NatExpr) (e : List ℕ) :
    (p.expr i k).eval e = p.atBit (i.eval e) (k.eval e) := rfl

/-- A deterministic compiler fragment checks a Boolean property and preserves the
value bank and accumulated sign for every following instruction stream. -/
def Checks (s : Stmt) (e : List ℕ) (test : (ℕ → Bool) → Bool) : Prop :=
  ∀ (ops : List Op) (f : Flags) (v : List Bool),
    value (s.expand e ++ ops) f v = value ops ⟨f.ok && test (lookup v), f.minus⟩ v

/-- A single expression guard checks precisely its truth value. -/
theorem term_checks (a : Term) (e : List ℕ) : Checks a.guard e (fun bank => a.eval e bank) :=
  a.value_guard e

private theorem flat_checks {α : Type*} (rows : List α) (emit : α → List Op)
    (test : α → (ℕ → Bool) → Bool)
    (h : ∀ i ∈ rows, ∀ ops (f : Flags) v, value (emit i ++ ops) f v =
      value ops ⟨f.ok && test i (lookup v), f.minus⟩ v) (ops : List Op) (f : Flags) (v : List Bool) :
    value (rows.flatMap emit ++ ops) f v =
      value ops ⟨f.ok && rows.all (fun i => test i (lookup v)), f.minus⟩ v := by
  induction rows generalizing f with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.all_cons]
    rw [h i (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]
    simp [Bool.and_assoc]

/-- Repeating a guard over an interval checks all copies in their original order. -/
theorem loop_checks (b : NatExpr) (s : Stmt) (e : List ℕ) (test : ℕ → (ℕ → Bool) → Bool)
    (h : ∀ i < b.eval e, Checks s (i :: e) (test i)) :
    Checks (.loop b s) e (fun bank => (List.range (b.eval e)).all fun i => test i bank) :=
  fun ops f v => flat_checks (List.range (b.eval e)) (fun i => s.expand (i :: e)) test
    (fun i hi => h i (List.mem_range.mp hi)) ops f v

/-- Concatenating a list of guard fragments conjoins their checks. -/
theorem sequence_checks {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (test : α → (ℕ → Bool) → Bool) (h : ∀ x ∈ xs, Checks (s x) e (test x)) :
    Checks (sequence (xs.map s)) e (fun bank => xs.all fun x => test x bank) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flat_checks xs _ test h ops f v

/-- One generator row handles every copy and lane of a zero-pinned range. -/
def zeroRow (copies lanes : ℕ) (p : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes) ((Term.wire (p.expr (.index 1) (.index 0))).not.guard))

/-- One generator row joins two repeated ranges lane for lane. -/
def equalRow (copies lanes : ℕ) (p q : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes)
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))).guard)

/-- Acceptance of the emitted zero-pinning instructions is equivalent to the
pointwise condition on all designated addresses. -/
theorem zeroRow_correct (copies lanes : ℕ) (p : Port) (e : List ℕ) :
    Checks (zeroRow copies lanes p) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  apply term_checks

/-- Compiled equality rows test all designated bit equalities and leave every wire intact. -/
theorem equalRow_correct (copies lanes : ℕ) (p q : Port) (e : List ℕ) :
    Checks (equalRow copies lanes p q) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k =>
        decide (bank (p.atBit i k) = bank (q.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  simpa only [Term.eval_equal, Term.eval, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
    List.getD_cons_succ] using term_checks
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))) (k :: i :: e)

/-- The Boolean zero test is the semantic zero-pin record. -/
theorem zero_checks_iff (copies lanes : ℕ) (p : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) =
      true ↔ zeroValid bank copies lanes p := by simp [zeroValid]

/-- The Boolean wire-pairing test is the semantic interval equality. -/
theorem equal_checks_iff (copies lanes : ℕ) (p q : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k =>
      decide (bank (p.atBit i k) = bank (q.atBit i k))) = true ↔ equalValid bank copies lanes p q := by
  simp [equalValid]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrefixCount.lean
section

/-!
# Unique prefix counts in the cell's Boolean witness bank

The row for prefix length `i` has one flag for each integer count from zero to the
cap. If a count exceeds the cap, all those flags are false. The transition checks
force every auxiliary bit, including flags on overflowed prefixes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Prefix

/-- Number of matches among the first `i` entries of a fixed assignment. -/
def count (m : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => count m i + (m i).toNat

/-- There is at most one contribution per position. -/
theorem count_le (m : ℕ → Bool) (i : ℕ) : count m i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => cases h : m i <;> simp [count,h] <;> omega

/-- Row-major address of a prefix flag. -/
def address (base cap i k : ℕ) : ℕ := base + i*(cap+1) + k

/-- The Boolean transition at count `k`; count zero has no predecessor on a match. -/
def next (m : Bool) (f : ℕ → Bool) (k : ℕ) : Bool :=
  ((!m) && f k) || (m && (if k = 0 then false else f (k-1)))

/-- Initial row: only zero matches occur in the empty prefix. -/
def Initial (cap : ℕ) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags 0 k = decide (k=0)

/-- A single row is obtained from its predecessor by a conditional unit shift. -/
def Step (cap i : ℕ) (m : Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags (i+1) k = next m (flags i) k

/-- The auxiliary flags pass their initialization and all prefix transitions. -/
def Valid (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  Initial cap flags ∧ ∀ i < copies, Step cap i (m i) flags

private theorem next_canonical (m : ℕ → Bool) (i k : ℕ) :
    next (m i) (fun s => decide (count m i = s)) k = decide (count m (i+1) = k) := by
  cases hm : m i <;> cases k <;> simp [next,count,hm]

/-- Each auxiliary bit has the unique value prescribed by the true prefix count. -/
theorem valid_iff (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) :
    Valid copies cap m flags ↔ ∀ i ≤ copies, ∀ k ≤ cap, flags i k = decide (count m i = k) := by
  constructor
  · rintro ⟨h₀,hs⟩ i
    induction i with
    | zero =>
      intro _ k hk
      simpa [count, eq_comm] using h₀ k hk
    | succ i ih =>
      intro hi k hk
      rw [hs i (by omega) k hk, ← next_canonical, next, next, ih (by omega) k hk, ih (by omega) (k-1) (by omega)]
  · intro h
    refine ⟨fun k hk => ?_, fun i hi k hk => ?_⟩
    · simpa [count, eq_comm] using h 0 (Nat.zero_le _) k hk
    · rw [h (i+1) (by omega) k hk, ← next_canonical, next, next, h i hi.le k hk, h i hi.le (k-1) (by omega)]

/-- Zero-extend a finite flag table for the natural-index recurrence. -/
def getFlags {copies cap : ℕ} (f : Fin (copies+1) → Fin (cap+1) → Bool) (i k : ℕ) : Bool :=
  if hi : i ≤ copies then if hk : k ≤ cap then f ⟨i, by omega⟩ ⟨k,by omega⟩ else false else false

/-- The rectangular auxiliary bank has exactly one satisfying assignment for each
input match sequence. The finite indices cover every bit in the allocated block. -/
theorem existsUnique_flags (copies cap : ℕ) (m : ℕ → Bool) :
    ∃! f : Fin (copies+1) → Fin (cap+1) → Bool, Valid copies cap m (getFlags f) := by
  refine ⟨fun i k => decide (count m i.val = k.val), (valid_iff ..).mpr ?_, ?_⟩
  · intro i hi k hk
    simp [getFlags,hi,hk]
  · intro f h
    funext i k
    have hi : i.val ≤ copies := by omega
    have hk : k.val ≤ cap := by omega
    simpa [getFlags,hi,hk] using (valid_iff copies cap m (getFlags f)).mp h i.val hi k.val hk

end CellSparse.Prefix

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrefixGenerator.lean
section

/-!
# Bounded-loop bytecode for one-hot prefix recurrences

Each row is a single loop over candidate counts. A caller can supply the row index
and the match predicate from an enclosing box/copy loop. Entering the candidate
loop shifts those lexical counters by one, preserving their denotations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Embed an address expression under a fresh innermost lexical counter. -/
def NatExpr.weaken : NatExpr → NatExpr
  | .lit n => .lit n
  | .index d => .index (d+1)
  | .add a b => .add a.weaken b.weaken
  | .mul a b => .mul a.weaken b.weaken
  | .sub a b => .sub a.weaken b.weaken

@[simp] theorem NatExpr.eval_weaken (a : NatExpr) (k : ℕ) (e : List ℕ) :
    a.weaken.eval (k :: e) = a.eval e := by
  induction a <;> simp [weaken, eval, *]

/-- Move a Boolean test under one new lexical loop, without changing its bank reads. -/
def Term.weaken : Term → Term
  | .lit b => .lit b
  | .wire a => .wire a.weaken
  | .paramBit a i => .paramBit a.weaken i.weaken
  | .not a => .not a.weaken
  | .and a b => .and a.weaken b.weaken
  | .or a b => .or a.weaken b.weaken

@[simp] theorem Term.eval_weaken (a : Term) (k : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    a.weaken.eval (k :: e) bank = a.eval e bank := by
  induction a <;> simp [weaken, eval, *]

namespace Prefix

/-- Address of a single Boolean prefix flag in a symbolic row and column. -/
def flagTerm (base cap : ℕ) (i k : NatExpr) : Term :=
  .wire (.add (.add (.lit base) (.mul i (.lit (cap+1)))) k)

@[simp] theorem eval_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (flagTerm base cap i k).eval e bank = bank (address base cap (i.eval e) (k.eval e)) := rfl

/-- Initialization of the entire zero-prefix row from a single descriptor body. -/
def initGen (base cap : ℕ) : Stmt :=
  let f := flagTerm base cap (.lit 0) (.index 0)
  .loop (.lit (cap+1)) (.ifEq (.index 0) (.lit 0) f.guard f.not.guard)

/-- Compare one next-row flag to the selected preceding candidate. -/
def rowTest (base cap : ℕ) (i k : NatExpr) (m : Term) (prior : Term) : Term :=
  (flagTerm base cap (.add i (.lit 1)) k).equal
    (.or (.and m.not (flagTerm base cap i k)) (.and m prior))

/-- Verify one row at a symbolic prefix index; only the match predicate for this
one occurrence is embedded, independent of the number of preceding occurrences. -/
def stepGen (base cap : ℕ) (i : NatExpr) (m : Term) : Stmt :=
  let j := i.weaken
  let t := m.weaken
  let k := NatExpr.index 0
  .loop (.lit (cap+1)) (.ifEq k (.lit 0)
    (rowTest base cap j k t (.lit false)).guard
    (rowTest base cap j k t (flagTerm base cap j (.sub k (.lit 1)))).guard)

/-- The complete two-loop check with a caller-supplied match predicate. -/
def generator (base copies cap : ℕ) (matched : NatExpr → Term) : Stmt :=
  .seq (initGen base cap) (.loop (.lit copies) (stepGen base cap (.index 0) (matched (.index 0))))

/-- Replacing a guard's predicate by a pointwise equal predicate preserves its bytecode semantics. -/
theorem checks_congr {a : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (h : Checks a e p) (he : ∀ bank, p bank = q bank) : Checks a e q := fun ops f v =>
  (h ops f v).trans (by rw [he])

/-- Sequencing two compiled guard blocks conjoins the two checks. -/
theorem seq_checks {a b : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (ha : Checks a e p) (hb : Checks b e q) : Checks (.seq a b) e (fun bank => p bank && q bank) := by
  intro ops f v
  rw [Stmt.expand, List.append_assoc, ha, hb]
  simp [Bool.and_assoc]

open scoped Classical

/-- Initialization checks the exact initial row, with the value and sign stacks restored. -/
theorem initGen_checks (base cap : ℕ) (e : List ℕ) :
    Checks (initGen base cap) e (fun bank => decide (Initial cap fun i k => bank (address base cap i k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap 0 k) = decide (k=0))
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k = 0 <;> simp [Stmt.expand,NatExpr.eval,hk,Term.guard,
      CellMacro.value, CellMacro.Op.effect, flagTerm,Term.emit,flip,t,address,lookup]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Initial]

/-- Each generated row checks the exact prefix-count recurrence for the indicated
symbolic index and the indicated Boolean expression. -/
theorem stepGen_checks (base cap : ℕ) (i : NatExpr) (m : Term) (e : List ℕ) :
    Checks (stepGen base cap i m) e (fun bank => decide (Step cap (i.eval e) (m.eval e bank)
      fun j k => bank (address base cap j k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap (i.eval e + 1) k) =
    next (m.eval e bank) (fun j => bank (address base cap (i.eval e) j)) k)
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k=0 <;> simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, ite_true,
      ite_false, Term.value_guard, rowTest, Term.eval_equal, Term.eval, eval_flagTerm, NatExpr.eval_weaken,
      Term.eval_weaken, NatExpr.eval, List.getD_cons_zero, t, next, hk]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Step]

/-- The full generator enforces exactly the unique prefix-count flag table. -/
theorem generator_checks (base copies cap : ℕ) (matched : NatExpr → Term) (e : List ℕ)
    (m : (ℕ → Bool) → ℕ → Bool)
    (hm : ∀ bank i, (matched (.index 0)).eval (i :: e) bank = m bank i) :
    Checks (generator base copies cap matched) e (fun bank =>
      decide (Valid copies cap (m bank) fun i k => bank (address base cap i k))) := by
  apply checks_congr (seq_checks (initGen_checks base cap e)
    (loop_checks (.lit copies) _ e (fun i bank => decide (Step cap i (m bank i)
      fun j k => bank (address base cap j k))) ?_))
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [Valid,NatExpr.eval]
  · intro i _
    apply checks_congr (stepGen_checks base cap (.index 0) (matched (.index 0)) (i :: e))
    intro bank
    simp [NatExpr.eval, hm]

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrefixCost.lean
section

/-! # Explicit private clock bounds for one-hot prefix tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse
open CellMacro (stream)

@[simp] theorem Term.nodes_weaken (t : Term) : t.weaken.nodes = t.nodes := by
  induction t <;> simp [weaken,nodes, *]

@[simp] theorem Term.bounded_weaken (t : Term) (e : List ℕ) (k A : ℕ) :
    t.weaken.Bounded (k::e) A ↔ t.Bounded e A := by
  induction t <;> simp [weaken,Bounded, *]

@[simp] theorem Term.nodes_equal (a b : Term) : (a.equal b).nodes = 2*a.nodes+2*b.nodes+5 := by
  simp [equal,nodes]; omega

@[simp] theorem Term.bounded_equal (a b : Term) (e : List ℕ) (A : ℕ) :
    (a.equal b).Bounded e A ↔ a.Bounded e A ∧ b.Bounded e A := by
  simp [equal,Bounded]

/-- Uniform cost of one expression guard in a private program. -/
def guardCost (A N : ℕ) := N*(A+N+20)+5

namespace Prefix

@[simp] theorem nodes_flagTerm (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).nodes = 1 := rfl

@[simp] theorem bounded_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (A : ℕ) :
    (flagTerm base cap i k).Bounded e A ↔ address base cap (i.eval e) (k.eval e) ≤ A := Iff.rfl

/-- Initialize a complete row in one guard per candidate. -/
theorem initGen_work_le (base cap A N : ℕ) (e : List ℕ) (hN : 2 ≤ N)
    (hA : ∀ k ≤ cap, address base cap 0 k ≤ A) :
    work (initGen base cap) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if k=0 then _ else _)).length ≤ _
  split
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp; omega
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp [Term.nodes]; omega

/-- Each count candidate of a single symbolic row costs one local expression
guard. The bound charges the true address of every selected flag. -/
theorem stepGen_work_le (base cap A N : ℕ) (i : NatExpr) (m : Term) (e : List ℕ)
    (hm : m.Bounded e A) (hn : 4*m.nodes+19 ≤ N)
    (ha : ∀ k ≤ cap, address base cap (i.eval e) k ≤ A ∧ address base cap (i.eval e+1) k ≤ A) :
    work (stepGen base cap i m) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  have h₁ := (ha k (by omega)).1
  have h₂ := (ha k (by omega)).2
  have h₃ := (ha (k-1) (by omega)).1
  change (stream (if k=0 then _ else _)).length ≤ _
  split <;> apply Term.work_guard_le
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,h₃,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega

/-- A complete prefix table requires exactly one guard per rectangular candidate
slot, with the same upper bound for initialization and each transition. -/
theorem generator_work_le (base copies cap A N : ℕ) (m : NatExpr → Term) (e : List ℕ)
    (hm : ∀ i < copies, (m (.index 0)).Bounded (i::e) A) (hn : 4*(m (.index 0)).nodes+19 ≤ N)
    (ha : ∀ i ≤ copies, ∀ k ≤ cap, address base cap i k ≤ A) :
    work (generator base copies cap m) e ≤ (copies+1)*(cap+1)*guardCost A N := by
  rw [generator, work_seq]
  have h₀ := initGen_work_le base cap A N e (by omega) (ha 0 (Nat.zero_le _))
  have hs := work_loop_le (.lit copies) (stepGen base cap (.index 0) (m (.index 0))) e
    ((cap+1)*guardCost A N) (fun i hi => stepGen_work_le base cap A N _ _ _ (hm i hi) hn
      (fun k hk => ⟨ha i hi.le k hk, ha (i+1) hi k hk⟩))
  change _ ≤ copies*((cap+1)*guardCost A N) at hs
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLiteralLoops.lean
section

/-! # Statically literal repetition counts in a cell descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Each loop count occurs literally in the finite descriptor, including in unchosen branches. -/
def Stmt.LiteralLoops : Stmt → Prop
  | .seq a b => a.LiteralLoops ∧ b.LiteralLoops
  | .loop e b => (∃ k, e = .lit k) ∧ b.LiteralLoops
  | .ifEq _ _ y n => y.LiteralLoops ∧ n.LiteralLoops
  | _ => True

/-- Scanning a finite sequence preserves literal bounds. -/
theorem sequence_literalLoops (ss : List Stmt) (h : ∀ s ∈ ss, s.LiteralLoops) :
    (sequence ss).LiteralLoops := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨h _ List.mem_cons_self, ih (fun x hx => h x (.tail _ hx))⟩

/-- Emitting a Boolean expression introduces no computed repeat count. -/
theorem Term.emit_literalLoops (t : Term) (d : ℕ) : (t.emit d).LiteralLoops := by
  induction t generalizing d with
  | lit | wire | paramBit => trivial
  | not a ha => simp [emit,Stmt.LiteralLoops,ha,flip]
  | and a b ha hb | or a b ha hb =>
    simp [emit,sequence,Stmt.LiteralLoops,ha,hb,flip]

/-- The final guard instruction introduces no loop. -/
theorem Term.guard_literalLoops (t : Term) : t.guard.LiteralLoops := ⟨t.emit_literalLoops 0,trivial⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

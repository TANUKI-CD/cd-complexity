-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.StructuredStackCount
import OAI.Computability.VPVNP.RAMTapeSuccessorFields
import Mathlib.Data.List.FinRange
import OAI.Computability.VPVNP.StructuredStackClock
import OAI.Computability.VPVNP.LinearNormalizationTower
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import OAI.Computability.VPVNP.StructuredStackCall
import Mathlib.Tactic.DeriveFintype
import OAI.Computability.VPVNP.QueryProgram
import OAI.Computability.VPVNP.RAMTapeWordSimple
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import OAI.Computability.VPVNP.RAMTapeCeilLogCost

-- OAI/Computability/VPVNP/RAMTapeRecords.lean
section

/-!
# Fixed control for emitting a whole five-word RAM probe record

The call interpreter stages the tag, address, value, call start and probe
ordinal in five word stacks. Each emission takes one free slot, copies all
five words in order, and restores the caller's registers. The empty and
malformed remaining-slot counters reject without continuing.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMSerialization

private def putFields : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (appendWord (.field j)).followedBy (putFields js)

private def words (s : Stacks Port) (js : List (Fin 5)) : List Bool := js.flatMap (fun j => s (.field j))

private theorem putFields_run (js : List (Fin 5)) (s : Stacks Port) (w : ℕ)
    (ht : s .temp = []) (hf : ∀ j ∈ js, (s (.field j)).length = w) :
    (putFields js).Runs (js.length*(5*w+2)+1) s
      (Function.update s .reverseBuffer ((words s js).reverse ++ s .reverseBuffer)) := by
  induction js generalizing s with
  | nil => simpa [putFields, FiniteRoutine.ret, words, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] using Routine.runs_ret s
  | cons j js ih =>
    let mid := Function.update s .reverseBuffer ((s (.field j)).reverse ++ s .reverseBuffer)
    have h₁ : (appendWord (.field j)).Runs (5*w+2) s mid := by
      simpa only [mid, hf j (List.mem_cons_self ..)] using
        appendWord_run (src := .field j) (by simp) (by simp) s ht
    have h₂ := ih mid (by simpa [mid] using ht) (fun i hi => by
      simpa [mid] using hf i (List.mem_cons_of_mem _ hi))
    have he : words mid js = words s js := by simp [words, mid]
    have hh := h₁.followedBy h₂
    rw [he] at hh
    rw [show 5*w+2+(js.length*(5*w+2)+1) = (js.length+1)*(5*w+2)+1 by ring] at hh
    simpa only [putFields, mid, Function.update_self, Function.update_idem, words, List.flatMap_cons,
      List.reverse_append, List.append_assoc, List.length_cons] using hh

/-- The one-record callback. The tag selects initialization, read or write
and all fields already occupy the paper's fixed word width. -/
def appendRecord : FiniteRoutine Port := .ofRoutine
  (Routine.popCase Port.remaining (Routine.halt false) (Routine.halt false)
    (putFields (List.finRange 5)).body)

/-- Bank after record emission, with the new free-slot tally and the reversed record encoding
prepended to the buffer. -/
def emitted (s : Stacks Port) (left encoded : List Bool) : Stacks Port :=
  Function.update (Function.update s .remaining left) .reverseBuffer (encoded.reverse ++ s .reverseBuffer)

/-- Staging canonical record words in the five registers produces precisely
the bits of the paper's physical slot, with no fresh choices. -/
theorem appendRecord_run {w : ℕ} (hw : 2 ≤ w) (record : Option (WordRecord w))
    (s : Stacks Port) (left : List Bool) (hleft : s .remaining = true::left)
    (ht : s .temp = []) (hf : ∀ j, s (.field j) = BurstRAM.wordBits ((recordFormat hw).words record j)) :
    appendRecord.Runs (25*w+12) s
      (emitted s left (List.ofFn ((recordFormat hw).encode record))) := by
  let next := Function.update s Port.remaining left
  have hwords (j : Fin 5) : next (.field j) = BurstRAM.wordBits ((recordFormat hw).words record j) := by
    simpa [next] using hf j
  have h := putFields_run (List.finRange 5) next w (by simpa [next] using ht)
    (fun j _ => by rw [hwords, length_wordBits])
  have he : words next (List.finRange 5) = List.ofFn ((recordFormat hw).encode record) := by
    rw [SuccessorFields.raw_eq_flatten_words, Format.encode, Equiv.symm_apply_apply]
    unfold words
    rw [List.flatMap_def, List.ofFn_eq_map]
    simp only [hwords]
  rw [he] at h
  have hr := Routine.runs_popCase_true Port.remaining (Routine.halt false) (Routine.halt false)
    (putFields (List.finRange 5)).body hleft h
  rw [List.length_finRange, show 5*(5*w+2)+1+1=25*w+12 by ring] at hr
  simpa only [appendRecord, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, emitted, next,
    Function.update_of_ne (by decide : Port.reverseBuffer ≠ Port.remaining)] using hr

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeRecordBuffer.lean
section

/-!
# Relating the emitted tape records to the site's initial sorting array

One invocation of the record callback extends the accumulated prefix by the
canonical bits of the staged record. Closing an admitted prefix adds just the
vacant physical slots. Its decoded wire array is the `localRecords` input to
the distributed validator, including the initialization record at sites with
no calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMMemory RAMSerialization

variable {w H : ℕ}

/-- Between emissions all output bits are on the reverse buffer, and every
free slot is represented by one true mark. -/
structure Holds (hw : 2 ≤ w) (H : ℕ) (records : List (WordRecord w)) (s : Stacks Port) : Prop where
  fit : records.length ≤ 4*H
  scratch : s .temp = []
  zeros : s .zeros = List.replicate w false
  remaining : s .remaining = List.replicate (4*H-records.length) true
  buffer : s .reverseBuffer = (serialized hw (records.map some)).reverse
  output : s .output = []

/-- Constructing a single probe or initialization record does not change
the caller's five word registers. It extends the physical array once. -/
theorem Holds.emit {hw : 2 ≤ w} {records : List (WordRecord w)} {s : Stacks Port}
    (h : Holds hw H records s) (hfree : records.length < 4*H) (r : WordRecord w)
    (hf : ∀ j, s (.field j) = BurstRAM.wordBits ((recordFormat hw).words (some r) j)) :
    let left := List.replicate (4*H-(records.length+1)) true
    let t := emitted s left (List.ofFn ((recordFormat hw).encode (some r)))
    appendRecord.Runs (25*w+12) s t ∧ Holds hw H (records++[r]) t := by
  dsimp only
  have hlen : 4*H-records.length = 4*H-(records.length+1)+1 := by omega
  refine ⟨appendRecord_run hw (some r) s _ (by rw [h.remaining, hlen, List.replicate_succ]) h.scratch hf,
    ⟨by simp; omega, by simpa [emitted] using h.scratch, by simpa [emitted] using h.zeros, ?_, ?_,
      by simpa [emitted] using h.output⟩⟩
  · simp [emitted]
  · simp [emitted, h.buffer, serialized, List.reverse_append]

/-- The remaining indices return the unique empty slot. -/
def slots (H : ℕ) (records : List (WordRecord w)) : Fin (4*H) → Option (WordRecord w) :=
  fun i => records[i.val]?

theorem slots_list (H : ℕ) (records : List (WordRecord w)) (hfit : records.length ≤ 4*H) :
    List.ofFn (slots H records) = records.map some ++ List.replicate (4*H-records.length) none := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 4*H
  · rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj), List.getElem_ofFn]
    change some (records[j]?) = _
    by_cases h : j < records.length
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h), List.length_map,
        List.getElem?_eq_none (Nat.le_of_not_gt h)]
      simp [show j-records.length < 4*H-records.length by omega]
  · have hl : (records.map some ++ List.replicate (4*H-records.length) (none : Option (WordRecord w))).length
        = 4*H := by simp only [List.length_append, List.length_map, List.length_replicate]; omega
    rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; omega),
      List.getElem?_eq_none (by rw [hl]; omega)]

theorem Holds.close {hw : 2 ≤ w} {records : List (WordRecord w)} {s : Stacks Port}
    (h : Holds hw H records s) :
    RecordBuffer.close.Runs ((4*H-records.length)*(25*w+12)+1+(2*(4*H*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer []) .output
        (List.ofFn ((blockFormat H hw).encode (slots H records)))) :=
  close_block hw _ s _ _ (slots_list H records h.fit) h.scratch h.zeros h.remaining h.buffer h.output

/-- Widening the emitted slots, in order, recovers the complete typed input
to the actual Batcher sorting replay. -/
theorem slots_eq_localRecords {e v start : ℕ} (header : ℕ → Word w) (rs : List (Report w))
    (records : List (WordRecord w))
    (hrecs : records.map WordRecord.record = initRecord header v :: probeRecords start rs)
    (i : Fin (2^(2+e))) :
    ((slots (2^e) records (recordPosition e i)).map WordRecord.record) =
      (localRecords header e v start rs i).record := by
  let a := records.map WordRecord.record
  have hj : (recordPosition e i).val = i.val := rfl
  simp only [slots, hj, ← List.getElem?_map, hrecs, localRecords, siteRecordBlock]
  let occupied := initRecord header v :: probeRecords start rs
  change occupied[i.val]? = ((occupied.map some ++ List.replicate _ none)[i.val]?).getD none
  by_cases h : i.val < occupied.length
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h), List.length_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h)]
    simp

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortCompareCost.lean
section

/-!
# Word program for one sorting comparison

The fixed five-word format is ordered first by address, then by the
initialization flag, start cost and probe ordinal. Ties are broken by kind
and value. Empty records follow every occupied record. The comparator below
uses only fixed-offset reads, word constants, comparisons and conditional
selection. Each expression node costs one elementary operation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMMemory RAMSerialization

namespace WordCompare

/-- Word expressions. A conditional selection is evaluated after its three
operands, so the operation count is independent of the input. -/
inductive Expr where
  | field (right : Bool) (index : Fin 5)
  | const (n : Fin 4)
  | eq (a b : Expr)
  | lt (a b : Expr)
  | le (a b : Expr)
  | select (test yes no : Expr)

/-- Two five-word comparison operands indexed by side and by field within each record. -/
abbrev Input := Bool → Fin 5 → ℕ

/-- Evaluate a comparison expression on the two input records, encoding truth by one and
selecting the false arm on a zero test. -/
def Expr.eval (x : Input) : Expr → ℕ
  | .field right index => x right index
  | .const n => n.val
  | .eq a b => if a.eval x = b.eval x then 1 else 0
  | .lt a b => if a.eval x < b.eval x then 1 else 0
  | .le a b => if a.eval x ≤ b.eval x then 1 else 0
  | .select test yes no => if test.eval x = 0 then no.eval x else yes.eval x

/-- Word-operation count for a comparison expression, charging field accesses, constants,
comparisons, and both arms of a select. -/
def Expr.steps : Expr → ℕ
  | .field .. | .const _ => 1
  | .eq a b | .lt a b | .le a b => a.steps + b.steps + 1
  | .select test yes no => test.steps + yes.steps + no.steps + 1

/-- Each intermediate result fits one word when both operands fit.
The immediate constants use at most two bits. -/
theorem Expr.eval_lt {w : ℕ} (hw : 2 ≤ w) {x : Input} (hx : ∀ b i, x b i < 2 ^ w) (e : Expr) :
    e.eval x < 2 ^ w := by
  have hsize : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  induction e with
  | field b i => exact hx b i
  | const n => exact n.isLt.trans_le hsize
  | eq | lt | le => simp only [Expr.eval]; split <;> omega
  | select => simp only [Expr.eval]; split <;> assumption

private def occupied (right : Bool) : Expr :=
  .select (.lt (.const 3) (.field right 0)) (.const 0) (.lt (.const 0) (.field right 0))

private def lexStep (a b tail : Expr) : Expr := .select (.eq a b) tail (.lt a b)

private def compareField (i : Fin 5) (tail : Expr) : Expr :=
  lexStep (.field false i) (.field true i) tail

private def probeFlag (right : Bool) : Expr := .lt (.const 1) (.field right 0)

/-- The straight-line word comparison for two encoded slots. Tags outside
the occupied range 1--3 compare as empty, as in the parser. -/
def program : Expr :=
  .select (occupied true)
    (.select (occupied false)
      (compareField 1 (lexStep (probeFlag false) (probeFlag true)
        (compareField 3 (compareField 4 (compareField 0 (.le (.field false 2) (.field true 2)))))))
      (.const 0))
    (.const 1)

private def tag : Kind → ℕ
  | .init => 1
  | .read => 2
  | .write => 3

/-- Word values of the paper's physical record, viewed as naturals. -/
def slotWords {w : ℕ} (s : OrderedSlot (Word w)) : Fin 5 → ℕ :=
  match s.record with
  | none => fun _ ↦ 0
  | some r => ![tag r.kind, r.address, r.value.val, r.startCost, r.ordinal]

/-- Assemble the comparator input from two five-word arrays, choosing the right array on true
and the left array on false. -/
def inputs (l r : Fin 5 → ℕ) : Input := fun side ↦ if side then r else l

private def kindIndex : Kind → ℕ
  | .init => 0
  | .read => 1
  | .write => 2

private abbrev Code (V : Type*) :=
  WithTop (Lex (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))) × Lex (ℕ × V)))

private def key {V : Type*} (s : OrderedSlot V) : Code V :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.timestamp), toLex (kindIndex r.kind, r.value)))

private theorem le_iff_key {V : Type*} [LinearOrder V] (s t : OrderedSlot V) :
    s ≤ t ↔ key s ≤ key t := Iff.rfl

private theorem program_slots {w : ℕ} (s t : OrderedSlot (Word w)) :
    program.eval (inputs (slotWords s) (slotWords t)) ≠ 0 ↔ s ≤ t := by
  rcases s with ⟨_ | ⟨k, a, v, c, j⟩⟩ <;> rcases t with ⟨_ | ⟨k', a', v', c', j'⟩⟩
  all_goals rw [le_iff_key]
  all_goals first | cases k | skip
  all_goals first | cases k' | skip
  all_goals simp [program, occupied, compareField, lexStep, probeFlag, Expr.eval, inputs,
    slotWords, tag, key, kindIndex, Record.timestamp, Prod.Lex.toLex_le_toLex,
    Prod.Lex.toLex_lt_toLex]
  all_goals try split_ifs
  all_goals (try simp_all) <;> omega

end WordCompare

/-- Result and elementary word count of the fixed comparator. Natural field
values represent one word for every slot supplied by the word-format parser. -/
def compareSlots {w : ℕ} (s t : OrderedSlot (Word w)) : Bool × ℕ :=
  (decide (WordCompare.program.eval (WordCompare.inputs (WordCompare.slotWords s)
    (WordCompare.slotWords t)) ≠ 0), WordCompare.program.steps)

theorem compareSlots_result {w : ℕ} (s t : OrderedSlot (Word w)) :
    (compareSlots s t).1 = decide (s ≤ t) :=
  decide_eq_decide.mpr (WordCompare.program_slots s t)

@[simp] theorem compareSlots_steps {w : ℕ} (s t : OrderedSlot (Word w)) :
    (compareSlots s t).2 = 66 := rfl

/-- The word-level representation supplied by the five-word parser, including
its convention for unknown tags and noncanonical padding. Canonicality is
checked separately by `Format.decode`. -/
def parsedSlot {w : ℕ} (hw : 2 ≤ w) (x : Fin 5 → Word w) : OrderedSlot (Word w) :=
  ⟨((recordFormat hw).parse x).map WordRecord.record⟩

namespace WordCompare

private def Occupied (x : Fin 5 → ℕ) : Prop := 0 < x 0 ∧ x 0 ≤ 3

private instance (x : Fin 5 → ℕ) : Decidable (Occupied x) :=
  inferInstanceAs (Decidable (0 < x 0 ∧ x 0 ≤ 3))

private def normalize (x : Fin 5 → ℕ) : Fin 5 → ℕ := if Occupied x then x else fun _ ↦ 0

private theorem occupied_eval (x : Input) (side : Bool) :
    (occupied side).eval x = if Occupied (x side) then 1 else 0 := by
  by_cases hi : 3 < x side 0
  · simp [occupied, Expr.eval, Occupied, hi, Nat.not_le_of_lt hi]
  · have hle := Nat.le_of_not_gt hi
    by_cases hpos : 0 < x side 0 <;> simp [occupied, Expr.eval, Occupied, hi, hle, hpos]

private theorem program_normalize (x y : Fin 5 → ℕ) :
    program.eval (inputs x y) = program.eval (inputs (normalize x) (normalize y)) := by
  by_cases hy : Occupied y
  · by_cases hx : Occupied x
    · simp [normalize, hx, hy]
    · have hz : ¬Occupied (fun _ ↦ 0) := by simp [Occupied]
      simp [program, Expr.eval, occupied_eval, inputs, normalize, hx, hy, hz]
  · have hz : ¬Occupied (fun _ ↦ 0) := by simp [Occupied]
    simp [program, Expr.eval, occupied_eval, inputs, normalize, hy, hz]

private theorem slotWords_parse {w : ℕ} (hw : 2 ≤ w) (a : Fin 5 → Word w) :
    slotWords (parsedSlot hw a) = normalize (fun i ↦ (a i).val) := by
  by_cases hv : Occupied (fun i ↦ (a i).val)
  · rw [normalize, ite_eq_left hv]
    change 0 < (a 0).val ∧ (a 0).val ≤ 3 at hv
    have ht : (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by omega
    rcases ht with h | h | h <;> funext i <;> fin_cases i <;>
      simp [slotWords, parsedSlot, recordFormat, WordRecord.record, tag, h]
  · rw [normalize, ite_eq_right hv]
    change ¬(0 < (a 0).val ∧ (a 0).val ≤ 3) at hv
    have h₁ : (a 0).val ≠ 1 := by omega
    have h₂ : (a 0).val ≠ 2 := by omega
    have h₃ : (a 0).val ≠ 3 := by omega
    simp [slotWords, parsedSlot, recordFormat]

end WordCompare

namespace WordCompare

private def flag {w : ℕ} (hw : 2 ≤ w) (p : Prop) [Decidable p] : Word w :=
  if p then ⟨1, by have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; omega⟩ else 0

private theorem flag_val {w : ℕ} (hw : 2 ≤ w) (p : Prop) [Decidable p] :
    (flag hw p).val = if p then 1 else 0 := by
  by_cases h : p <;> simp [flag, h]

/-- Execute the syntax using genuine `w`-bit words. Each operand is evaluated
before its instruction, including all three inputs of conditional selection. -/
def Expr.runWord {w : ℕ} (hw : 2 ≤ w) (x : Bool → Fin 5 → Word w) : Expr → Word w × ℕ
  | .field b i => (x b i, 1)
  | .const n => (⟨n.val, n.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)⟩, 1)
  | .eq a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 = r.1), l.2 + r.2 + 1)
  | .lt a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 < r.1), l.2 + r.2 + 1)
  | .le a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 ≤ r.1), l.2 + r.2 + 1)
  | .select t a b =>
    let test := t.runWord hw x
    let l := a.runWord hw x
    let r := b.runWord hw x
    (if test.1.val = 0 then r.1 else l.1, test.2 + l.2 + r.2 + 1)

theorem Expr.runWord_spec {w : ℕ} (hw : 2 ≤ w) (x : Bool → Fin 5 → Word w) (e : Expr) :
    (e.runWord hw x).1.val = e.eval (fun b i ↦ (x b i).val) ∧ (e.runWord hw x).2 = e.steps := by
  induction e with
  | field | const => exact ⟨rfl, rfl⟩
  | eq a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.ext_iff, ha.1, hb.1, ha.2, hb.2, and_self]
  | lt a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.lt_def, ha.1, hb.1, ha.2, hb.2, and_self]
  | le a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.le_def, ha.1, hb.1, ha.2, hb.2, and_self]
  | select t a b ht ha hb =>
    simp only [runWord, eval, steps, ht.1, ht.2, ha.2, hb.2, and_true]
    split
    · exact hb.1
    · exact ha.1

end WordCompare

/-- Evaluation directly on the two received five-word tuples. -/
def compareWords {w : ℕ} (hw : 2 ≤ w) (l r : Fin 5 → Word w) : Bool × ℕ :=
  let output := WordCompare.program.runWord hw (fun side ↦ if side then r else l)
  (decide (output.1.val ≠ 0), output.2)

/-- The direct word computation gives exactly the abstract slot order and
cost, even on arbitrary tag values that the raw parser interprets as empty. -/
theorem compareWords_eq {w : ℕ} (hw : 2 ≤ w) (l r : Fin 5 → Word w) :
    compareWords hw l r = compareSlots (parsedSlot hw l) (parsedSlot hw r) := by
  have spec := WordCompare.program.runWord_spec hw (fun side ↦ if side then r else l)
  simp only [compareWords, spec.1, spec.2, compareSlots, WordCompare.slotWords_parse]
  change (decide (WordCompare.program.eval (WordCompare.inputs (fun i ↦ (l i).val)
    (fun i ↦ (r i).val)) ≠ 0), _) = _
  rw [WordCompare.program_normalize]

/-- Every valid record, including an initialization or empty record, can be
compared in the physical representation with the same result and step count. -/
theorem compareWords_encoded {w : ℕ} (hw : 2 ≤ w) (l r : Option (WordRecord w)) :
    compareWords hw ((recordFormat hw).words l) ((recordFormat hw).words r) =
      compareSlots ⟨l.map WordRecord.record⟩ ⟨r.map WordRecord.record⟩ := by
  simp [compareWords_eq, parsedSlot, Format.parse_words]

namespace WordCompare

/-- Lexicographic step on ordinary unsigned word values. -/
def lexBit (a b : ℕ) (tail : Bool) : Bool := if a = b then tail else decide (a < b)

private theorem lex_eval (x : Input) (a b tail : Expr) :
    decide ((lexStep a b tail).eval x ≠ 0) =
      lexBit (a.eval x) (b.eval x) (decide (tail.eval x ≠ 0)) := by
  by_cases he : a.eval x = b.eval x <;> by_cases hl : a.eval x < b.eval x <;>
    simp [lexStep, lexBit, Expr.eval, he, hl]

/-- The bit-level sorting comparator can compute each lexicographic step
as soon as it has classified the two unsigned word values. -/
theorem compareWords_lex {w : ℕ} (hw : 2 ≤ w) (a b : Fin 5 → Word w) :
    (compareWords hw a b).1 =
      if 0 < (b 0).val ∧ (b 0).val ≤ 3 then
        if 0 < (a 0).val ∧ (a 0).val ≤ 3 then
          lexBit (a 1).val (b 1).val (lexBit (if 1 < (a 0).val then 1 else 0)
            (if 1 < (b 0).val then 1 else 0) (lexBit (a 3).val (b 3).val
            (lexBit (a 4).val (b 4).val (lexBit (a 0).val (b 0).val (decide (a 2 ≤ b 2)))))) else false
      else true := by
  have spec := program.runWord_spec hw (fun side ↦ if side then b else a)
  simp only [compareWords, spec.1]
  let x : Input := inputs (fun i ↦ (a i).val) (fun i ↦ (b i).val)
  change decide (program.eval x ≠ 0) = _
  have ha : (occupied false).eval x = if 0 < (a 0).val ∧ (a 0).val ≤ 3 then 1 else 0 :=
    occupied_eval x false
  have hb : (occupied true).eval x = if 0 < (b 0).val ∧ (b 0).val ≤ 3 then 1 else 0 :=
    occupied_eval x true
  let body := compareField 1 (lexStep (probeFlag false) (probeFlag true)
    (compareField 3 (compareField 4 (compareField 0 (.le (.field false 2) (.field true 2))))))
  change decide ((if (occupied true).eval x = 0 then 1 else if (occupied false).eval x = 0 then 0
    else body.eval x) ≠ 0) = _
  rw [ha,hb]
  by_cases vb : 0 < (b 0).val ∧ (b 0).val ≤ 3
  · rw [ite_eq_left vb, ite_eq_right (by decide : (1:ℕ) ≠ 0), ite_eq_left vb]
    by_cases va : 0 < (a 0).val ∧ (a 0).val ≤ 3
    · rw [ite_eq_left va, ite_eq_right (by decide : (1:ℕ) ≠ 0), ite_eq_left va]
      dsimp only [body, compareField]
      erw [lex_eval, lex_eval, lex_eval, lex_eval, lex_eval]
      apply congrArg (fun bit ↦ lexBit (a 1).val (b 1).val (lexBit (if 1 < (a 0).val then 1 else 0)
        (if 1 < (b 0).val then 1 else 0) (lexBit (a 3).val (b 3).val (lexBit (a 4).val (b 4).val
        (lexBit (a 0).val (b 0).val bit)))))
      apply decide_eq_decide.mpr
      change (if (a 2).val ≤ (b 2).val then 1 else 0) ≠ 0 ↔ _
      by_cases hv : (a 2).val ≤ (b 2).val <;> simp [hv, show (a 2 ≤ b 2) ↔ _ from Fin.le_def]
    · rw [ite_eq_right va, ite_eq_left rfl, ite_eq_right va]
      rfl
  · rw [ite_eq_right vb, ite_eq_left rfl, ite_eq_right vb]
    rfl

end WordCompare
end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/Evaluator.lean
section

/-!
# Counting a monomial in a finite algebra

The evaluator of Section 8.2 processes base-`Q` digits most significant first
using the linear maps for Frobenius and multiplication by a label. Once a
basis of the coefficient algebra containing `1` is given, an index path
through their matrices contributes a product of entries in the slice field.
The final prime-field coordinate of this product determines the number of
accepting branches.

`finiteAlgebra_pathCount` proves equation (8.2) for these branches, and
`digitProgram_length_le` bounds the number of linear steps. The construction
of a slice and the algorithms for querying individual matrix entries are
separate parts of Theorem 8.1 and Appendix D.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator

section Digits

variable (K : Type*) [Field K] [Fintype K]
variable {A : Type*} [CommRing A] [Algebra K A] {t : ℕ}

/-- The linear steps for one digit position. The `i`th digit is `d i`. -/
def digitSteps (X : Fin t → A) (d : Fin t → ℕ) : List (A →ₗ[K] A) :=
  (FiniteField.frobeniusAlgHom K A).toLinearMap ::
    (List.finRange t).flatMap (fun i => List.replicate (d i) (LinearMap.mulLeft K (X i)))

/-- The linear program for the low `width` base-`#K` digits of every exponent.
The recursive call on the quotients processes the more significant digits first. -/
def digitProgram (X : Fin t → A) : ℕ → (Fin t → ℕ) → List (A →ₗ[K] A)
  | 0, _ => []
  | width + 1, e =>
    digitProgram X width (fun i => e i / Fintype.card K) ++
      digitSteps K X (fun i => e i % Fintype.card K)

omit [Fintype K] in
private lemma apply_repeated_label (x v : A) (d : ℕ) :
    (List.replicate d (LinearMap.mulLeft K x)).foldl (fun a M => M a) v = v * x ^ d := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, pow_succ]
    change x * v * x ^ d = v * (x ^ d * x)
    ac_rfl

omit [Fintype K] in
private lemma apply_label_digits (X : Fin t → A) (d : Fin t → ℕ) (s : List (Fin t)) (v : A) :
    (s.flatMap fun i => List.replicate (d i) (LinearMap.mulLeft K (X i))).foldl
      (fun a M => M a) v = v * (s.map fun i => X i ^ d i).prod := by
  induction s generalizing v with
  | nil => simp
  | cons i s ih =>
    rw [List.flatMap_cons, List.foldl_append, apply_repeated_label, ih]
    simp [mul_assoc]

/-- A single digit raises the previous accumulator to the field cardinality and
then multiplies by the label monomial of this digit. -/
theorem digitSteps_eval (X : Fin t → A) (d : Fin t → ℕ) (v : A) :
    (digitSteps K X d).foldl (fun a M => M a) v =
      v ^ Fintype.card K * ∏ i, X i ^ d i := by
  rw [digitSteps, List.foldl_cons, apply_label_digits, Fin.prod_univ_def]
  rfl

private lemma digitProgram_eval_of_lt (X : Fin t → A) (width : ℕ) (e : Fin t → ℕ)
    (h : ∀ i, e i < Fintype.card K ^ width) :
    (digitProgram K X width e).foldl (fun a M => M a) 1 = ∏ i, X i ^ e i := by
  induction width generalizing e with
  | zero =>
    have he : ∀ i, e i = 0 := fun i => Nat.lt_one_iff.mp (by simpa using h i)
    simp [digitProgram, he]
  | succ width ih =>
    have hdiv (i : Fin t) : e i / Fintype.card K < Fintype.card K ^ width :=
      (Nat.div_lt_iff_lt_mul Fintype.card_pos).mpr (by simpa [pow_succ] using h i)
    rw [digitProgram, List.foldl_append, ih _ hdiv, digitSteps_eval,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, ← pow_add, Nat.mul_comm (e i / Fintype.card K), Nat.div_add_mod]

/-- For exponents given by `width` input bits, `width` base-`#K` digits suffice.
Starting the linear program at the unit returns the entire label monomial. -/
theorem digitProgram_eval (X : Fin t → A) (width : ℕ) (e : Fin t → ℕ)
    (h : ∀ i, e i < 2 ^ width) :
    (digitProgram K X width e).foldl (fun a M => M a) 1 = ∏ i, X i ^ e i :=
  digitProgram_eval_of_lt K X width e fun i =>
    (h i).trans_le (Nat.pow_le_pow_left (Fintype.one_lt_card (α := K)) width)

/-- Number of linear steps, including the Frobenius step, for one digit. -/
theorem digitSteps_length (X : Fin t → A) (d : Fin t → ℕ) :
    (digitSteps K X d).length = 1 + ∑ i, d i := by
  simp [digitSteps, List.length_flatMap, Fin.sum_univ_def, Nat.add_comm]

/-- The linear program executes at most one Frobenius and `t * (#K - 1)` label
multiplications per input bit. -/
theorem digitProgram_length_le (X : Fin t → A) (width : ℕ) (e : Fin t → ℕ) :
    (digitProgram K X width e).length ≤ width * (1 + t * (Fintype.card K - 1)) := by
  induction width generalizing e with
  | zero => simp [digitProgram]
  | succ width ih =>
    have h (i : Fin t) : e i % Fintype.card K ≤ Fintype.card K - 1 := by
      have := Nat.mod_lt (e i) (Fintype.card_pos (α := K))
      omega
    have hsum : ∑ i, e i % Fintype.card K ≤ t * (Fintype.card K - 1) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [digitProgram, List.length_append, digitSteps_length, Nat.succ_mul]
    exact Nat.add_le_add (ih _) (Nat.add_le_add_left hsum 1)

end Digits

section Paths

/-- One index guess for each matrix factor, with a unique path when there are no factors. -/
def IndexPath (ι : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => ι × IndexPath ι n

instance {ι : Type*} [Fintype ι] (n : ℕ) : Fintype (IndexPath ι n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI : Fintype (IndexPath ι n) := ih
    exact inferInstanceAs (Fintype (ι × IndexPath ι n))

variable {ι k : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of entries along an index path. Ending at a different index contributes zero. -/
def pathWeight [Semiring k] :
    (ms : List (Matrix ι ι k)) → ι → ι → IndexPath ι ms.length → k
  | [], start, finish, _ => if start = finish then 1 else 0
  | m :: ms, start, finish, ⟨j, π⟩ => m start j * pathWeight ms j finish π

theorem sum_pathWeight [Semiring k] (ms : List (Matrix ι ι k)) (start finish : ι) :
    ∑ π, pathWeight ms start finish π = ms.prod start finish := by
  induction ms generalizing start with
  | nil =>
    change (∑ _ : PUnit, if start = finish then (1 : k) else 0) = (1 : Matrix ι ι k) start finish
    simp [Matrix.one_apply]
  | cons m ms ih =>
    change (∑ π : ι × IndexPath ι ms.length, m start π.1 * pathWeight ms π.1 finish π.2) =
      (m * ms.prod) start finish
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ih, Matrix.mul_apply]

variable {p : ℕ} [Fact p.Prime] [Field k] [Algebra (ZMod p) k]

/-- Distinguish all index paths and all admissible final choices, including paths of equal weight. -/
abbrev AcceptingBranches (coord : k →ₗ[ZMod p] ZMod p) (ms : List (Matrix ι ι k))
    (start finish : ι) :=
  (π : IndexPath ι ms.length) × Fin (coord (pathWeight ms start finish π)).val

/-- The integer path count, reduced modulo the prime, equals the prime-field coordinate of the
matrix product entry. The coordinate is applied once to the product of entries on each path. -/
theorem card_acceptingBranches_cast (coord : k →ₗ[ZMod p] ZMod p)
    (ms : List (Matrix ι ι k)) (start finish : ι) :
    (Fintype.card (AcceptingBranches coord ms start finish) : ZMod p) =
      coord (ms.prod start finish) := by
  rw [← sum_pathWeight ms start finish, map_sum]
  simp [AcceptingBranches, Fintype.card_sigma, Nat.cast_sum]
  rfl

end Paths

section Basis

variable {I K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable [Fintype I] [DecidableEq I]

/-- At a step from index `i` to `j`, read row `j`, column `i` of the
matrix of the linear map. Transposing puts these entries in path order. -/
noncomputable def transitionMatrices (b : Module.Basis I K A)
    (steps : List (A →ₗ[K] A)) : List (Matrix I I K) :=
  steps.map (fun f => (LinearMap.toMatrixAlgEquiv b f).transpose)

private theorem transition_product (b : Module.Basis I K A) (steps : List (A →ₗ[K] A)) :
    (transitionMatrices b steps).prod.transpose =
      LinearMap.toMatrixAlgEquiv b steps.reverse.prod := by
  induction steps with
  | nil => simp [transitionMatrices]
  | cons f fs ih =>
    simp only [transitionMatrices, List.map_cons, List.prod_cons, Matrix.transpose_mul,
      Matrix.transpose_transpose, List.reverse_cons, List.prod_append, List.prod_nil, mul_one,
      map_mul]
    rw [← ih]
    rfl

private theorem reverse_prod_apply (steps : List (A →ₗ[K] A)) (a : A) :
    steps.reverse.prod a = steps.foldl (fun v f => f v) a := by
  induction steps generalizing a with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.reverse_cons, List.prod_append, List.prod_singleton, List.foldl_cons,
      Module.End.mul_apply]
    exact ih (f a)

/-- The matrix product entry from the basis element `1` to itself gives its
coordinate after the chronological sequence of linear maps. -/
theorem transitionMatrices_unit_entry (b : Module.Basis I K A) (u : I) (hunit : b u = 1)
    (steps : List (A →ₗ[K] A)) :
    (transitionMatrices b steps).prod u u = b.coord u (steps.foldl (fun v f => f v) 1) := by
  have h := congrArg (fun M : Matrix I I K => M u u) (transition_product b steps)
  simpa only [Matrix.transpose_apply, LinearMap.toMatrixAlgEquiv_apply, hunit, reverse_prod_apply,
    Module.Basis.coord_apply] using h

variable {p : ℕ} [Fact p.Prime]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) K A]

/-- The first coordinate over the slice field, followed by a prime-field
coordinate. This is the functional of Theorem 8.1. -/
noncomputable def primeFunctional (b : Module.Basis I K A) (u : I) (coord : K →ₗ[ZMod p] ZMod p) :
    A →ₗ[ZMod p] ZMod p :=
  coord.comp ((b.coord u).restrictScalars (ZMod p))

omit [Fintype I] [DecidableEq I] in
theorem primeFunctional_one (b : Module.Basis I K A) (u : I) (hunit : b u = 1)
    (coord : K →ₗ[ZMod p] ZMod p) (hcoord : coord 1 = 1) :
    primeFunctional b u coord 1 = 1 := by
  simp [primeFunctional, ← hunit, Module.Basis.coord_apply, hcoord]

end Basis

/-- Equation (8.2). For every vector of exponents fitting in `width` bits,
the integer number of accepting branches reduces to the prime-field
functional of the entire monomial. -/
theorem finiteAlgebra_pathCount {p : ℕ} [Fact p.Prime] {K A I : Type*}
    [Field K] [Fintype K] [CommRing A] [Algebra K A]
    [Algebra (ZMod p) K] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) K A]
    [Fintype I] [DecidableEq I] (b : Module.Basis I K A) (u : I) (hunit : b u = 1)
    (coord : K →ₗ[ZMod p] ZMod p) {t : ℕ} (X : Fin t → A) (width : ℕ) (e : Fin t → ℕ)
    (hwidth : ∀ i, e i < 2 ^ width) :
    (Fintype.card (AcceptingBranches coord (transitionMatrices b (digitProgram K X width e)) u u) :
        ZMod p) = primeFunctional b u coord (∏ i, X i ^ e i) := by
  rw [card_acceptingBranches_cast, transitionMatrices_unit_entry b u hunit,
    digitProgram_eval _ _ _ _ hwidth]
  rfl

end Evaluator

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/EvaluatorMatrixStep.lean
section

/-!
# Streaming one matrix-index path of the finite algebra evaluator

A linear step chooses its next basis index once, reads that single matrix
entry, and multiplies the running weight. The routines before and after the
choice are deterministic. The count formula allows their costs to depend on
the index and passes the exact remaining fuel to the next matrix step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator

open RAMTape

variable {K P Q : Type*} [DecidableEq K] (bound dest : K)
    (prepare : Routine K P) (advance : Routine K Q)

/-- The first routine prepares the basis dimension. After the binary choice,
the second routine queries the chosen entry and updates both the current index
and the field product, keeping only the data for the next step. -/
def matrixStep : Routine K ((P ⊕ IndexChoice.Phase) ⊕ Q) :=
  (prepare.followedBy (IndexChoice.guessBelow bound dest)).followedBy advance

/-- Count a machine step, with arbitrary subsequent computation. The per-index
postprocessing times need only admit a common bound. -/
theorem matrixStep_count {w : ℕ} (hne : bound ≠ dest) (n : BurstRAM.Word w)
    {s ready : Stacks K} {prepTime : ℕ} (hp : prepare.Runs prepTime s ready)
    (hb : ready bound = BurstRAM.wordBits n) (next : Fin n.val → Stacks K)
    (ticks : Fin n.val → ℕ) (ha : ∀ i, advance.Runs (ticks i)
      (IndexChoice.written bound dest ready (BurstRAM.wordBits (Fin.castLE n.isLt.le i))) (next i))
    (c : ℕ → Stacks K → ℕ) (fuel : ℕ) (ht : ∀ i, ticks i ≤ fuel) :
    (matrixStep bound dest prepare advance).count c (fuel + (3*w + 2) + prepTime) s =
      ∑ i, c (fuel - ticks i) (next i) := by
  rw [matrixStep, Routine.count_followedBy, Routine.count_followedBy, hp.count_eq,
    IndexChoice.count_guessBelow_fin bound dest hne n ready hb]
  apply Finset.sum_congr rfl
  intro i _
  have h := (ha i).count_eq c (fuel - ticks i)
  rwa [Nat.sub_add_cancel (ht i)] at h

/-- A common step budget allows every branch to be charged its own actual
query time. The delays are independent of the choice of continuation. -/
theorem matrixStep_count_of_bound {w : ℕ} (hne : bound ≠ dest) (n : BurstRAM.Word w)
    {s ready : Stacks K} {prepTime : ℕ} (hp : prepare.Runs prepTime s ready)
    (hb : ready bound = BurstRAM.wordBits n) (next : Fin n.val → Stacks K)
    {stepBound : ℕ} (ha : ∀ i, ∃ t, prepTime + (3*w + 2) + t ≤ stepBound ∧
      advance.Runs t (IndexChoice.written bound dest ready
        (BurstRAM.wordBits (Fin.castLE n.isLt.le i))) (next i))
    (hprep : prepTime + (3*w + 2) ≤ stepBound) (fuel : ℕ) (hfuel : stepBound ≤ fuel) :
    ∃ delay : Fin n.val → ℕ, (∀ i, delay i ≤ stepBound) ∧ ∀ c,
      (matrixStep bound dest prepare advance).count c fuel s =
        ∑ i, c (fuel - delay i) (next i) := by
  choose ticks htime hrun using ha
  let first := prepTime + (3*w + 2)
  refine ⟨fun i ↦ first + ticks i, htime, fun c ↦ ?_⟩
  have hn : fuel - first + (3*w+2) + prepTime = fuel := by dsimp [first]; omega
  have hh := matrixStep_count bound dest prepare advance hne n hp hb next ticks hrun c (fuel - first)
    (fun i ↦ by have := htime i; dsimp [first]; omega)
  simpa only [hn, Nat.sub_sub] using hh

/-- Convert the running field product to its prime-field residue. A failed
endpoint test sets the bound to zero. A successful endpoint test uses the
residue word as the bound and each legal choice accepts immediately. -/
def residueBranches (finalize : Routine K P) : Routine K ((P ⊕ IndexChoice.Phase) ⊕ Unit) :=
  (finalize.followedBy (IndexChoice.guessBelow bound dest)).followedBy (Routine.halt true)

/-- For the terminating routine the ordinary integer leaf count equals the
encoded residue, at every clock that covers its two routines and final halt. -/
theorem residueBranches_count (finalize : Routine K P) {w : ℕ} (hne : bound ≠ dest)
    (n : BurstRAM.Word w) {s ready : Stacks K} {t : ℕ} (hp : finalize.Runs t s ready)
    (hb : ready bound = BurstRAM.wordBits n) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    (residueBranches bound dest finalize).count c (fuel+1 + (3*w+2) + t) s = n.val := by
  rw [residueBranches, Routine.count_followedBy, Routine.count_followedBy, hp.count_eq,
    IndexChoice.count_guessBelow_fin bound dest hne n ready hb]
  simp [Routine.count, Routine.countFrom, Routine.halt]

end Evaluator

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/EvaluatorInputBank.lean
section

/-!
# Loading evaluator advice and exponents from a binary input

Each fixed port receives a separate field. A zero tag ends the field and a one
tag precedes a payload bit. Sending payloads in reverse order puts the original
lists on their stacks with one push per bit. The parser's finite control is
fixed by the ordered port names, independently of field lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator.InputBank

open RAMTape

private def tagged : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagged bs

/-- A self-delimiting raw input field. -/
def fieldBits (bs : List Bool) : List Bool := tagged bs.reverse

private theorem length_tagged (bs : List Bool) : (tagged bs).length = 2*bs.length+1 := by
  induction bs <;> simp [tagged, *]
  omega

theorem length_fieldBits (bs : List Bool) : (fieldBits bs).length = 2*bs.length+1 := by
  simp [fieldBits, length_tagged]

private theorem tagged_pair (xs : List Bool) (i : Fin xs.length) :
    (tagged xs)[2*i.val]'(by rw [length_tagged]; omega) = true ∧
      (tagged xs)[2*i.val+1]'(by rw [length_tagged]; omega) = xs[i.val] := by
  induction xs with
  | nil => exact i.elim0
  | cons b bs ih =>
    cases i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      simp only [Fin.val_succ, Nat.mul_succ, tagged, List.getElem_cons_succ]
      exact ih j

private theorem tagged_end (xs : List Bool) :
    (tagged xs)[2*xs.length]'(by rw [length_tagged]; omega) = false := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simpa only [List.length_cons, Nat.mul_succ, tagged, List.getElem_cons_succ] using ih

theorem fieldBits_tag (xs : List Bool) (i : Fin xs.length) :
    (fieldBits xs)[2*i.val]'(by rw [length_fieldBits]; omega) = true :=
  (tagged_pair xs.reverse ⟨i.val, by simp⟩).1

theorem fieldBits_payload (xs : List Bool) (i : Fin xs.length) :
    (fieldBits xs)[2*i.val+1]'(by rw [length_fieldBits]; omega) = xs.reverse[i.val]'(by simp) :=
  (tagged_pair xs.reverse ⟨i.val, by simp⟩).2

theorem fieldBits_end (xs : List Bool) :
    (fieldBits xs)[2*xs.length]'(by rw [length_fieldBits]; omega) = false := by
  simpa only [fieldBits, List.length_reverse] using tagged_end xs.reverse

/-- Finite control for reading tagged input fields and pushing each payload bit onto its named
stack. -/
inductive Phase where
  | tag | bit | push (b : Bool) | reject
  deriving DecidableEq, Fintype

/-- Port `none` contains the raw input. All output ports have the form
`some k`, so reading a field never overwrites an unread input bit. -/
def readField {K : Type} (k : K) : Routine (Option K) Phase where
  entry := .tag
  code
    | .tag => .pop none fun b ↦ match b with
      | none => some .reject | some false => none | some true => some .bit
    | .bit => .pop none fun b ↦ some (b.elim .reject .push)
    | .push b => .push (some k) b (some .tag)
    | .reject => .halt false

/-- Place the raw stream on the input stack and a bank on the output stacks. -/
def frame {K : Type} (raw : List Bool) (bank : Stacks K) : Stacks (Option K)
  | none => raw
  | some k => bank k

variable {K : Type} [DecidableEq K]

private theorem put_raw (raw raw' : List Bool) (bank : Stacks K) :
    Function.update (frame raw bank) none raw' = frame raw' bank := by
  funext k
  cases k <;> simp [frame]

private theorem put_port (raw bs : List Bool) (bank : Stacks K) (k : K) :
    Function.update (frame raw bank) (some k) bs = frame raw (Function.update bank k bs) := by
  funext j
  cases j with
  | none => simp [frame]
  | some i => by_cases h : i = k <;> simp [frame, h]

private theorem read_tagged (k : K) (bits tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bits.length+1) (frame (tagged bits ++ tail) bank)
      (frame tail (Function.update bank k (bits.reverse ++ bank k))) := by
  induction bits generalizing bank with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, tagged, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons, put_raw]
    exact .nil ..
  | cons b bits ih =>
    rw [show 3*(b::bits).length+1 = ((3*bits.length+1)+1)+1+1 by simp; omega]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [tagged, List.cons_append, frame, List.head?_cons, List.tail_cons, put_raw]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, List.head?_cons, List.tail_cons, put_raw, Option.elim_some]
    apply StackRuns.cons (StackStep.push (code := (readField k).standalone) rfl)
    have h := ih (Function.update bank k (b::bank k))
    simp only [Function.update_self, Function.update_idem] at h
    simp only [frame, put_port, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h

/-- Reading one field consumes its terminator and leaves the next field at
the top of the input. It uses three instructions per bit and one for the tag. -/
theorem readField_runs (k : K) (bs tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bs.length+1) (frame (fieldBits bs ++ tail) bank)
      (frame tail (Function.update bank k (bs ++ bank k))) := by
  simpa [fieldBits] using read_tagged k bs.reverse tail bank

/-- The ordered fields are fixed when the input parser is compiled. -/
def reader : List K → FiniteRoutine (Option K)
  | [] => .ret
  | k :: ks => (FiniteRoutine.ofRoutine (readField k)).followedBy (reader ks)

/-- Raw binary serialization of the selected ports, in their specified order. -/
def rawInput (ks : List K) (data : Stacks K) : List Bool :=
  ks.flatMap (fun k ↦ fieldBits (data k))

private def load (data : Stacks K) : List K → Stacks K → Stacks K
  | [], bank => bank
  | k :: ks, bank => load data ks (Function.update bank k (data k ++ bank k))

private theorem reader_runs (ks : List K) (data bank : Stacks K) (tail : List Bool) :
    (reader ks).Runs ((ks.map (fun k ↦ 3*(data k).length+1)).sum+1)
      (frame (rawInput ks data ++ tail) bank) (frame tail (load data ks bank)) := by
  induction ks generalizing bank with
  | nil => exact Routine.runs_ret _
  | cons k ks ih =>
    have h := FiniteRoutine.Runs.followedBy (a := .ofRoutine (readField k))
      (readField_runs k (data k) (rawInput ks data ++ tail) bank) (ih _)
    simpa only [reader, rawInput, load, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.append_assoc, Nat.add_assoc] using h

private theorem load_apply (ks : List K) (data bank : Stacks K) (hks : ks.Nodup) (k : K) :
    load data ks bank k = if k ∈ ks then data k ++ bank k else bank k := by
  induction ks generalizing bank with
  | nil => simp [load]
  | cons j ks ih =>
    rw [load, ih _ hks.of_cons]
    by_cases he : k = j
    · subst k
      simp [hks.notMem]
    · simp [he]

/-- From the raw input alone, restore the complete named evaluator bank.
Advice fields and runtime exponent fields have independent data and lengths. -/
theorem load_input_runs (ks : List K) (hks : ks.Nodup) (hall : ∀ k, k ∈ ks) (data : Stacks K) :
    (reader ks).Runs ((ks.map (fun k ↦ 3*(data k).length+1)).sum+1)
      (frame (rawInput ks data) (fun _ ↦ [])) (frame [] data) := by
  have h : load data ks (fun _ ↦ []) = data := by
    funext k
    simp only [load_apply ks data _ hks k, hall k, ite_true, List.append_nil]
  simpa only [List.append_nil, h] using reader_runs ks data (fun _ ↦ []) []

/-- Initially empty scratch stacks need no fields in the raw stream. -/
theorem load_selected_runs (ks : List K) (hks : ks.Nodup) (data : Stacks K)
    (outside : ∀ k, k ∉ ks → data k = []) :
    (reader ks).Runs ((ks.map (fun k ↦ 3*(data k).length+1)).sum+1)
      (frame (rawInput ks data) (fun _ ↦ [])) (frame [] data) := by
  have h : load data ks (fun _ ↦ []) = data := by
    funext k
    rw [load_apply ks data _ hks k]
    by_cases hk : k ∈ ks <;> simp [hk, outside]
  simpa only [List.append_nil, h] using reader_runs ks data (fun _ ↦ []) []

omit [DecidableEq K] in
/-- Encoding the advice block and the exponent block separately concatenates
their raw streams; changing an exponent does not change any advice field. -/
theorem rawInput_append (advice exponents : List K) (data : Stacks K) :
    rawInput (advice ++ exponents) data = rawInput advice data ++ rawInput exponents data :=
  List.flatMap_append ..

end Evaluator.InputBank

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSuccessorTags.lean
section

/-!
# Scanning the small integer tags of a successor message

Status and record-kind words use the values zero through three. Scanning a
little-endian word, the control remembers its low two bits and tests whether
any higher bit is set. The same scan tests whether a padding or clamp word
is zero. It works on arbitrary lists, including empty and malformed words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorTags

open TapeWord

/-- Successor word classes for unsigned values zero through three and values at least four. -/
inductive Tag where
  | zero | one | two | three | large
  deriving DecidableEq

instance : Fintype Tag := derive_fintype% _

/-- The enumeration maps all values of at least four to its final constructor. -/

theorem Tag.ofNat_large {n : ℕ} (h : 4 ≤ n) : Tag.ofNat n = .large := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- States for remembering the low two bits and detecting set higher bits during a
little-endian tag scan. -/
inductive State where
  | first
  | second (low : Bool)
  | high (tag : Tag)
  | done (tag : Tag)
  deriving DecidableEq, Fintype

/-- The transition on one actual bit. -/
def advance : State → Bool → State
  | .first, b => .second b
  | .second low, b => .high (Tag.ofNat (low.toNat + 2 * b.toNat))
  | .high t, b => .high (if b then .large else t)
  | .done t, _ => .done t

/-- The tag when the source word has been exhausted. -/
def finish : State → Tag
  | .first => .zero
  | .second b => Tag.ofNat b.toNat
  | .high t | .done t => t

private theorem high_fold (xs : List Bool) (t : Tag) :
    finish (xs.foldl advance (.high t)) = if value xs = 0 then t else .large := by
  induction xs generalizing t with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [advance, ih, value]

/-- The width-independent scan classifies the full unsigned word. -/
theorem finish_fold (word : List Bool) :
    finish (word.foldl advance .first) = Tag.ofNat (value word) := by
  cases word with
  | nil => rfl
  | cons low rest =>
    cases rest with
    | nil => simp [advance, finish, value]
    | cons b xs =>
      simp only [List.foldl_cons, advance, high_fold, value]
      by_cases h : value xs = 0
      · simp [h]
      · rw [ite_eq_right h]
        exact (Tag.ofNat_large (by omega)).symm

/-- On the empty pop, return the classification in finite control. -/
def code {K : Type*} (src : K) : StackCode K State
  | .done _ => .halt true
  | q => .pop src fun bit => bit.elim (.done (finish q)) (advance q)

private def scanning : State → Prop
  | .done _ => False
  | _ => True

private theorem pop_eq {K : Type*} (src : K) (q : State) (hq : scanning q) :
    code src q = .pop src (fun bit => bit.elim (.done (finish q)) (advance q)) := by
  cases q <;> first | rfl | exact hq.elim

private theorem scan_runs {K : Type*} [DecidableEq K] (src : K) (base : Stacks K)
    (xs : List Bool) (q : State) (hq : scanning q) :
    StackRuns (code src) (xs.length + 1) q (Function.update base src xs)
      (.done (finish (xs.foldl advance q))) (Function.update base src []) := by
  induction xs generalizing q with
  | nil =>
    refine .cons (.pop (pop_eq src q hq)) ?_
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none,
      Function.update_idem]
    exact .nil ..
  | cons b xs ih =>
    refine .cons (.pop (pop_eq src q hq)) ?_
    simp only [Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem, List.foldl_cons]
    exact ih (advance q b) (by cases q <;> trivial)

/-- The designated stack is emptied in one pop per bit plus one empty pop. -/
theorem run {K : Type*} [DecidableEq K] (src : K) (s : Stacks K) :
    StackRuns (code src) ((s src).length + 1) .first s
      (.done (Tag.ofNat (value (s src)))) (Function.update s src []) := by
  simpa only [Function.update_eq_self, finish_fold] using
    scan_runs src s (s src) .first trivial

theorem word_run {K : Type*} [DecidableEq K] {w : ℕ} (src : K) (s : Stacks K)
    (a : BurstRAM.Word w) (h : s src = BurstRAM.wordBits a) :
    StackRuns (code src) (w + 1) .first s (.done (Tag.ofNat a.val)) (Function.update s src []) := by
  simpa only [h, BurstRAM.length_wordBits, value_wordBits] using run src s

end RAMTape.SuccessorTags

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeBoundaryField.lean
section

/-!
# Scanning one field of adjacent boundary records

A unary stack determines the field width. The control reads one pair of bits
per mark, saves the right bit, and moves the mark to a second stack. On reaching
the end of the width stack, it restores all marks for the next field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary.Field

/-- Ports for two field streams, the unary width and its temporary copy, and saved right-hand
bits. -/
inductive Port where
  | width | widthBack | left | right | saved
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Construct the field-scanner bank from the width, restoration, input, and saved-bit stacks. -/
def store (width widthBack left right saved : List Bool) : Stacks Port
  | .width => width
  | .widthBack => widthBack
  | .left => left
  | .right => right
  | .saved => saved

/-- Field-scanning control carrying a comparison accumulator through paired reads, bit saving,
and width restoration. -/
inductive State (F : Type*) where
  | tick (f : F)
  | readLeft (f : F)
  | readRight (f : F) (a : Bool)
  | save (f : F) (b : Bool)
  | mark (f : F)
  | rewindWidth (f : F)
  | restoreMark (f : F)
  | done (f : F)
  | reject
  deriving DecidableEq, Fintype

variable {F : Type*} (step : F → Bool → Bool → F)

/-- Consume one bit pair per width mark, apply the comparison update, save the right bit, and
restore the width for the next field. -/
def code : StackCode Port (State F)
  | .tick f => .pop .width fun x => x.elim (.rewindWidth f) fun _ => .readLeft f
  | .readLeft f => .pop .left fun x => x.elim .reject (.readRight f)
  | .readRight f a => .pop .right fun x => x.elim .reject fun b => .save (step f a b) b
  | .save f b => .push .saved b (.mark f)
  | .mark f => .push .widthBack true (.tick f)
  | .rewindWidth f => .pop .widthBack fun x => x.elim (.done f) fun _ => .restoreMark f
  | .restoreMark f => .push .width true (.rewindWidth f)
  | .done _ => .halt true
  | .reject => .halt false

/-- Apply the field comparison update to consecutive bit pairs until either list ends. -/
def fold : F → List Bool → List Bool → F
  | f, a :: xs, b :: ys => fold (step f a b) xs ys
  | f, _, _ => f

private theorem update_width (w v l r s u : List Bool) :
    Function.update (store w v l r s) .width u = store u v l r s := by
  funext p; cases p <;> rfl

private theorem update_back (w v l r s u : List Bool) :
    Function.update (store w v l r s) .widthBack u = store w u l r s := by
  funext p; cases p <;> rfl

private theorem update_left (w v l r s u : List Bool) :
    Function.update (store w v l r s) .left u = store w v u r s := by
  funext p; cases p <;> rfl

private theorem update_right (w v l r s u : List Bool) :
    Function.update (store w v l r s) .right u = store w v l u s := by
  funext p; cases p <;> rfl

private theorem update_saved (w v l r s u : List Bool) :
    Function.update (store w v l r s) .saved u = store w v l r u := by
  funext p; cases p <;> rfl

private theorem readPair (f : F) (a b : Bool) (w v l r s : List Bool) :
    StackRuns (code step) 5 (.tick f) (store (true :: w) v (a :: l) (b :: r) s)
      (.tick (step f a b)) (store w (true :: v) l r (b :: s)) := by
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_width]
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_left]
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_right]
  refine .cons (.push rfl) ?_
  simp only [store, update_saved]
  refine .cons (.push rfl) ?_
  simp only [store, update_back]
  exact .nil ..

private theorem collect (f : F) (xs ys l r s : List Bool) (n : ℕ)
    (h : xs.length = ys.length) :
    StackRuns (code step) (5 * xs.length + 1) (.tick f)
      (store (List.replicate xs.length true) (List.replicate n true) (xs ++ l) (ys ++ r) s)
      (.rewindWidth (fold step f xs ys))
      (store [] (List.replicate (xs.length + n) true) l r (ys.reverse ++ s)) := by
  induction xs generalizing f ys n s with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    simp only [List.length_nil, List.replicate_zero, List.nil_append, Nat.zero_add, Nat.mul_zero,
      List.reverse_nil, fold]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, List.tail_nil, Option.elim_none, update_width]
    exact .nil ..
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have h₁ := readPair step f a b (List.replicate xs.length true) (List.replicate n true)
        (xs ++ l) (ys ++ r) s
      have h₂ := ih (step f a b) ys (b :: s) (n+1) (Nat.succ.inj h)
      rw [List.replicate_succ (n := n)] at h₂
      simpa [List.replicate_succ, fold, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
        List.reverse_cons, List.append_assoc] using h₁.trans h₂

private theorem rewind (f : F) (n : ℕ) (w l r s : List Bool) :
    StackRuns (code step) (2 * n + 1) (.rewindWidth f) (store w (List.replicate n true) l r s)
      (.done f) (store (List.replicate n true ++ w) [] l r s) := by
  induction n generalizing w with
  | zero =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.replicate_zero, List.head?_nil, List.tail_nil, Option.elim_none, update_back,
      List.nil_append]
    exact .nil ..
  | succ n ih =>
    have hh : 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 := by omega
    rw [hh, List.replicate_succ]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_back]
    refine .cons (.push rfl) ?_
    simp only [store, update_width]
    have hr := ih (true :: w)
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ'] at hr
    exact hr

/-- A field of width `xs.length` takes five instructions per pair and two per
restored mark. The two additional pops detect the ends of the width stacks. -/
theorem runs (f : F) (xs ys leftTail rightTail saved : List Bool) (h : xs.length = ys.length) :
    StackRuns (code step) (7 * xs.length + 2) (.tick f)
      (store (List.replicate xs.length true) [] (xs ++ leftTail) (ys ++ rightTail) saved)
      (.done (fold step f xs ys))
      (store (List.replicate xs.length true) [] leftTail rightTail (ys.reverse ++ saved)) := by
  have h₁ := collect step f xs ys leftTail rightTail saved 0 h
  have h₂ := rewind step (fold step f xs ys) xs.length [] leftTail rightTail (ys.reverse ++ saved)
  simp only [List.replicate_zero, Nat.add_zero] at h₁
  simp only [List.append_nil] at h₂
  exact (show 5 * xs.length + 1 + (2 * xs.length + 1) = 7 * xs.length + 2 by omega) ▸ h₁.trans h₂

end RAMTape.Boundary.Field

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeISASemantics.lean
section

/-!
# Instruction dispatch and its typed exits

A local instruction updates the register or private-log bank before reporting
the next program counter. Binary choices and external reads and writes are
returned to the call controller. This separates their charging and bit choices
from the deterministic work of fetching and interpreting the instruction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

/-- Typed instruction exit carrying the next counter, a choice, an external access, a returned
state, or a halt decision. -/
inductive Callback (p r : ℕ) where
  | next (pc : Fin p)
  | choose (yes no : Fin p)
  | read (dst addr : Fin r) (next : Fin p)
  | write (addr src : Fin r) (next : Fin p)
  | returnState (src : Fin r)
  | accept
  | reject
  deriving DecidableEq, Fintype

variable {v w p r k : ℕ}

/-- Native continuation represented by the exit label and the resulting
architectural bank. The outer call controller handles the read answer and the
binary choice. -/
def Callback.action (cb : Callback p r) (c : LogConfig w p r) : CallAction w (LogConfig w p r) :=
  match cb with
  | .next j => .localStep {c with pc := j}
  | .choose yes no => .branch fun b => {c with pc := if b then yes else no}
  | .read dst addr j => .read (c.reg addr) fun x => {c with pc := j, reg := Function.update c.reg dst x}
  | .write addr src j => .write (c.reg addr) (c.reg src) {c with pc := j}
  | .returnState src => .finish (some (c.reg src))
  | .accept => .finish none
  | .reject => .reject

/-- The fields written by deterministic instruction preparation. The program
counter belongs to the finite control and is set by `Callback.action`. -/
def post (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) : LogConfig w p r :=
  match i with
  | .constant dst val _ => {c with reg := Function.update c.reg dst (Fin.ofNat _ val.val)}
  | .publicWord dst j _ => {c with reg := Function.update c.reg dst (pub j)}
  | .stateWord dst _ => {c with reg := Function.update c.reg dst c.persistent}
  | .copy dst src _ => {c with reg := Function.update c.reg dst (c.reg src)}
  | .binary op dst x y _ => {c with reg := Function.update c.reg dst (op.eval (c.reg x) (c.reg y))}
  | .loadPrivate dst addr _ => {c with reg := Function.update c.reg dst (WriteLog.memory c.writes (c.reg addr))}
  | .storePrivate addr src _ => {c with writes := (c.reg addr, c.reg src) :: c.writes}
  | _ => c

theorem post_writes (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    (post i pub c).writes = (i.resize w).nextLog c := by cases i <;> rfl

theorem post_writes_length_le (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    (post i pub c).writes.length ≤ c.writes.length + 1 := by
  rw [post_writes]
  exact Instr.nextLog_length_le ..

/-- Determine an instruction’s typed exit, using the supplied test bit to select the target of
a conditional jump. -/
def exitFor (i : Instr v p r k) (test : Bool) : Callback p r :=
  match i with
  | .constant _ _ j | .publicWord _ _ j | .stateWord _ j | .copy _ _ j | .binary _ _ _ _ j
  | .loadPrivate _ _ j | .storePrivate _ _ j => .next j
  | .jumpEq _ _ yes no | .jumpLt _ _ yes no => .next (if test then yes else no)
  | .choose yes no => .choose yes no
  | .readExternal dst addr j => .read dst addr j
  | .writeExternal addr src j => .write addr src j
  | .returnState src => .returnState src
  | .accept => .accept
  | .reject => .reject

/-- Only conditional jumps leave a single-bit test result for the dispatcher. -/
def jumpTest (i : Instr v p r k) (c : LogConfig w p r) : Option Bool :=
  match i with
  | .jumpEq x y _ _ => some (Comparison.Op.eq.eval (c.reg x) (c.reg y))
  | .jumpLt x y _ _ => some (Comparison.Op.lt.eval (c.reg x) (c.reg y))
  | _ => none

theorem callback_action (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    (exitFor i ((jumpTest i c).getD false)).action (post i pub c) = (i.resize w).runLogged pub c := by
  cases i <;> simp [jumpTest, exitFor, Callback.action, post, Instr.resize, Instr.runLogged,
    Instr.run, LogConfig.denote, Instr.nextLog, CallAction.mapState, Config.put, Config.store,
    Comparison.Op.eval] <;> rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ParseBatchRecordsValid
import OAI.Computability.VPVNP.RAMTapeISASemantics
import OAI.Computability.VPVNP.RAMTapeWordOperands
import OAI.Computability.VPVNP.RAMTapeWordSimple
import OAI.Computability.VPVNP.StructuredStackCall
import Mathlib.Tactic.FinCases
import OAI.Computability.VPVNP.StructuredStackCount
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group

-- OAI/Computability/BorderVNP/TeamTapeInputEmitWord.lean
section

/-! # Word staging for consecutive time-zero team records

The finite word scanner restores its source and overwrites its destination. Copy, increment,
fixed literals and a left shift with a specified low bit suffice to form the five words of
a read or write half and advance the current address. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape TapeWord

/-- The unread input, the running address, and the physical record buffer. -/
inductive Port where
  | bits | cursor | buffer (p : RecordBuffer.Port)
  deriving DecidableEq, Fintype

/-- A staging scan copies the cursor to a field, or advances it from the last address field. -/
inductive Move where
  | stage (j : Fin 5) | advance

/-- Source of the scan. -/
def Move.src : Move → Port
  | .stage _ => .cursor
  | .advance => .buffer (.field 1)

/-- Destination overwritten by the scan. -/
def Move.dst : Move → Port
  | .stage j => .buffer (.field j)
  | .advance => .cursor

private def ports (m : Move) : ScanPort → Port
  | .left => m.src
  | .right => .buffer .temp
  | .tmp => .buffer .output
  | .out => m.dst

private theorem ports_inj (m : Move) : Function.Injective (ports m) := by
  intro i j h
  cases m <;> cases i <;> cases j <;> simp_all [ports, Move.src, Move.dst]

/-- Word transformations in the two initialization records and the address counter. -/
inductive Op where
  | copy | literal (n : ℕ) | double (phase : Bool) | increment

/-- Numeric interpretation; taking the word residue implements fixed-width arithmetic. -/
def Op.eval (op : Op) (a : ℕ) : ℕ :=
  match op with
  | .copy => a
  | .literal n => n
  | .double p => 2*a+p.toNat
  | .increment => a+1

private def normal {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

private def scan {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A) (a : A) :=
  FiniteRoutine.ofStackCode (Operand.code step) (ports m) (.clear a) normal

private theorem scan_runs {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A)
    (a final : A) (s : Stacks Port) (z : List Bool) {t : ℕ}
    (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = [])
    (h : StackRuns (Operand.code step) t (.clear a) (scanStacks (s m.src) [] [] (s m.dst))
      (.done final) (scanStacks (s m.src) [] [] z)) :
    (scan m step a).Runs t s (Function.update s m.dst z) := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports_inj m) (normal := normal) rfl
    (exit := .done final) rfl (fun q hn => by cases q <;> first | rfl | contradiction) h
  · intro i; cases i <;> first | rfl | exact ht | exact ho
  · intro i
    cases m <;> cases i <;> simp [ports, Move.dst, Move.src, scanStacks, ht, ho]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk .out)) ..

private def delay (prev b : Bool) := (prev, b)
private def inc (carry b : Bool) := (b ^^ carry, b && carry)

private theorem delay_spec (p : Bool) (xs : List Bool) :
    (Operand.emitted delay p xs).1.length = xs.length ∧
    value (Operand.emitted delay p xs).1 + 2^xs.length * (Operand.emitted delay p xs).2.toNat =
      p.toNat + 2*value xs := by
  induction xs generalizing p with
  | nil => simp [Operand.emitted, value]
  | cons b xs ih =>
    obtain ⟨hl, hv⟩ := ih b
    simp only [Operand.emitted, delay, List.length_cons, hl, value, pow_succ]
    constructor
    · trivial
    · rw [show 2^xs.length*2*(Operand.emitted delay b xs).2.toNat =
          2*(2^xs.length*(Operand.emitted delay b xs).2.toNat) by ring]
      omega

private theorem inc_emitted (p : Bool) (xs : List Bool) :
    Operand.emitted inc p xs = UnaryWord.incScan p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih => simp [Operand.emitted, UnaryWord.incScan, inc, ih]

/-- Fixed named-stack word table. Its number of control states depends only on the operation. -/
def load (m : Move) : Op → FiniteRoutine Port
  | .copy => scan m Operand.copyBit ()
  | .literal n => scan m (Operand.literalBit n) (Fin.last n)
  | .double p => scan m delay p
  | .increment => scan m inc true

/-- The word scanner performs one pass in each direction and clears the old destination. -/
theorem load_runs {w : ℕ} (m : Move) (op : Op) (s : Stacks Port) (a : Word w)
    (hs : s m.src = wordBits a) (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = []) :
    (load m op).Runs ((s m.dst).length + 7*w+3) s
      (Function.update s m.dst (wordBits (Fin.ofNat (2^w) (op.eval a.val)))) := by
  let xs := wordBits a
  have len : xs.length = w := length_wordBits _
  cases op with
  | copy =>
    have ha : Fin.ofNat (2^w) a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [Op.eval, ha]
    apply scan_runs m _ _ () _ _ ht ho
    simpa only [hs, length_wordBits] using Operand.copy_run (wordBits a) (s m.dst)
  | literal n =>
    obtain ⟨z, hr⟩ := Operand.literal_run n a (s m.dst)
    apply scan_runs m _ _ z _ _ ht ho
    simpa only [hs, Op.eval] using hr
  | double p =>
    obtain ⟨hl, hv⟩ := delay_spec p xs
    let z := Operand.emitted delay p xs
    have hlo := value_lt z.1
    rw [show z.1.length = w from hl.trans len] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (2*a.val+p.toNat)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl.trans len)
      rw [value_wordBits, Fin.val_ofNat, Nat.add_comm]
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) hv
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, xs, length_wordBits, Op.eval, ← he] using Operand.run delay p xs (s m.dst)
  | increment =>
    let z := UnaryWord.incScan true xs
    have hl : z.1.length = w := (UnaryWord.incScan_length ..).trans len
    have hlo := value_lt z.1
    rw [hl] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (a.val+1)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl)
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) (UnaryWord.incScan_value true xs)
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits,
        Bool.toNat_true, Fin.val_ofNat] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, inc_emitted, xs, length_wordBits, Op.eval, ← he] using Operand.run inc true xs (s m.dst)

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeInputEmitRecord.lean
section

/-! # Building the two physical slots for a time-zero team input word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization
open BurstRAM (wordBits)

/-- Width-limited integer written as one tape word. -/
abbrev word (w a : ℕ) : Word w := Fin.ofNat (2^w) a

/-- Physical read or write half of the initialization of one input bit. -/
def half (w a : ℕ) (b phase : Bool) : WordRecord w :=
  ⟨if phase then .write else .read, word w a, word w (phase && b).toNat, 0,
    word w (2*a+phase.toNat)⟩

/-- The corresponding four-word probe, before expansion into two ordered slots. -/
def probe (w a : ℕ) (b : Bool) : TeamRecords.Record (Word w) :=
  ⟨a, 0, 0, word w b.toNat⟩

/-- Both serialized halves are the physical representation of the time-zero probe. -/
theorem halves_eq_wordPair (w a : ℕ) (b : Bool) (h : 2*a+1 < 2^w) :
    [half w a b false, half w a b true] = TeamTapeSorting.wordPair (probe w a b)
      (show TeamTapeSorting.ProbeFits (probe w a b) from ⟨h, Nat.two_pow_pos w⟩) := by
  simp only [TeamTapeSorting.wordPair, List.cons.injEq, and_true]
  constructor <;> apply WordRecord.record_injective <;>
    simp [WordRecord.ofRecord, WordRecord.record, half, word, probe, TeamRecords.inputRecord, TeamRecords.outputRecord,
      Nat.mod_eq_of_lt (show a < 2^w by omega),
      Nat.mod_eq_of_lt (show 2*a < 2^w by omega), Nat.mod_eq_of_lt h]

/-- The five field computations in their physical serialization order. -/
def fieldOp (phase b : Bool) : Fin 5 → Op :=
  ![.literal (if phase then 3 else 2), .copy, .literal (phase && b).toNat, .literal 0, .double phase]

private theorem field_value {w a : ℕ} (hw : 2 ≤ w) (ha : a < 2^w) (phase b : Bool) (j : Fin 5) :
    word w ((fieldOp phase b j).eval (word w a).val) =
      (recordFormat hw).words (some (half w a b phase)) j := by
  have small : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^w)) = _; simp [fieldOp, Op.eval, word, half,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show 2 < 2^w by omega),
      Nat.mod_eq_of_lt (show 3 < 2^w by omega), recordFormat] <;> rfl)

/-- Between emissions the cursor and unread bits remain in their own ports; staged words
are bounded in length, and the buffer contains precisely the indicated record prefix. -/
structure Ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool)
    (rs : List (WordRecord w)) (s : Stacks Port) : Prop where
  bits : s .bits = bs
  cursor : s .cursor = BurstRAM.wordBits (word w a)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ w

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

private theorem updateField (ready : Ready hw H a bs rs s) (j : Fin 5) (z : Word w) :
    Ready hw H a bs rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)) := by
  refine ⟨by simpa using ready.bits, by simpa using ready.cursor, ?_, ?_⟩
  · rcases ready.buffer with ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

private def stage (phase b : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load (.stage j) (fieldOp phase b j)).followedBy (stage phase b js)

private theorem stage_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w) (phase b : Bool)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*w+3)+1 ∧ (stage phase b js).Runs t s out ∧
      Ready hw H a bs rs out ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half w a b phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,by simp⟩
  | cons j js ih =>
    let z := (recordFormat hw).words (some (half w a b phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)
    have run := load_runs (.stage j) (fieldOp phase b j) s (word w a) ready.cursor
      ready.buffer.scratch ready.buffer.output
    simp only [Move.dst, field_value hw ha] at run
    obtain ⟨t,out,ht,hr,hs,hf⟩ := ih (s := mid) (updateField ready j z)
    refine ⟨_, out, ?_, run.followedBy hr, hs, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*w+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid,z]

/-- Stage a complete five-word slot, then append it to the physical reverse buffer. -/
def emitHalf (phase b : Bool) : FiniteRoutine Port :=
  (stage phase b (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

/-- Emission restores the address and consumes exactly one free slot. Field one keeps the
address available to the subsequent increment even after the final write. -/
theorem emitHalf_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w)
    (free : rs.length < 4*H) (phase b : Bool) :
    ∃ t out, t ≤ 65*w+28 ∧ (emitHalf phase b).Runs t s out ∧
      Ready hw H a bs (rs ++ [half w a b phase]) out ∧
      out (.buffer (.field 1)) = BurstRAM.wordBits (word w a) := by
  obtain ⟨t,mid,ht,hr,hm,hfields⟩ := stage_runs ready ha phase b (List.finRange 5)
  let r := half w a b phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k := installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*w+12) mid out := by
    exact RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ he => Port.buffer.inj he) em (fun _ => rfl) hu
      (fun _ hk => ho hk)
  refine ⟨_,out,?_,hr.followedBy he,?_,?_⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨(ho (by simp)).trans hm.bits, (ho (by simp)).trans hm.cursor, ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]
      exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j
  · rw [hu]
    simpa [small, RecordBuffer.emitted, r, recordFormat, half] using hf 1

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeInputEmit.lean
section

/-! # Emitting the team's time-zero input records

One finite named-stack table consumes a consecutive segment of arbitrary input bits. Each
bit contributes the read of a zero followed by the write of its value at the running global
address. The table preserves already buffered records and returns before the next processor
phase. Its deterministic execution bound is linear in the number of input bits times the
physical word width. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization

/-- All time-zero probes supplied by this input segment. -/
def probes (w : ℕ) : ℕ → List Bool → List (TeamRecords.Record (Word w))
  | _, [] => []
  | a, b :: bs => probe w a b :: probes w (a+1) bs

/-- Canonical read/write halves in the order emitted. -/
def records (w : ℕ) : ℕ → List Bool → List (WordRecord w)
  | _, [] => []
  | a, b :: bs => half w a b false :: half w a b true :: records w (a+1) bs

/-- Reading back the emitted words recovers exactly the expanded input-initialization
probes at successive addresses. -/
theorem records_decode {w a : ℕ} (bs : List Bool) (hf : 2*(a+bs.length) ≤ 2^w) :
    (records w a bs).map WordRecord.record = (probes w a bs).flatMap TeamRecords.pair := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hf
    have ha : 2*a+1 < 2^w := by omega
    have hp := TeamTapeSorting.wordPair_decode (probe w a b) ⟨ha, Nat.two_pow_pos w⟩
    rw [← halves_eq_wordPair w a b ha] at hp
    have rest := ih (a := a+1) (by omega)
    simpa only [records, probes, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append] using congrArg₂ (fun l r : List _ => l ++ r) hp rest

@[simp] theorem length_records (w a : ℕ) (bs : List Bool) :
    (records w a bs).length = 2*bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [records, List.length_cons, ih]; omega

private def step (b : Bool) : FiniteRoutine Port :=
  ((emitHalf false b).followedBy (emitHalf true b)).followedBy (load .advance .increment)

/-- Finite control independent of word width, starting address, and input length. -/
def program : FiniteRoutine Port := .ofRoutine
  (Routine.popLoop Port.bits (fun _ => true) (step false).body (step true).body)

/-- Time allowed for the two staged emissions, one increment, and one input pop per bit. -/
def budget (w count : ℕ) : ℕ := count*(138*w+60)+1

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

private theorem popReady {b : Bool} (ready : Ready hw H a (b :: bs) rs s) :
    Ready hw H a bs rs (Function.update s .bits bs) := by
  exact ⟨Function.update_self .., by simpa using ready.cursor, ready.buffer, ready.fields⟩

private theorem step_runs (ready : Ready hw H a bs rs s) (b : Bool)
    (ha : a < 2^w) (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 138*w+59 ∧ (step b).Runs t s out ∧
      Ready hw H (a+1) bs (rs ++ [half w a b false,half w a b true]) out := by
  obtain ⟨t₁,mid,h₁,r₁,m,_⟩ := emitHalf_runs ready ha (by omega) false b
  obtain ⟨t₂,next,h₂,r₂,n,hn⟩ := emitHalf_runs m ha (by simp; omega) true b
  have r₃ := load_runs .advance .increment next (word w a) hn n.buffer.scratch n.buffer.output
  rw [Move.dst, n.cursor, length_wordBits, Op.eval, show (word w a).val = a from Nat.mod_eq_of_lt ha] at r₃
  let out := Function.update next .cursor (BurstRAM.wordBits (word w (a+1)))
  have same : (rs ++ [half w a b false]) ++ [half w a b true] =
      rs ++ [half w a b false,half w a b true] := by simp
  rw [same] at n
  exact ⟨_,out,by omega,(r₁.followedBy r₂).followedBy r₃,
    ⟨by simpa [out] using n.bits, Function.update_self .., n.buffer, n.fields⟩⟩

/-- Starting with an arbitrary admitted prefix, the single table appends the two canonical
initialization halves for each input bit and returns its exact stopping cost. -/
theorem runs (ready : Ready hw H a bs rs s)
    (fits : 2*(a+bs.length) ≤ 2^w) (free : rs.length+2*bs.length ≤ 4*H) :
    ∃ t out, t ≤ budget w bs.length ∧ program.Runs t s out ∧
      Ready hw H (a+bs.length) [] (rs ++ records w a bs) out := by
  induction bs generalizing a rs s with
  | nil =>
    exact ⟨1,s,by simp [budget],Routine.Runs.popLoop_empty Port.bits (fun _ => true)
      (step false).body (step true).body ready.bits, by simpa [records] using ready⟩
  | cons b bs ih =>
    simp only [List.length_cons] at fits free
    obtain ⟨n,mid,hn,hr,hm⟩ := step_runs (popReady ready) b (by omega) (by omega)
    obtain ⟨m,out,ht,htail,hout⟩ := ih hm (by omega) (by simp; omega)
    refine ⟨1+n+m,out,?_,?_,?_⟩
    · unfold budget at ht ⊢
      rw [List.length_cons, Nat.succ_mul bs.length (138*w+60)]; omega
    · exact Routine.Runs.popLoop_continue Port.bits (fun _ => true) (step false).body (step true).body
        ready.bits rfl (by cases b <;> exact hr) htail
    · simpa only [records, List.length_cons, List.append_assoc, List.cons_append, List.nil_append,
        show a+1+bs.length = a+(bs.length+1) by omega] using hout

/-- The deterministic run consumes one path and stops on every bit stream, giving the
residual clock and the appended record buffer to the caller. -/
theorem spec (ready : Ready hw H a bs rs s) (fits : 2*(a+bs.length) ≤ 2^w)
    (free : rs.length+2*bs.length ≤ 4*H) (fuel : ℕ) (enough : budget w bs.length ≤ fuel) :
    ∃ t out, t ≤ budget w bs.length ∧ Ready hw H (a+bs.length) [] (rs ++ records w a bs) out ∧
      (∀ c, program.body.count c fuel s = c (fuel-t) out) ∧
      ∀ c, program.body.AllStops c fuel s ↔ c (fuel-t) out := by
  obtain ⟨t,out,ht,run,ho⟩ := runs ready fits free
  have he : fuel-t+t = fuel := by omega
  exact ⟨t,out,ht,ho,fun c => by simpa only [he] using run.count_eq c (fuel-t),
    fun c => by simpa only [he] using run.allStops_iff c (fuel-t)⟩

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeInputEmitChunks.lean
section

/-! # Reassembling time-zero records across processor input segments

The start address of a processor is the sum of preceding header lengths. Empty
headers contribute no records. Joining the separate read/write buffers in address order
therefore gives exactly the initialization prefix of the global chronological transcript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMSerialization

/-- A split in the bit stream gives a split between whole read/write pairs. -/
theorem records_append (w a : ℕ) (first second : List Bool) :
    records w a (first ++ second) =
      records w a first ++ records w (a+first.length) second := by
  induction first generalizing a with
  | nil => simp [records]
  | cons b bs ih =>
    simp only [List.cons_append, records, List.length_cons, ih]
    rw [show a+1+bs.length = a+(bs.length+1) by omega]

/-- Successive physical record segments, concatenated in processor order. -/
def chunkRecords (w : ℕ) : ℕ → List (List Bool) → List (WordRecord w)
  | _, [] => []
  | a, chunk :: rest => records w a chunk ++ chunkRecords w (a+chunk.length) rest

/-- The local buffers use the same absolute addresses as the unsplit global input. -/
theorem chunkRecords_eq (w a : ℕ) (chunks : List (List Bool)) :
    chunkRecords w a chunks = records w a chunks.flatten := by
  induction chunks generalizing a with
  | nil => rfl
  | cons _ _ ih => simp only [chunkRecords, List.flatten_cons, records_append, ih]

private theorem probes_ofFn (w a n : ℕ) (f : Fin n → Bool) :
    probes w a (List.ofFn f) = List.ofFn (fun i : Fin n => probe w (a+i.val) (f i)) := by
  induction n generalizing a with
  | zero => simp [probes]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [probes, Fin.val_zero, Nat.add_zero, Fin.val_succ, ih]
    apply congrArg (_ :: ·)
    apply congrArg List.ofFn
    funext i
    rw [show a+1+i.val = a+(i.val+1) by omega]

/-- Absolute start of row `i`, after all physically preceding header bits. -/
def rowStart {n : ℕ} (chunks : Fin n → List Bool) (i : Fin n) : ℕ :=
  ((List.ofFn chunks).take i.val).flatten.length

/-- Reassemble the fixed finite site banks using each row's explicit public start address. -/
theorem chunkRecords_ofFn (w a n : ℕ) (chunks : Fin n → List Bool) :
    chunkRecords w a (List.ofFn chunks) =
      (List.ofFn fun i => records w (a+rowStart chunks i) (chunks i)).flatten := by
  induction n generalizing a with
  | zero => simp [chunkRecords]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, chunkRecords, List.flatten_cons, ih]
    simp [rowStart, List.ofFn_succ, Nat.add_assoc]

/-- Memory on time-zero input words, extended by zero past the prescribed header. -/
def headerWord (w : ℕ) (bs : List Bool) (i : ℕ) : Word w :=
  word w (bs[i]?.getD false).toNat

/-- The four-word probes reconstructed from the local header bits are precisely the
records of the paper's time-zero initialization accesses from zero memory. -/
theorem probes_initialization (w : ℕ) (bs : List Bool) :
    probes w 0 bs = TeamRecords.transcript (fun _ => 0)
      (TeamRecords.initialization bs.length (headerWord w bs)) := by
  have h := TeamRecords.transcript_initialization bs.length (headerWord w bs) []
  simp only [List.append_nil, TeamRecords.transcript] at h
  have enumerated := probes_ofFn w 0 bs.length (fun i => bs[i.val])
  rw [List.ofFn_getElem] at enumerated
  rw [h, enumerated]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < bs.length := by simpa using hi
    simp [probe, headerWord, List.getElem?_eq_getElem hi']

/-- Joining independently emitted buffers gives the exact read/write expansion of the
global time-zero initialization. All later instructions may start from this same memory. -/
theorem chunkRecords_decode {w : ℕ} (chunks : List (List Bool))
    (fit : 2*chunks.flatten.length ≤ 2^w) :
    (chunkRecords w 0 chunks).map WordRecord.record =
      (TeamRecords.transcript (fun _ => 0) (TeamRecords.initialization chunks.flatten.length
        (headerWord w chunks.flatten))).flatMap TeamRecords.pair := by
  rw [chunkRecords_eq, records_decode _ (by simpa using fit), probes_initialization]

/-- Reading all processor rows in order yields the exact paired initialization records
from the single flattened input header. -/
theorem rows_decode {w n : ℕ} (chunks : Fin n → List Bool)
    (fit : 2*(List.ofFn chunks).flatten.length ≤ 2^w) :
    ((List.ofFn fun i => records w (rowStart chunks i) (chunks i)).flatten).map WordRecord.record =
      (TeamRecords.transcript (fun _ => 0) (TeamRecords.initialization (List.ofFn chunks).flatten.length
        (headerWord w (List.ofFn chunks).flatten))).flatMap TeamRecords.pair := by
  have eq := chunkRecords_ofFn w 0 n chunks
  simp only [Nat.zero_add] at eq
  rw [← eq]
  exact chunkRecords_decode _ fit

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingParallel.lean
section

/-!
# Parallel products of placed networks

The indexed disjoint union of networks contracts to their ordinary tensor
product on separate external ports. Its length is the sum of the lengths of
the constituents. Multiplication by a scalar changes only one local table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators
variable {D : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Disjoint union of the sites, cables and external slots of the factors. -/
def parallel (N : I → Network D P bits) : Network D (I × P) (fun ip => bits ip.2) where
  Site := Σ i, (N i).Site
  Edge := Σ i, (N i).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (N e.1).src e.2⟩
  dst e := ⟨e.1, (N e.1).dst e.2⟩
  width e := (N e.1).width e.2
  attach ip := ⟨ip.1, (N ip.1).attach ip.2⟩
  position v := (N v.1).position v.2
  in_ball v := (N v.1).in_ball v.2

/-- Each constituent reads its own tagged cables and ports in the union. -/
def parallelTables (N : I → Network D P bits) (T : ∀ i, (N i).Tables K) :
    (parallel N).Tables K := fun v a x =>
  T v.1 v.2 (fun e => a ⟨⟨v.1, e.val⟩, e.property.imp
    (congrArg (Sigma.mk v.1)) (congrArg (Sigma.mk v.1))⟩)
    (fun p => x ⟨(v.1, p.val), congrArg (Sigma.mk v.1) p.property⟩)

/-- Independent tensor contraction is multiplication on disjoint external slots. -/
theorem parallel_value (N : I → Network D P bits) (T : ∀ i, (N i).Tables K)
    (x : Ports (fun ip : I × P => bits ip.2)) :
    (parallel N).value (parallelTables N T) x = ∏ i, (N i).value (T i) (fun p => x (i,p)) := by
  classical
  let e : (parallel N).Assignment ≃ (∀ i, (N i).Assignment) := Equiv.piCurry fun i (b : (N i).Edge) => Fin ((N i).width b) → Bool
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro a
  apply Fintype.prod_sigma

/-- Length is additive under independent parallel use of the cables. -/
theorem parallel_cost (N : I → Network D P bits) : (parallel N).cost = ∑ i, (N i).cost :=
  Fintype.sum_sigma _

/-- Parallel factors retain the locations of their external slots. -/
theorem parallel_placedAt (N : I → Network D P bits) {p : P → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ i, (N i).PlacedAt p) : (parallel N).PlacedAt (fun ip => p ip.2) := fun ip =>
  hp ip.1 ip.2

/-- Put the scalar at one local site without changing any cable. -/
noncomputable def scaleTable (N : Network D P bits) (v : N.Site) (c : K) (T : N.Tables K) :
    N.Tables K := by
  classical
  exact fun u a x => (if u = v then c else 1) * T u a x

/-- Scaling a single local table multiplies the whole tensor by that scalar. -/
theorem value_scaleTable (N : Network D P bits) (v : N.Site) (c : K) (T : N.Tables K)
    (x : Ports bits) : N.value (N.scaleTable v c T) x = c * N.value T x := by
  classical
  simp only [value, read, scaleTable, Finset.prod_mul_distrib, Finset.mul_sum]
  simp

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenNetworkSew.lean
section

/-!
# Replacing subnetworks with arbitrary exterior factors

The cables between a subnetwork and its exterior become ordinary shared edges
when the two are sewn together. Every external index of the subnetwork is summed
once, even if several ports are attached at the same site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {I : Type} [Fintype I] {free : P → ℕ} {join : I → ℕ}

/-- Attach a network with ports `I` to the corresponding ports in an exterior
network. Every join gets its own shared cable, retaining both attachment sites. -/
def sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    Network D P free where
  Site := O.Site ⊕ G.Site
  Edge := I ⊕ (O.Edge ⊕ G.Edge)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun i => .inl (O.attach (.inr i))) <|
    Sum.elim (fun e => .inl (O.src e)) (fun e => .inr (G.src e))
  dst := Sum.elim (fun i => .inr (G.attach i)) <|
    Sum.elim (fun e => .inl (O.dst e)) (fun e => .inr (G.dst e))
  width := Sum.elim join (Sum.elim O.width G.width)
  attach p := .inl (O.attach (.inl p))
  position := Sum.elim O.position G.position
  in_ball := by rintro (v | v); exact O.in_ball v; exact G.in_ball v

/-- Combine the free indices of the exterior with the common joined indices. -/
def joinedPorts (x : Ports free) (s : Ports join) : Ports (Sum.elim free join)
  | .inl p => x p
  | .inr i => s i

variable {R : Type*} [CommSemiring R]

/-- Transport each local table to the sewn network by reading a joined port
from the shared cable at the appropriate endpoint. -/
def sewTables (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) : (O.sew G).Tables R := by
  intro v a x
  cases v with
  | inl v =>
    apply outer v
    · intro e
      exact a ⟨.inr (.inl e.val), e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    · rintro ⟨p | i, hp⟩
      · exact x ⟨p, congrArg Sum.inl hp⟩
      · exact a ⟨.inl i, Or.inl (congrArg Sum.inl hp)⟩
  | inr v =>
    apply inner v
    · intro e
      exact a ⟨.inr (.inr e.val), e.property.imp (congrArg Sum.inr) (congrArg Sum.inr)⟩
    · intro i
      exact a ⟨.inl i.val, Or.inr (congrArg Sum.inr i.property)⟩

private def assignSplit (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    (O.sew G).Assignment ≃ Ports join × (O.Assignment × G.Assignment) :=
  (Equiv.sumPiEquivProdPi _).trans <| Equiv.prodCongr (Equiv.refl _) (Equiv.sumPiEquivProdPi _)

/-- The contraction of the actual glued network factors into the two
subcontractions conditional on a single assignment to all joined ports. -/
theorem value_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ s : Ports join, O.value outer (joinedPorts x s) * G.value inner s := by
  classical
  let block := fun (z : Ports join × (O.Assignment × G.Assignment)) =>
    (∏ v, O.read outer z.2.1 (joinedPorts x z.1) v) * ∏ v, G.read inner z.2.2 z.1 v
  calc
    _ = ∑ z, block z := by
      apply Fintype.sum_equiv (assignSplit O G) _ _
      intro a
      change (∏ v : O.Site ⊕ G.Site, (O.sew G).read (O.sewTables G outer inner) a x v) = _
      refine (Fintype.prod_sum_type (fun v : O.Site ⊕ G.Site =>
        (O.sew G).read (O.sewTables G outer inner) a x v)).trans ?_
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        apply congrArg (outer v _)
        funext p
        rcases p with ⟨p | i, h⟩ <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      simp only [block, Network.value, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

/-- Substituting a finite sum of profile tensors under arbitrary external
connections is exact on every remaining free input. -/
theorem value_sew_sum {J : Type*} [Fintype J]
    (O : Network D (P ⊕ I) (Sum.elim free join)) (outer : O.Tables R)
    (G : Network D I join) (inner : G.Tables R)
    (profile : J → Network D I join) (table : ∀ j, (profile j).Tables R)
    (hid : ∀ s, G.value inner s = ∑ j, (profile j).value (table j) s)
    (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ j, (O.sew (profile j)).value (O.sewTables (profile j) outer (table j)) x := by
  classical
  simp only [value_sew, hid, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Cable cost is additive under attachment, including the widths and
distances of the hooks at the matching ports. -/
theorem cost_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    (O.sew G).cost = (∑ i, (join i : ℝ) *
      dist (O.position (O.attach (.inr i))) (G.position (G.attach i))) + (O.cost + G.cost) := by
  unfold Network.cost
  change (∑ e : I ⊕ (O.Edge ⊕ G.Edge), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenNetworkCut.lean
section

/-!
# Cutting charged cables and inserting profile networks

A selected cable gives two new slots, one at each of its old endpoint sites.
Imposing equality on the slots recovers the original contraction. Consequently
a sum that realizes the joint wire equality may be inserted even when the
selected cables previously carried selector bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- Each selected cable has one exposed source slot and one exposed destination slot. -/
abbrev CutPorts (S : Finset N.Edge) := ↥S ⊕ ↥S

/-- Both exposed slots have the original cable's full bit width. -/
abbrev cutWidths (S : Finset N.Edge) : N.CutPorts S → ℕ :=
  Sum.elim (fun e => N.width e.val) (fun e => N.width e.val)

/-- The exterior of the selected cables. It keeps every old site, other
cable, external port, and location. -/
noncomputable def cut (S : Finset N.Edge) :
    Network D (P ⊕ N.CutPorts S) (Sum.elim bits (N.cutWidths S)) where
  Site := N.Site
  Edge := {e : N.Edge // e ∉ S}
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.val
  dst e := N.dst e.val
  width e := N.width e.val
  attach := Sum.elim N.attach (Sum.elim (fun e => N.src e.val) (fun e => N.dst e.val))
  position := N.position
  in_ball := N.in_ball

variable {R : Type*} [CommSemiring R]

/-- The local tables in the exterior. At a loop, the old table reads one
index; the equality of the two new slots enforces their common value. -/
noncomputable def cutTables (S : Finset N.Edge) (table : N.Tables R) : (N.cut S).Tables R :=
  fun v a x => table v (fun e =>
    if h : e.val ∈ S then
      if hs : N.src e.val = v then x ⟨.inr (.inl ⟨e.val, h⟩), hs⟩
      else x ⟨.inr (.inr ⟨e.val, h⟩), e.property.resolve_left hs⟩
    else a ⟨⟨e.val, h⟩, e.property⟩) (fun p => x ⟨.inl p.val, p.property⟩)

/-- The joint equality tensor on the cut ends, including the empty cut. -/
noncomputable def cutEquality (S : Finset N.Edge) (s : Ports (N.cutWidths S)) : R :=
  if (fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e)) then 1 else 0

private def doubled (S : Finset N.Edge) (a : ∀ e : ↥S, Fin (N.width e.val) → Bool) :
    Ports (N.cutWidths S) := joinedPorts a a

private theorem sum_cutEquality (S : Finset N.Edge) (f : Ports (N.cutWidths S) → R) :
    (∑ s, f s * N.cutEquality S s) = ∑ a, f (N.doubled S a) := by
  let half := (e : ↥S) → Fin (N.width e.val) → Bool
  let split : Ports (N.cutWidths S) ≃ half × half :=
    Equiv.sumPiEquivProdPi (fun i : N.CutPorts S => Fin (N.cutWidths S i) → Bool)
  calc
    _ = ∑ q, f (split.symm q) * (if q.1 = q.2 then 1 else 0) :=
      Fintype.sum_equiv split _ _ fun s => by
        rw [split.symm_apply_apply]
        have hcond : ((fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e))) ↔
            (split s).1 = (split s).2 := Iff.rfl
        by_cases h : (split s).1 = (split s).2
        · simp only [cutEquality, ite_eq_left h, ite_eq_left (hcond.mpr h)]
        · simp only [cutEquality, ite_eq_right h, ite_eq_right (fun he => h (hcond.mp he))]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp
        apply congrArg f
        funext i
        cases i <;> rfl
      · intro b _ hne
        simp [Ne.symm hne]
      · simp

/-- Equality on all selected cable ends contracts to exactly one shared
assignment per cable in the original graph. -/
theorem value_cut (S : Finset N.Edge) (table : N.Tables R) (x : Ports bits) :
    N.value table x =
      ∑ s, (N.cut S).value (N.cutTables S table) (joinedPorts x s) * N.cutEquality S s := by
  rw [N.sum_cutEquality S]
  let split : N.Assignment ≃ (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment :=
    Equiv.piEquivPiSubtypeProd (fun e : N.Edge => e ∈ S) (fun e => Fin (N.width e) → Bool)
  let weight := fun (a : (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment) =>
    ∏ v, (N.cut S).read (N.cutTables S table) a.2 (joinedPorts x (N.doubled S a.1)) v
  calc
    _ = ∑ a, weight a := by
      unfold Network.value
      refine Fintype.sum_equiv split _ weight ?_
      intro a
      apply Finset.prod_congr rfl
      intro v _
      change table v _ _ = table v _ _
      congr 1
      funext e
      by_cases he : e.val ∈ S
      · by_cases hs : N.src e.val = v <;> simp [he, hs, joinedPorts, doubled, split] <;> rfl
      · simp [he, split]; rfl
    _ = _ := Fintype.sum_prod_type weight

/-- Replacing any finite set of cables of a finite pack by a joint profile
identity preserves its full tensor on every old external assignment. -/
theorem value_replace {J : Type*} [Fintype J] (S : Finset N.Edge) (table : N.Tables R)
    (profile : J → Network D (N.CutPorts S) (N.cutWidths S))
    (entry : ∀ j, (profile j).Tables R)
    (identity : ∀ s, N.cutEquality S s = ∑ j, (profile j).value (entry j) s)
    (x : Ports bits) :
    N.value table x = ∑ j, ((N.cut S).sew (profile j)).value
      ((N.cut S).sewTables (profile j) (N.cutTables S table) (entry j)) x := by
  rw [N.value_cut S table]
  simp only [identity, value_sew, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenNetworkHistory.lean
section

/-!
# Adaptive profile choices

An epoch may choose different charged cables, placements and profiles after
each previous choice. A path records public profiles, while the sums over
private wires stay inside the concrete networks at the leaves.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

/-- A placed pack with its local coefficient tables and specified free ports. -/
structure Pack (D : ℕ) (P : Type*) (bits : P → ℕ) (R : Type*) where
  /-- The sites, cables and attachments in this pack. -/
  layout : Network D P bits
  /-- Local factors read their incident indices. -/
  table : layout.Tables R

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R : Type*} [CommSemiring R]

/-- Tensor on the surviving external connections. -/
noncomputable def Pack.tensor (p : Pack D P bits R) := p.layout.value p.table

/-- Local data supplied by a grouped shortening at a particular pack. -/
structure Replacement (p : Pack D P bits R) where
  /-- Cables selected by public geometry and previous choices. -/
  cables : Finset p.layout.Edge
  /-- Number of joint profiles of the matched bundles. -/
  count : ℕ
  /-- Wiring of each profile between the retained endpoint slots. -/
  profile : Fin count → Network D (p.layout.CutPorts cables) (p.layout.cutWidths cables)
  /-- Local tables in the profile wiring, including selector constraints. -/
  entry : ∀ i, (profile i).Tables R
  /-- The grouped identity on all exposed strings before attaching exterior factors. -/
  joint : ∀ s, p.layout.cutEquality cables s = ∑ i, (profile i).value (entry i) s

/-- The pack obtained by actual cable removal and insertion of a profile network. -/
noncomputable def Replacement.branch {p : Pack D P bits R} (r : Replacement p)
    (i : Fin r.count) : Pack D P bits R where
  layout := (p.layout.cut r.cables).sew (r.profile i)
  table := (p.layout.cut r.cables).sewTables (r.profile i)
    (p.layout.cutTables r.cables p.table) (r.entry i)

/-- A replacement preserves the tensor as an ordinary finite sum. -/
theorem Replacement.sum_branches {p : Pack D P bits R} (r : Replacement p) (x : Ports bits) :
    p.tensor x = ∑ i, (r.branch i).tensor x :=
  p.layout.value_replace r.cables p.table r.profile r.entry r.joint x

/-- A finite tree of adaptive replacements, indexed by the current pack.
Each successor's wiring can depend on the complete profile path leading to it. -/
inductive History : Pack D P bits R → Type _ where
  /-- Stop with the current concrete network. -/
  | stop (p : Pack D P bits R) : History p
  /-- Apply an exact change of representation, such as splitting a cable into
  ordered intervals, without adding a choice to the public path. -/
  | refinePack {p q : Pack D P bits R} (eq : ∀ x, p.tensor x = q.tensor x)
      (next : History q) : History p
  /-- Perform a replacement and continue independently along every profile branch. -/
  | step {p : Pack D P bits R} (r : Replacement p)
      (next : ∀ i : Fin r.count, History (r.branch i)) : History p

/-- One output network per full profile path, retaining multiplicities. -/
noncomputable def History.outputs {p : Pack D P bits R} : History p → List (Pack D P bits R)
  | .stop q => [q]
  | .refinePack _ next => next.outputs
  | .step r next => (List.ofFn (fun i : Fin r.count => (next i).outputs)).flatten

/-- The tensor of a finite pack equals the ordinary sum of the tensors of
its output packs, even when the replacement at a successor cuts selector
cables introduced along its own profile path. -/
theorem History.sum_outputs {p : Pack D P bits R} (history : History p) (x : Ports bits) :
    p.tensor x = (history.outputs.map (fun q => q.tensor x)).sum := by
  induction history with
  | stop q => simp [outputs]
  | refinePack eq _ ih => exact (eq x).trans ih
  | step r next ih =>
    rw [r.sum_branches x]
    simp only [outputs, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => ih i

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedProfiles.lean
section

/-! # Adaptive epoch profiles and exterior contraction

Proposition 7.2 applies Lemma 6.1 to a tree of packs. A parent chooses profiles *after* its
children's profiles are known. The indexing below therefore keeps the dependent sum over those
choices. Its leaf count is the number of copies of the substituted network, and the final tensor
identity remains valid when its ports are attached to the original physical links and pins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing

/-- The actual free ports of a pack, retaining the copy number within each bottom bundle. -/
def PackPorts (P : Type) (b K : ℕ) : ℕ → Type
  | 0 => Fin b × P
  | t + 1 => Fin K × PackPorts P b K t

/-- Each copy retains the width of each of its original ports. -/
def packWidth {P : Type} (bits : P → ℕ) (b K : ℕ) : (t : ℕ) → PackPorts P b K t → ℕ
  | 0, p => bits p.2
  | t + 1, p => packWidth bits b K t p.2

instance {P : Type} [Fintype P] (b K : ℕ) (t : ℕ) : Fintype (PackPorts P b K t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype (Fin b × P))
  | succ t ih => exact inferInstanceAs (Fintype (Fin K × PackPorts P b K t))

/-- There are `b * K^t` original copies in the level-`t` pack. -/
theorem card_packPorts {P : Type} [Fintype P] (b K t : ℕ) :
    Fintype.card (PackPorts P b K t) = b * K^t * Fintype.card P := by
  induction t with
  | zero =>
    change Fintype.card (Fin b × P) = _
    rw [Fintype.card_prod, Fintype.card_fin, pow_zero, mul_one]
  | succ t ih =>
    change Fintype.card (Fin K × PackPorts P b K t) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ]; ring

/-- A network together with its actual local entries. -/
abbrev ValuedPack (R : Type*) (D : ℕ) {P : Type} (bits : P → ℕ) :=
  Shortening.Pack D P bits R

/-- Parallel composition of the networks, also combining their local tables. -/
def parallelPacks {R : Type*} {D K : ℕ} {P : Type} {bits : P → ℕ}
    (input : Fin K → ValuedPack R D bits) : ValuedPack R D (fun p : Fin K × P => bits p.2) :=
  ⟨Network.parallel (fun i => (input i).1), Network.parallelTables _ (fun i => (input i).2)⟩

/-- The original batch with every copy kept independent, prior to any shortening. -/
def unshortened {R : Type*} {D : ℕ} {P : Type} {bits : P → ℕ}
    (original : ValuedPack R D bits) (b K : ℕ) : (t : ℕ) → ValuedPack R D (packWidth bits b K t)
  | 0 => parallelPacks (fun _ : Fin b => original)
  | t+1 => parallelPacks (fun _ : Fin K => unshortened original b K t)

/-- Finite summands of a tensor identity, with separate indices retained for equal summands. -/
structure ProfileSum (A : Type*) where
  /-- A valid choice of all profiles producing this summand. -/
  Index : Type
  /-- Enumeration of the valid choices. -/
  finite : Fintype Index
  /-- Publicly selected network, including the boxes it retains. -/
  term : Index → A

attribute [instance] ProfileSum.finite

/-- Choose the children independently, then select a parent profile from the finite set for
those exact child packs. -/
def combineProfiles {A B : Type*} {K : ℕ} (input : Fin K → ProfileSum A)
    (epoch : (Fin K → A) → ProfileSum B) : ProfileSum B where
  Index := Σ c : ∀ i, (input i).Index, (epoch (fun i => (input i).term (c i))).Index
  finite := inferInstance
  term h := (epoch (fun i => (input i).term (h.1 i))).term h.2

/-- Build the dependent history index through every epoch, retaining the final pack at each leaf. -/
def packHistory {Pack : ℕ → Type*} {K : ℕ} (bottom : Pack 0)
    (epoch : ∀ t, (Fin K → Pack t) → ProfileSum (Pack (t + 1))) :
    (t : ℕ) → ProfileSum (Pack t)
  | 0 => ⟨PUnit, inferInstance, fun _ => bottom⟩
  | t+1 => combineProfiles (fun _ => packHistory bottom epoch t) (epoch t)

section Contraction

variable {R : Type*} [CommSemiring R] {P : Type} {bits : P → ℕ} {D b K : ℕ}
variable (original : ValuedPack R D bits)
variable (epoch : ∀ t, (Fin K → ValuedPack R D (packWidth bits b K t)) →
  ProfileSum (ValuedPack R D (packWidth bits b K (t+1))))

/-- Pointwise form of the one-epoch identity in Lemma 6.1. The profile enumeration can depend
on the public configuration of the child packs. -/
def ExactEpoch : Prop :=
  ∀ t input (x : Ports (packWidth bits b K (t+1))),
    (parallelPacks input).1.value (parallelPacks input).2 x =
      ∑ j, ((epoch t input).term j).1.value ((epoch t input).term j).2 x

/-- Index the actual outputs of a sequence of cable removals, insertions and grouped profile
replacements, retaining the original multiplicities. -/
noncomputable def replacementProfiles {p : ValuedPack R D bits} (H : Shortening.History p) :
    ProfileSum (ValuedPack R D bits) where
  Index := Fin H.outputs.length
  finite := inferInstance
  term := H.outputs.get

private theorem sumGet {A R : Type*} [AddCommMonoid R] (l : List A) (f : A → R) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
  have h := congrArg (fun xs : List A => (xs.map f).sum) (List.ofFn_get (l := l)).symm
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h

/-- A concrete cable-replacement history at every combined pack satisfies the one-epoch
identity, including cuts of previously introduced selector cables. -/
theorem exactEpoch_of_replacements
    (select : ∀ t (child : Fin K → ValuedPack R D (packWidth bits b K t)),
      Shortening.History (parallelPacks child)) :
    ExactEpoch (fun t child => replacementProfiles (select t child)) := by
  intro t child x
  let H := select t child
  change (parallelPacks child).tensor x = ∑ j : Fin H.outputs.length, (H.outputs.get j).tensor x
  exact (H.sum_outputs x).trans (sumGet H.outputs (fun q : ValuedPack R D (packWidth bits b K (t+1)) => q.tensor x))

/-- Summing over *valid adaptive profile histories* gives the original parallel tensor. -/
theorem value_packHistory (hid : ExactEpoch epoch) (t : ℕ) (x : Ports (packWidth bits b K t)) :
    let H := packHistory (unshortened original b K 0) epoch t
    (unshortened original b K t).1.value (unshortened original b K t).2 x =
      ∑ h, (H.term h).1.value (H.term h).2 x := by
  classical
  dsimp only
  induction t with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (unshortened original b K 0).1.value
      (unshortened original b K 0).2 x)).symm
  | succ t ih =>
    let H := packHistory (unshortened original b K 0) epoch t
    rw [show (unshortened original b K (t+1)).1.value (unshortened original b K (t+1)).2 x =
      ∏ i : Fin K, (unshortened original b K t).1.value (unshortened original b K t).2
        (fun p => x (i,p)) from Network.parallel_value (fun _ : Fin K => (unshortened original b K t).1)
          (fun _ : Fin K => (unshortened original b K t).2) x]
    trans ∏ i : Fin K, ∑ h : H.Index, (H.term h).1.value (H.term h).2 (fun p => x (i,p))
    · exact Finset.prod_congr rfl fun i _ => ih (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ h : Σ c : Fin K → H.Index, (epoch t (fun i => H.term (c i))).Index,
      ((epoch t (fun i => H.term (h.1 i))).term h.2).1.value
        ((epoch t (fun i => H.term (h.1 i))).term h.2).2 x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (H.term (c i)).1)
      (fun i => (H.term (c i)).2) x).symm.trans (hid t (fun i => H.term (c i)) x)

/-- The same sum identity holds after sewing on exterior links, pins or polynomial-valued
tables. Each exterior bit is summed only once. -/
theorem value_sew_packHistory [Fintype P] (hid : ExactEpoch epoch) (t : ℕ) {Q : Type*}
    {free : Q → ℕ} (outside : Network D (Q ⊕ PackPorts P b K t)
      (Sum.elim free (packWidth bits b K t))) (outer : outside.Tables R) (x : Ports free) :
    let source := unshortened original b K t
    let H := packHistory (unshortened original b K 0) epoch t
    (outside.sew source.1).value (outside.sewTables source.1 outer source.2) x =
      ∑ h, (outside.sew (H.term h).1).value (outside.sewTables (H.term h).1 outer (H.term h).2) x :=
  Network.value_sew_sum outside outer _ _ _ _ (value_packHistory original epoch hid t) x

end Contraction

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenNetworkIntervals.lean
section

/-!
# Splitting charged cables into consecutive intervals

A prefix cut introduces two cables with the same endpoints. The local tables
recover the old bit word in its original order. Such cuts can be iterated
before choosing the groups to match, without changing the tensor or the
charged length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (firstWidth : N.Edge → ℕ)

/-- Keep the prefix and suffix of each cable on separate parallel cables. -/
def intervals : Network D P bits where
  Site := N.Site
  Edge := N.Edge ⊕ N.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim N.src N.src
  dst := Sum.elim N.dst N.dst
  width := Sum.elim firstWidth fun e => N.width e - firstWidth e
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

private def splitBit {a n : ℕ} (h : a ≤ n) : Fin n ≃ Fin a ⊕ Fin (n-a) :=
  (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm

variable {R : Type*}

/-- The new local tables concatenate the two intervals in their original order. -/
def intervalTables (h : ∀ e, firstWidth e ≤ N.width e) (table : N.Tables R) :
    (N.intervals firstWidth).Tables R := fun v a x =>
  table v (fun e k => Sum.elim (a ⟨.inl e.val, e.property⟩) (a ⟨.inr e.val, e.property⟩)
    (splitBit (h e.val) k)) x

private def intervalEquiv (h : ∀ e, firstWidth e ≤ N.width e) :
    (N.intervals firstWidth).Assignment ≃ N.Assignment where
  toFun a e k := Sum.elim (a (.inl e)) (a (.inr e)) (splitBit (h e) k)
  invFun a := fun
    | .inl e, k => a e ((splitBit (h e)).symm (.inl k))
    | .inr e, k => a e ((splitBit (h e)).symm (.inr k))
  left_inv a := by funext e k; cases e <;> simp only [Equiv.apply_symm_apply] <;> rfl
  right_inv a := by
    funext e k
    let split := splitBit (h e)
    have atPart (i : Fin (firstWidth e) ⊕ Fin (N.width e - firstWidth e)) :
        Sum.elim (fun z => a e (split.symm (.inl z))) (fun z => a e (split.symm (.inr z))) i =
          a e (split.symm i) := by cases i <;> rfl
    exact (atPart (split k)).trans (congrArg (a e) (split.symm_apply_apply k))

/-- The two intervals describe exactly one original cable assignment. -/
theorem value_intervals [CommSemiring R] (h : ∀ e, firstWidth e ≤ N.width e)
    (table : N.Tables R) (x : Ports bits) :
    (N.intervals firstWidth).value (N.intervalTables firstWidth h table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.intervalEquiv firstWidth h) _ _ fun _ => rfl

/-- Splitting widths preserves their total width-weighted length. -/
theorem cost_intervals (h : ∀ e, firstWidth e ≤ N.width e) :
    (N.intervals firstWidth).cost = N.cost := by
  unfold cost
  dsimp (config := { instances := true }) only [intervals]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_sub (h e)]
  ring

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBounds.lean
section

/-! # Resource bounds along a selected profile history

At each node the recorded history chooses one of the actual outputs of Lemma 6.1 after its
`K` input histories have been fixed. The potential and the two local maxima are propagated over
these exact choices. The public work sums over the nodes of this selected tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset

variable {Pack : ℕ → Type*} {K : ℕ} (bottom : Pack 0)
    (epoch : ∀ t, (Fin K → Pack t) → ProfileSum (Pack (t + 1)))

/-- Induction over histories permits the next epoch to depend on all the previous profiles. -/
theorem history_induction (P : ∀ t, Pack t → Prop) (h0 : P 0 bottom)
    (hstep : ∀ t child, (∀ i, P t (child i)) → ∀ q, P (t+1) ((epoch t child).term q)) :
    ∀ t (q : (packHistory bottom epoch t).Index), P t ((packHistory bottom epoch t).term q) := by
  intro t
  induction t with
  | zero => exact fun _ => h0
  | succ t ih => exact fun q => hstep t _ (fun i => ih (q.1 i)) q.2

private def childMax {α : Type*} [LinearOrder α] (hK : 0 < K) (x : Fin K → α) : α :=
  univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ x

private theorem childMax_le {α : Type*} [LinearOrder α] (hK : 0 < K) (x : Fin K → α)
    {M : α} (h : ∀ i, x i ≤ M) : childMax hK x ≤ M :=
  sup'_le _ _ fun i _ => h i

/-- Per-tile descriptor and expanded-weight estimates through all selected epochs.
Apply the theorem separately to the two measures, retaining earlier local boxes in each. -/
theorem history_local_bound (hK : 0 < K) (M : ∀ t, Pack t → ℕ) (C : ℕ)
    (step : ∀ t child q, M (t+1) ((epoch t child).term q) + 1 ≤
      C * ((univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ (fun i => M t (child i))) + 1)) :
    ∀ t (q : (packHistory bottom epoch t).Index),
      M t ((packHistory bottom epoch t).term q) + 1 ≤ C ^ t * (M 0 bottom + 1) := by
  apply history_induction bottom epoch (fun t p => M t p + 1 ≤ C^t * (M 0 bottom + 1)) (by simp)
  intro t child hc q
  have hm' : childMax hK (fun i => M t (child i)) + 1 ≤ C^t * (M 0 bottom + 1) := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' ⟨⟨0, hK⟩, mem_univ _⟩ (fun i => M t (child i))
    rw [childMax, hi]
    exact hc i
  calc
    _ ≤ _ := step t child q
    _ ≤ C * (C^t * (M 0 bottom + 1)) := Nat.mul_le_mul_left C hm'
    _ = _ := by rw [pow_succ']; ring

/-- Normalizing (6.1) by the exact number of copies represented by each selected history
makes the largest input potential decay by a factor of two per epoch. -/
theorem history_potential_bound (hK : 0 < K) {b : ℕ} (hb : 0 < b)
    (I : ∀ t, Pack t → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (step : ∀ t child q, I (t+1) ((epoch t child).term q) / K ≤
      (univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ (fun i => I t (child i))) / 2 + A) :
    ∀ t (q : (packHistory bottom epoch t).Index),
      I t ((packHistory bottom epoch t).term q) / (b * (K : ℝ)^t) ≤
        (I 0 bottom / b) / 2 ^ t + 2 * A := by
  let f := fun (t : ℕ) => I 0 bottom / b / (2 : ℝ)^t + 2 * A
  let S := fun (t : ℕ) => (b : ℝ) * (K : ℝ)^t
  have hK' : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hS t : 1 ≤ S t := one_le_mul_of_one_le_of_one_le hb' (one_le_pow₀ hK')
  have hS0 t : 0 < S t := zero_lt_one.trans_le (hS t)
  have hK0 := zero_lt_one.trans_le hK'
  have hb0 := zero_lt_one.trans_le hb'
  suffices h : ∀ t (q : (packHistory bottom epoch t).Index),
      I t ((packHistory bottom epoch t).term q) ≤ f t * S t by
    exact fun t q => (div_le_iff₀ (hS0 t)).mpr (h t q)
  apply history_induction bottom epoch (fun t p => I t p ≤ f t * S t)
  · dsimp [f, S]
    simp only [pow_zero, div_one, mul_one]
    rw [add_mul, div_mul_cancel₀ _ hb0.ne']
    exact le_add_of_nonneg_right (by positivity)
  · intro t child hc q
    have hm := childMax_le hK (fun i => I t (child i)) hc
    have hraw : I (t+1) ((epoch t child).term q) ≤ (f t * S t / 2 + A) * K :=
      (div_le_iff₀ hK0).mp ((step t child q).trans (by change childMax hK _ / 2 + A ≤ _; linarith))
    calc
      _ ≤ _ := hraw
      _ ≤ (f t * S t / 2 + A * S t) * K := by
        gcongr; exact le_mul_of_one_le_right hA (hS t)
      _ = _ := by dsimp [f, S]; rw [pow_succ, pow_succ]; ring

/-- Public word operations performed by a single reconstruction, including every visited node. -/
def historyTicks (ticks : ∀ t, Pack t → ℕ) :
    (t : ℕ) → (packHistory bottom epoch t).Index → ℕ
  | 0, _ => ticks 0 bottom
  | t+1, q =>
    (∑ i, historyTicks ticks t (q.1 i)) + ticks (t+1) ((packHistory bottom epoch (t+1)).term q)

/-- With cost at most `M` per pack at every level, reconstruction of a single final history
takes at most `(T+1) K^T M` ticks. No work is charged for unused profile branches. -/
theorem historyTicks_le (hK : 0 < K) (ticks : ∀ t, Pack t → ℕ) (M T : ℕ)
    (hm : ∀ t ≤ T, ∀ q, ticks t ((packHistory bottom epoch t).term q) ≤ M)
    (q : (packHistory bottom epoch T).Index) :
    historyTicks bottom epoch ticks T q ≤ (T + 1) * K^T * M := by
  induction T with
  | zero =>
    change ticks 0 bottom ≤ _
    simpa using (show ticks 0 bottom ≤ M from hm 0 le_rfl q)
  | succ t ih =>
    have hchild (i : Fin K) := ih (fun j hj => hm j (by omega)) (q.1 i)
    have hsum : ∑ i : Fin K, historyTicks bottom epoch ticks t (q.1 i) ≤ K * ((t+1) * K^t * M) := by
      simpa using (sum_le_sum (s := univ) (fun i _ => hchild i))
    have hpos : 1 ≤ K ^ (t+1) := Nat.one_le_pow _ _ hK
    calc
      _ ≤ K * ((t+1) * K^t * M) + M := add_le_add hsum (hm _ le_rfl q)
      _ ≤ K * ((t+1) * K^t * M) + K^(t+1) * M := by
        gcongr; exact Nat.le_mul_of_pos_left M hpos
      _ = _ := by rw [pow_succ]; ring

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverHeckeCorrespondence.lean
section

/-!
# The Hecke correspondence on the frame quotient

Lemma 5.2 of the border lower-bound paper uses right cosets, written
`Γ ∖ G`. The branches at a representative `x` are indexed by the right
cosets of the intersection subgroup in `Γ`. Their **sum** descends
to the frame quotient. The branch indexed by the identity is left
translation by the particular element `z`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G : Type*} [Group G]

/-- The space of right cosets, with the subgroup acting on the left. -/
abbrev Cosets (Γ : Subgroup G) := Quotient (QuotientGroup.rightRel Γ)

/-- The right coset containing a representative. -/
abbrev coset (Γ : Subgroup G) (x : G) : Cosets Γ := Quotient.mk _ x

/-- The subgroup of `Γ` consisting of the elements conjugated back into `Γ` by `z`. -/
def intersection (Γ : Subgroup G) (z : G) : Subgroup Γ :=
  Γ.comap ((MulAut.conj z).toMonoidHom.comp Γ.subtype)

/-- Right multiplication acts on the right cosets by permutations. -/
def rightMul (Γ : Subgroup G) (y : G) : Cosets Γ ≃ Cosets Γ where
  toFun := Quotient.map (· * y) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  invFun := Quotient.map (· * y⁻¹) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  left_inv := by rintro ⟨x⟩; change coset _ (x * y * y⁻¹) = coset Γ x; simp
  right_inv := by rintro ⟨x⟩; change coset _ (x * y⁻¹ * y) = coset Γ x; simp

/-- The individual branches are independent of the representatives of their *indices*. -/
def branch (Γ : Subgroup G) (z x : G) : Cosets (intersection Γ z) → Cosets Γ :=
  Quotient.lift (fun a : Γ => coset Γ (z * a * x)) fun a b h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have hi := QuotientGroup.rightRel_apply.mp h
    change z * ((b : G) * (a : G)⁻¹) * z⁻¹ ∈ Γ at hi
    simpa [mul_assoc] using hi

/-- The identity-index branch recovers the action of `z`. -/
theorem branch_identity (Γ : Subgroup G) (z x : G) :
    branch Γ z x (coset (intersection Γ z) 1) = coset Γ (z * x) := by
  change coset Γ (z * 1 * x) = _
  rw [mul_one]

/-- Changing the frame representative permutes the branches. -/
theorem branch_translate (Γ : Subgroup G) (z x : G) (a : Γ)
    (i : Cosets (intersection Γ z)) :
    branch Γ z (a * x) i = branch Γ z x (rightMul (intersection Γ z) a i) := by
  rcases i with ⟨b⟩
  change coset Γ (z * b * (a * x)) = coset Γ (z * ((b * a : Γ) : G) * x)
  simp [mul_assoc]

/-- Any symmetric sum of branch values is invariant under changing the frame representative. -/
theorem sum_branches_translate {M : Type*} [AddCommMonoid M] (Γ : Subgroup G)
    (z x : G) [Fintype (Cosets (intersection Γ z))] (a : Γ) (f : Cosets Γ → M) :
    ∑ i, f (branch Γ z (a * x) i) = ∑ i, f (branch Γ z x i) := by
  simp_rw [branch_translate Γ z x a]
  exact Equiv.sum_comp (rightMul (intersection Γ z) a) (fun i => f (branch Γ z x i))

/-- The finite Hecke average on the actual quotient, with normalized weights. -/
noncomputable def average (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) : Cosets Γ → ℝ :=
  Quotient.lift (fun x => (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
    ∑ i, f (branch Γ z x i)) fun a b h => by
      congr 1
      let γ : Γ := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp h⟩
      have hγ : (γ : G) * a = b := by simp [γ]
      rw [← hγ]
      exact (sum_branches_translate Γ z a γ f).symm

/-- Evaluation of the descended average at a representative. -/
theorem average_coset (Γ : Subgroup G) (z x : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) :
    average Γ z f (coset Γ x) = (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
      ∑ i, f (branch Γ z x i) := rfl

end Hecke

end BorderVNP
end Computability
end OAI

end

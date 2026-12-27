-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.StructuredStackCall
import Mathlib.Tactic.DeriveFintype
import OAI.Computability.VPVNP.RAMSortBlockSlices
import OAI.Computability.VPVNP.StructuredStackClock
import OAI.Computability.VPVNP.RAMTapeWordSimple
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import OAI.Computability.VPVNP.RAMTapeCeilLogCost

-- OAI/Computability/VPVNP/RAMTapeMapWord.lean
section

/-!
# Emitting the bits of a record word without consuming its register

The buffer for the pre-sort probe records is accumulated in reverse bit
order. A fixed pop/push control copies each word's bits onto this buffer and
restores the source using one scratch stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.WordCopy

variable {K : Type} (tmpPort outPort : K)
open Routine

/-- Copy a single popped bit to the accumulating record buffer and save it
temporarily for restoration. -/
private def saveBit (f : Bool → Bool) (b : Bool) :=
  (Routine.push outPort (f b)).followedBy (Routine.push tmpPort b)

private def save (f : Bool → Bool) (src : K) :=
  Routine.popLoop src (fun _ => true) (saveBit tmpPort outPort f false) (saveBit tmpPort outPort f true)

private def restore (src : K) :=
  Routine.popLoop tmpPort (fun _ => true) (Routine.push src false) (Routine.push src true)

/-- Copy the source word to the reverse buffer bit by bit through the given Boolean map, then
restore the source from scratch. -/
def mapWord (f : Bool → Bool) (src : K) : FiniteRoutine K :=
  .ofRoutine ((save tmpPort outPort f src).followedBy (restore tmpPort src))

variable [DecidableEq K] {src : K}

private def frame (src : K) (s : Stacks K) (x tmp buf : List Bool) : Stacks K :=
  fun j => if j = src then x else if j = tmpPort then tmp else if j = outPort then buf else s j

private theorem frame_eq (src : K) (s : Stacks K) :
    frame tmpPort outPort src s (s src) (s tmpPort) (s outPort) = s := by
  funext j
  simp only [frame]
  split_ifs <;> subst_vars <;> rfl

private theorem set_src (s : Stacks K) (x tmp buf x' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) src x' = frame tmpPort outPort src s x' tmp buf := by
  funext j
  by_cases h : j=src <;> simp [frame, h]

private theorem set_tmp (h : src ≠ tmpPort) (s : Stacks K) (x tmp buf tmp' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) tmpPort tmp' = frame tmpPort outPort src s x tmp' buf := by
  funext j
  by_cases h₁ : j=tmpPort <;> simp [frame, h₁, Ne.symm h]

private theorem set_buf (h : src ≠ outPort) (hd : tmpPort ≠ outPort) (s : Stacks K) (x tmp buf buf' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) outPort buf' = frame tmpPort outPort src s x tmp buf' := by
  funext j
  by_cases h₁ : j=outPort <;> simp [frame, h₁, Ne.symm h, Ne.symm hd]

private theorem saveBit_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) (b : Bool) :
    (saveBit tmpPort outPort f b).Runs 2 (frame tmpPort outPort src s x tmp buf) (frame tmpPort outPort src s x (b::tmp) (f b::buf)) := by
  have hb := runs_push outPort (f b) (frame tmpPort outPort src s x tmp buf)
  have ht := runs_push tmpPort b (frame tmpPort outPort src s x tmp (f b::buf))
  simp only [set_buf _ _ h₂ h₃, set_tmp _ _ h₁, frame, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃,
    ↓reduceIte] at hb ht
  exact hb.followedBy ht

private theorem save_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) :
    (save tmpPort outPort f src).Runs (3*x.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s [] (x.reverse++tmp) ((x.map f).reverse++buf)) := by
  induction x generalizing tmp buf with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame]
  | cons b xs ih =>
    have head : frame tmpPort outPort src s (b::xs) tmp buf src = b::xs := by simp [frame]
    have hbody := saveBit_runs tmpPort outPort f h₁ h₂ h₃ s xs tmp buf b
    have tail := ih (b::tmp) (f b::buf)
    have H := Runs.popLoop_continue src (fun _ => true) (saveBit tmpPort outPort f false) (saveBit tmpPort outPort f true) head rfl
      (by rw [set_src]; cases b <;> exact hbody) tail
    simpa [save, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

private theorem restore_runs (h₁ : src ≠ tmpPort) (s : Stacks K) (x tmp buf : List Bool) :
    (restore tmpPort src).Runs (2*tmp.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s (tmp.reverse++x) [] buf) := by
  induction tmp generalizing x with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame, Ne.symm h₁]
  | cons b tmp ih =>
    have head : frame tmpPort outPort src s x (b::tmp) buf tmpPort = b::tmp := by simp [frame, Ne.symm h₁]
    have hbody := runs_push src b (frame tmpPort outPort src s x tmp buf)
    rw [set_src] at hbody
    have H := Runs.popLoop_continue tmpPort (fun _ => true) (Routine.push src false)
      (Routine.push src true) head rfl (by
        rw [set_tmp _ _ h₁]
        cases b <;> simpa [frame] using hbody) (ih (b::x))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

/-- Five primitive instructions per source bit and the two empty-stack tests. -/
theorem mapWord_run (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort) (s : Stacks K)
    (ht : s tmpPort = []) :
    (mapWord tmpPort outPort f src).Runs (5*(s src).length+2) s
      (Function.update s outPort (((s src).map f).reverse ++ s outPort)) := by
  let x := s src
  let b := s outPort
  have ha := save_runs tmpPort outPort f h₁ h₂ h₃ s x [] b
  have hr := restore_runs tmpPort outPort h₁ s [] x.reverse ((x.map f).reverse ++ b)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at ha hr
  have H := ha.followedBy hr
  have hi := frame_eq tmpPort outPort src s
  rw [ht] at hi
  have ho := set_buf tmpPort outPort (src := src) h₂ h₃ s x [] b ((x.map f).reverse ++ b)
  rw [hi] at ho
  rw [hi, ← ho] at H
  rw [show 3*x.length+1+(2*x.length+1) = 5*x.length+2 by omega] at H
  exact H

/-- Prepare a zero word from the preserved width template, using one empty
scratch stack. Every input bit contributes one output zero. -/
theorem zero_template (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (hs : s tmpPort = []) (ho : s outPort = []) :
    (mapWord tmpPort outPort (fun _ => false) src).Runs (5*(s src).length+2) s
      (Function.update s outPort (List.replicate (s src).length false)) := by
  simpa [ho, List.map_const'] using mapWord_run tmpPort outPort (fun _ => false) h₁ h₂ h₃ s hs

end RAMTape.WordCopy

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeRecordWord.lean
section

/-!
# Record buffer word registers

The pre-sort probe records are accumulated in reverse bit order. Copying a
staged word into the buffer restores the source using one scratch stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

/-- The five staged word fields, temporary copy stack, reverse buffer, free-slot counter,
zeros, and output of the record emitter. -/
inductive Port
  | field (i : Fin 5)
  | temp | reverseBuffer | remaining | zeros | output
  deriving DecidableEq, Fintype

/-- Copy one staged word into the reverse record buffer, restoring the source word afterward. -/
def appendWord (src : Port) : FiniteRoutine Port :=
  WordCopy.mapWord .temp .reverseBuffer id src

theorem appendWord_run {src : Port} (h₁ : src ≠ .temp) (h₂ : src ≠ .reverseBuffer)
    (s : Stacks Port) (ht : s .temp = []) :
    (appendWord src).Runs (5*(s src).length+2) s
      (Function.update s .reverseBuffer ((s src).reverse ++ s .reverseBuffer)) := by
  simpa [appendWord] using WordCopy.mapWord_run .temp .reverseBuffer id h₁ h₂ (by decide) s ht

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeRecordClose.lean
section

/-!
# Completing the serialized pre-sort block

Each unused record slot contributes five all-zero words. The remaining-slot
counter controls padding independently of the values in the accumulated
records. The last pass reverses the whole buffer once to expose records and
their word bits in the order consumed by the first sorting layer.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open Routine

private def zeros : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (appendWord .zeros).followedBy (zeros k)

/-- Append one zero record for each unary mark left after probe emission. -/
def pad : FiniteRoutine Port := .ofRoutine
  (popLoop Port.remaining (fun _ => true) (halt false) (zeros 5).body)

/-- Pop the completed reverse buffer onto the output stack. -/
def reverse : FiniteRoutine Port := .ofRoutine
  (popLoop Port.reverseBuffer (fun _ => true) (push Port.output false) (push Port.output true))

/-- Pad every unused slot with a zero record, then reverse the buffer to obtain the sorting
input in record order. -/
def close : FiniteRoutine Port := pad.followedBy reverse

private def cells (s : Stacks Port) (remaining : ℕ) (buf out : List Bool) : Stacks Port
  | .remaining => List.replicate remaining true
  | .reverseBuffer => buf
  | .output => out
  | j => s j

private theorem set_remaining (s : Stacks Port) (k k' : ℕ) (buf out : List Bool) :
    Function.update (cells s k buf out) .remaining (List.replicate k' true) = cells s k' buf out := by
  funext i; cases i <;> simp [cells]

private theorem set_buffer (s : Stacks Port) (k : ℕ) (buf out b : List Bool) :
    Function.update (cells s k buf out) .reverseBuffer b = cells s k b out := by
  funext i; cases i <;> simp [cells]

private theorem set_output (s : Stacks Port) (k : ℕ) (buf out o : List Bool) :
    Function.update (cells s k buf out) .output o = cells s k buf o := by
  funext i; cases i <;> simp [cells]

private theorem zeros_run (s : Stacks Port) {w : ℕ} (ht : s .temp = []) (hz : s .zeros = List.replicate w false)
    (t k : ℕ) (buf out : List Bool) :
    (zeros t).Runs (t*(5*w+2)+1) (cells s k buf out)
      (cells s k (List.replicate (t*w) false ++ buf) out) := by
  induction t generalizing buf with
  | zero => simpa [zeros, FiniteRoutine.ret, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] using runs_ret (cells s k buf out)
  | succ t ih =>
    have h := appendWord_run (src := .zeros) (by decide) (by decide) (cells s k buf out) ht
    change (appendWord .zeros).Runs (5*(s .zeros).length+2) _ (Function.update _ _ ((s .zeros).reverse ++ buf)) at h
    rw [hz, List.reverse_replicate, List.length_replicate, set_buffer] at h
    have H := h.followedBy (ih (List.replicate w false ++ buf))
    rw [show 5*w+2+(t*(5*w+2)+1) = (t+1)*(5*w+2)+1 by ring] at H
    simpa only [zeros, Nat.succ_mul, List.replicate_add, List.append_assoc] using H

private theorem pad_run (s : Stacks Port) {w : ℕ} (ht : s .temp = []) (hz : s .zeros = List.replicate w false)
    (k : ℕ) (buf out : List Bool) :
    pad.Runs (k*(25*w+12)+1) (cells s k buf out)
      (cells s 0 (List.replicate (k*(5*w)) false ++ buf) out) := by
  induction k generalizing buf with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append]
    exact Runs.popLoop_empty Port.remaining (fun _ => true) (halt false) (zeros 5).body (s := cells s 0 buf out) rfl
  | succ k ih =>
    have head : cells s (k+1) buf out .remaining = true :: List.replicate k true := List.replicate_succ
    have hb := zeros_run s ht hz 5 k buf out
    have H := Runs.popLoop_true_continue Port.remaining (fun _ => true) (halt false) (zeros 5).body head rfl
      (by rw [set_remaining]; exact hb) (ih (List.replicate (5*w) false ++ buf))
    rw [show 1+(5*(5*w+2)+1)+(k*(25*w+12)+1) = (k+1)*(25*w+12)+1 by ring] at H
    simpa only [pad, FiniteRoutine.ofRoutine, Nat.succ_mul, List.replicate_add, List.append_assoc] using H

private theorem reverse_run (s : Stacks Port) (k : ℕ) (buf out : List Bool) :
    reverse.Runs (2*buf.length+1) (cells s k buf out) (cells s k [] (buf.reverse++out)) := by
  induction buf generalizing out with
  | nil => exact Runs.popLoop_empty Port.reverseBuffer (fun _ => true) (push Port.output false) (push Port.output true) (s := cells s k [] out) rfl
  | cons b xs ih =>
    have head : cells s k (b::xs) out .reverseBuffer = b::xs := rfl
    have hb := runs_push Port.output b (cells s k xs out)
    change (push Port.output b).Runs 1 _ (Function.update _ .output (b::out)) at hb
    rw [set_output] at hb
    have H := Runs.popLoop_continue Port.reverseBuffer (fun _ => true) (push Port.output false) (push Port.output true)
      head rfl (by rw [set_buffer]; cases b <;> exact hb) (ih (b::out))
    rw [show 1+1+(2*xs.length+1) = 2*(xs.length+1)+1 by omega] at H
    simpa only [reverse, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.length_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append] using H

/-- Closing adds the exact prescribed suffix of zero bits. It clears the
slot counter and reverse buffer, and preserves the five field registers,
the zero template, and the empty scratch stack. -/
theorem close_run (s : Stacks Port) (w k : ℕ) (buf : List Bool) (ht : s .temp = [])
    (hz : s .zeros = List.replicate w false) (hk : s .remaining = List.replicate k true)
    (hb : s .reverseBuffer = buf.reverse) (ho : s .output = []) :
    close.Runs (k*(25*w+12)+1 + (2*(buf.length+k*(5*w))+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (buf ++ List.replicate (k*(5*w)) false)) := by
  have h₁ := pad_run s ht hz k buf.reverse []
  have h₂ := reverse_run s 0 (List.replicate (k*(5*w)) false ++ buf.reverse) []
  have h := h₁.followedBy h₂
  have hi : cells s k buf.reverse [] = s := by funext j; cases j <;> simp [cells, hk, hb, ho]
  have hout (x : List Bool) : cells s 0 [] x =
      Function.update (Function.update (Function.update s .remaining []) .reverseBuffer []) .output x := by
    funext j; cases j <;> simp [cells]
  rw [hi, hout] at h
  simpa only [close, List.length_append, List.length_replicate, List.length_reverse, List.reverse_append,
    List.reverse_replicate, List.reverse_reverse, List.append_nil, Nat.add_comm (k*(5*w))] using h


open RAMSerialization

/-- The same byte sequence emitted by consecutive `appendRecord` calls. -/
def serialized {w : ℕ} (hw : 2 ≤ w) (records : List (Option (WordRecord w))) : List Bool :=
  records.flatMap (fun r => List.ofFn ((recordFormat hw).encode r))

theorem block_serialized {w H : ℕ} (hw : 2 ≤ w) (block : Fin (4*H) → Option (WordRecord w)) :
    List.ofFn ((blockFormat H hw).encode block) = serialized hw (List.ofFn block) := by
  let bits := (blockFormat H hw).encode block
  have cast : 4*H*5*w = (4*H)*(5*w) := Nat.mul_assoc _ _ _
  rw [List.ofFn_congr cast ((blockFormat H hw).encode block), List.ofFn_mul]
  rw [serialized, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h := congrFun (blockEncode_slice H hw block i) j
  change bits ⟨i.val*(5*w)+j.val, _⟩ = _
  apply Eq.trans _ h
  apply congrArg bits
  apply Fin.ext
  change i.val*(5*w)+j.val = i.val*5*w+j.val
  ring

private theorem padding_serialized {w : ℕ} (hw : 2 ≤ w) (k : ℕ) :
    serialized hw (List.replicate k none) = List.replicate (k*(5*w)) false := by
  induction k with
  | zero => simp [serialized]
  | succ k ih =>
    rw [List.replicate_succ, serialized, List.flatMap_cons, recordFormat_empty, List.ofFn_const,
      ← serialized, ih, ← List.replicate_add]
    apply congrArg (fun a => List.replicate a false)
    ring

/-- When the existing records followed by the vacant slots describe a
complete block, the output is its canonical sorting-exchange encoding. -/
theorem close_block {w H : ℕ} (hw : 2 ≤ w) (k : ℕ) (s : Stacks Port)
    (records : List (Option (WordRecord w))) (block : Fin (4*H) → Option (WordRecord w))
    (hblock : List.ofFn block = records ++ List.replicate k none)
    (ht : s .temp = []) (hz : s .zeros = List.replicate w false) (hk : s .remaining = List.replicate k true)
    (hb : s .reverseBuffer = (serialized hw records).reverse) (ho : s .output = []) :
    close.Runs (k*(25*w+12)+1 + (2*(4*H*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (List.ofFn ((blockFormat H hw).encode block))) := by
  have he : List.ofFn ((blockFormat H hw).encode block) =
      serialized hw records ++ List.replicate (k*(5*w)) false := by
    rw [block_serialized, hblock, serialized, List.flatMap_append, ← serialized, ← serialized,
      padding_serialized]
  have hlen := congrArg List.length he
  simp only [List.length_ofFn, List.length_append, List.length_replicate] at hlen
  rw [he, hlen]
  exact close_run s w k (serialized hw records) ht hz hk hb ho

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapePrivateISABank.lean
section

/-!
# Staging registers on the private-log ports

The private load and store routines share two staging words. All remaining
architectural ports retain their values while the log kernel is running.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- A bank in which the query and output log ports are occupied. -/
def stagedBank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) : Stacks (Port r k)
  | .logPort .query => query
  | .logPort .out => out
  | port => bank pub persistent reg log port

@[simp] theorem stagedBank_empty (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) : stagedBank pub s reg log [] [] = bank pub s reg log := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_query (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .query) x =
      stagedBank pub s reg log x out := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_out (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .out) x =
      stagedBank pub s reg log query x := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_reg (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) (i : Fin r) (v : Word w) :
    Function.update (stagedBank pub s reg log query out) (.reg i) (wordBits v) =
      stagedBank pub s (Function.update reg i v) log query out := by
  funext j
  cases j with
  | reg j => by_cases h : j = i <;> simp [stagedBank, bank, h]
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem logPort_injective : Function.Injective (@Port.logPort r k) := fun _ _ => Port.logPort.inj

/-- Installing the ten streams of a native log routine replaces precisely
the staged query, output, and log. The ambient registers are preserved. -/
theorem install_logBank (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (baseLog : WriteLog w) (a : Word w) (out : List Bool) (log : WriteLog w) :
    installStacks Port.logPort (bank pub s reg baseLog) (AddressLog.bank a out log).stacks =
      stagedBank pub s reg log (wordBits a) out := by
  funext j
  cases j with
  | logPort j =>
    rw [installStacks_at logPort_injective]
    cases j <;> rfl
  | reg | pub | persistent | work =>
    rw [installStacks_outside _ _ (by simp)]
    rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StructuredStackTotal.lean
section

/-!
# Bounding all branches of a structured stack program

The continuation receives the remaining fuel on each normal return. A direct
halt always finishes, including a rejecting halt. A binary choice satisfies
the bound exactly when both alternatives satisfy it.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

/-- Every branch from the given local control halts or returns within the available fuel, with
each normal return satisfying the continuation at its remaining fuel and final stack bank. -/
def AllStopsFrom (r : Routine K Q) (cont : ℕ → Stacks K → Prop) :
    ℕ → Option Q → Stacks K → Prop
  | t, none, s => cont t s
  | 0, some _, _ => False
  | t+1, some q, s =>
    match r.code q with
    | .push k b next => r.AllStopsFrom cont t next (Function.update s k (b :: s k))
    | .pop k next => r.AllStopsFrom cont t (next (s k).head?) (Function.update s k (s k).tail)
    | .goto next => r.AllStopsFrom cont t next s
    | .choose a b => r.AllStopsFrom cont t a s ∧ r.AllStopsFrom cont t b s
    | .halt _ => True

/-- The all-branches termination condition for a routine started at its entry label, with the
continuation checked on each normal return. -/
abbrev AllStops (r : Routine K Q) (cont : ℕ → Stacks K → Prop) (n : ℕ) (s : Stacks K) :=
  r.AllStopsFrom cont n (some r.entry) s

@[simp] theorem allStopsFrom_none (r : Routine K Q) (c : ℕ → Stacks K → Prop)
    (t : ℕ) (s : Stacks K) : r.AllStopsFrom c t none s ↔ c t s := by cases t <;> rfl

theorem stopsWithin_close_iff (r : Routine K Q) (outcome : Bool) (t : ℕ) (q : Option Q)
    (s : Stacks K) :
    StopsWithin (r.close outcome) t q s ↔ r.AllStopsFrom (fun n _ => 0 < n) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> simp [StopsWithin, AllStopsFrom]
  | succ t ih =>
    cases q with
    | none => simp [StopsWithin, AllStopsFrom, close]
    | some q =>
      simp only [StopsWithin, close, AllStopsFrom]
      cases r.code q <;> simp only [ih]

theorem allStopsFrom_install (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (resume : Option R) (h : ∀ q, outer.code (label q) = inner.install label resume q)
    (c : ℕ → Stacks K → Prop) (t : ℕ) (q : Option Q) (s : Stacks K) :
    outer.AllStopsFrom c t (q.elim resume (some ∘ label)) s ↔
      inner.AllStopsFrom (fun n st => outer.AllStopsFrom c n resume st) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Option.elim_some, Function.comp_apply, AllStopsFrom, h, install]
      cases inner.code q <;> simp only [StackOp.rename, id_eq, Function.comp_apply, ih]

theorem allStops_followedBy (a : Routine K Q) (b : Routine K R) (c : ℕ → Stacks K → Prop)
    (t : ℕ) (s : Stacks K) :
    (a.followedBy b).AllStops c t s ↔ a.AllStops (b.AllStops c) t s := by
  have second (n : ℕ) (st : Stacks K) :
      (a.followedBy b).AllStopsFrom c n (some (.inr b.entry)) st ↔ b.AllStops c n st := by
    simpa only [Option.elim_some, Function.comp_apply, allStopsFrom_none] using
      allStopsFrom_install (a.followedBy b) b Sum.inr none (fun _ => rfl) c n (some b.entry) st
  change (a.followedBy b).AllStopsFrom c t (some (.inl a.entry)) s ↔
    a.AllStopsFrom (fun n st => b.AllStops c n st) t (some a.entry) s
  simpa only [Option.elim_some, Function.comp_apply, second] using
    allStopsFrom_install (a.followedBy b) a Sum.inl (some (.inr b.entry)) (fun _ => rfl)
      c t (some a.entry) s

/-- A deterministic successful run spends exactly its stated cost and hands every
remaining clock tick to the continuation. -/
theorem Runs.allStops_iff {r : Routine K Q} {n : ℕ} {s out : Stacks K} (h : r.Runs n s out)
    (cont : ℕ → Stacks K → Prop) (fuel : ℕ) :
    r.AllStops cont (fuel+n) s ↔ cont fuel out := by
  have aux {a : ℕ} {q q' : Option Q} {u v : Stacks K}
      (run : StackRuns r.standalone a q u q' v) :
      r.AllStopsFrom cont (fuel+a) q u ↔ r.AllStopsFrom cont fuel q' v := by
    induction run with
    | nil => rfl
    | @cons q u _ _ _ _ a hs _ ih =>
      cases q with
      | none => cases hs <;> contradiction
      | some q =>
        cases hs with
        | push he | pop he | goto he =>
          change r.code q = _ at he
          rw [show fuel + (a+1) = (fuel+a)+1 by omega, AllStopsFrom, he]
          exact ih
  simpa only [allStopsFrom_none] using aux h

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeRoutineTotalPorts.lean
section

/-!
# All-branch stopping bounds for framed stack routines

Installing an injective port map preserves each stack transition and both branches of every
choice. The same residual fuel is passed to the continuation, with the local outputs written
back into the caller's untouched frame.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.FiniteRoutine

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Transport the continuation predicate through the installed ports, at any control label. -/
theorem allStopsFrom_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → Prop) (n : ℕ) (q : Option r.State) (s : Stacks K) :
    (r.onPorts ports).body.AllStopsFrom c n q (installStacks ports base s) ↔
      r.body.AllStopsFrom (fun fuel out => c fuel (installStacks ports base out)) n q s := by
  induction n generalizing q s with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Routine.AllStopsFrom]
      have hcode : (r.onPorts ports).body.code q = (r.body.code q).rename ports id := rfl
      rw [hcode]
      cases r.body.code q <;> simp [installStacks_at hp, installStacks_update hp, ih]

/-- The local machine starts with exactly the caller's stacks at its named ports. -/
theorem allStops_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → Prop) (n : ℕ) :
    (r.onPorts ports).body.AllStops c n base ↔
      r.body.AllStops (fun fuel out => c fuel (installStacks ports base out)) n (base ∘ ports) := by
  have h := allStopsFrom_onPorts r ports hp base c n (some r.body.entry) (base ∘ ports)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end RAMTape.FiniteRoutine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/EvaluatorIndexChoice.lean
section

/-!
# A binary machine choice below an input bound

The evaluator guesses a basis index after each linear step. It also makes a
final choice below the prime-field residue. This finite-control routine consumes
the little-endian bits of the bound and guesses one bit for each. Comparing
successive, more significant bits requires only one bit of state. A successful
choice writes the guessed bits in big-endian order onto the output stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator.IndexChoice

open RAMTape

/-- Finite control for a bounded binary guess. It retains the comparison with the bound as it
reads and writes successive bits. -/
inductive Phase where
  | read (less : Bool)
  | guess (less boundBit : Bool)
  | write (less guessBit : Bool)
  | finish (less : Bool)
  deriving DecidableEq, Fintype

private def nextLess (less guessBit boundBit : Bool) : Bool :=
  if guessBit = boundBit then less else boundBit

/-- Each bit takes a pop, a two-way choice and a push. A final pop and
comparison either return to the continuation or halt in rejection. -/
def guessBelow {K : Type*} (bound dest : K) : Routine K Phase where
  entry := .read false
  code
    | .read less => .pop bound fun b ↦ some (b.elim (.finish less) (.guess less))
    | .guess less b => .choose (some (.write (nextLess less false b) false))
        (some (.write (nextLess less true b) true))
    | .write less b => .push dest b (some (.read less))
    | .finish true => .goto none
    | .finish false => .halt false

private def below (less : Bool) (guess bound : List Bool) : Prop :=
  TapeWord.value guess < TapeWord.value bound ∨
    (TapeWord.value guess = TapeWord.value bound ∧ less = true)

private instance (less : Bool) (guess bound : List Bool) : Decidable (below less guess bound) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem below_cons (less a b : Bool) (x y : List Bool) :
    below less (a :: x) (b :: y) ↔ below (nextLess less a b) x y := by
  cases less <;> cases a <;> cases b <;> simp [below, nextLess, TapeWord.value] <;> omega

variable {K : Type*} [DecidableEq K] (bound dest : K) (hne : bound ≠ dest)

/-- Replace the exhausted bound by the empty stack and prepend the guessed
bits, high bit first, to the destination. -/
def written (s : Stacks K) (bits : List Bool) : Stacks K :=
  Function.update (Function.update s bound []) dest (bits.reverse ++ s dest)

include hne in
private theorem written_step (s : Stacks K) (tail bits : List Bool) (b : Bool) :
    written bound dest (Function.update (Function.update s bound tail) dest (b :: s dest)) bits =
      written bound dest s (b :: bits) := by
  funext k
  by_cases hd : k = dest
  · subst k
    simp [written, List.append_assoc]
  · by_cases hb : k = bound
    · subst k
      simp [written, Function.update_of_ne hne]
    · simp [written, Function.update_of_ne, hd, hb]

include hne in
private theorem count_read (fuel : ℕ) (c : ℕ → Stacks K → ℕ) (less : Bool)
    (bs : List Bool) (s : Stacks K) (hs : s bound = bs) :
    (guessBelow bound dest).countFrom c (fuel + (3 * bs.length + 2)) (some (.read less)) s =
      ∑ f : Fin bs.length → Bool,
        if below less (List.ofFn f) bs then c fuel (written bound dest s (List.ofFn f)) else 0 := by
  induction bs generalizing less s with
  | nil =>
    have hup : Function.update s bound [] = s := by rw [← hs, Function.update_eq_self]
    cases less <;> simp [Routine.countFrom, guessBelow, hs, below, written, TapeWord.value, hup]
  | cons b bs ih =>
    let s' := Function.update s bound bs
    let out (a : Bool) := Function.update s' dest (a :: s dest)
    have hsrc (a) : out a bound = bs := by simp [out, s', Function.update_of_ne hne]
    have step (r : ℕ) :
        (guessBelow bound dest).countFrom c (r+3) (some (.read less)) s =
          (guessBelow bound dest).countFrom c r (some (.read (nextLess less false b))) (out false) +
          (guessBelow bound dest).countFrom c r (some (.read (nextLess less true b))) (out true) := by
      simp only [Routine.countFrom, guessBelow, hs, List.head?_cons, List.tail_cons, Option.elim_some]
      simp only [out, s', Function.update_of_ne hne.symm]
    rw [show fuel + (3 * (b :: bs).length + 2) = (fuel + (3 * bs.length + 2)) + 3 by
      simp only [List.length_cons]; omega, step, ih _ (out false) (hsrc false),
      ih _ (out true) (hsrc true)]
    let test (f : Fin (bs.length + 1) → Bool) :=
      if below less (List.ofFn f) (b :: bs) then c fuel (written bound dest s (List.ofFn f)) else 0
    change _ = ∑ f, test f
    rw [← (Fin.consEquiv (fun _ : Fin (bs.length + 1) ↦ Bool)).sum_comp test,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp only [Fin.consEquiv_apply, test, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, below_cons,
      out, s', written_step bound dest hne]

include hne in
/-- The continuation runs once per legal binary representation, at exactly
the same remaining fuel on all successful branches. -/
theorem count_guessBelow (c : ℕ → Stacks K → ℕ) (fuel : ℕ) (s : Stacks K) :
    (guessBelow bound dest).count c (fuel + (3 * (s bound).length + 2)) s =
      ∑ f : Fin (s bound).length → Bool,
        if TapeWord.value (List.ofFn f) < TapeWord.value (s bound) then
          c fuel (written bound dest s (List.ofFn f)) else 0 := by
  simpa only [Routine.count, guessBelow, below, Bool.false_eq_true, and_false, or_false] using
    count_read bound dest hne fuel c false (s bound) s rfl

include hne in
/-- With a bound encoded as one word, the integer count is the sum over the
legal index type. There are no duplicate representations or modulo aliases. -/
theorem count_guessBelow_fin {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    (guessBelow bound dest).count c (fuel + (3*w + 2)) s =
      ∑ i : Fin n.val, c fuel (written bound dest s
        (BurstRAM.wordBits (Fin.castLE n.isLt.le i : BurstRAM.Word w))) := by
  classical
  let g (bs : List Bool) := if TapeWord.value bs < TapeWord.value (s bound) then
    c fuel (written bound dest s bs) else 0
  have hl : (s bound).length = w := hs ▸ BurstRAM.length_wordBits n
  have hr : ∀ m l : ℕ, m = l → (∑ x : Fin m → Bool, g (List.ofFn x)) =
      ∑ x : Fin l → Bool, g (List.ofFn x) := fun m _ h ↦ h ▸ rfl
  conv_lhs => rw [← hl, count_guessBelow bound dest hne]
  change (∑ x : Fin (s bound).length → Bool, g (List.ofFn x)) = _
  rw [hr _ _ hl, ← (RAMSerialization.wordBits w).sum_comp (fun x ↦ g (List.ofFn x))]
  dsimp only [g]
  rw [hs, TapeWord.value_wordBits]
  change (∑ i : BurstRAM.Word w, if TapeWord.value (BurstRAM.wordBits i) < n.val then
    c fuel (written bound dest s (BurstRAM.wordBits i)) else 0) = _
  rw [show (∑ i : BurstRAM.Word w, if TapeWord.value (BurstRAM.wordBits i) < n.val then
      c fuel (written bound dest s (BurstRAM.wordBits i)) else 0) =
    ∑ i : {i : BurstRAM.Word w // i.val < n.val}, c fuel (written bound dest s (BurstRAM.wordBits i.val)) by
      simp only [TapeWord.value_wordBits, ← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _]
  let e : Fin n.val ≃ {i : BurstRAM.Word w // i.val < n.val} :=
    { toFun := fun i ↦ ⟨Fin.castLE n.isLt.le i, i.isLt⟩
      invFun := fun i ↦ ⟨i.val.val, i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.sum_comp (fun i ↦ c fuel (written bound dest s (BurstRAM.wordBits i.val)))).symm

include hne in
/-- Returning with one successful leaf per legal final guess realizes the
representative of the prime-field residue as an integer path count. -/
theorem count_final_residue {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) (fuel : ℕ) :
    (guessBelow bound dest).count (fun _ _ ↦ 1) (fuel + (3*w + 2)) s = n.val := by
  rw [count_guessBelow_fin bound dest hne n s hs]
  simp

include hne in
private theorem allStops_read (c : ℕ → Stacks K → Prop) (fuel : ℕ) (less : Bool)
    (bs : List Bool) (s : Stacks K) (hs : s bound = bs)
    (hc : ∀ xs : List Bool, xs.length = bs.length → below less xs bs →
      c fuel (written bound dest s xs)) :
    (guessBelow bound dest).AllStopsFrom c (fuel+(3*bs.length+2)) (some (.read less)) s := by
  induction bs generalizing less s with
  | nil =>
    have hup : Function.update s bound [] = s := by rw [← hs, Function.update_eq_self]
    cases less with
    | false => simp [Routine.AllStopsFrom, guessBelow, hs]
    | true =>
      have hv := hc [] rfl (by simp [below])
      simpa [Routine.AllStopsFrom, guessBelow, hs, written, hup] using hv
  | cons b bs ih =>
    let rest := Function.update s bound bs
    let out (a : Bool) := Function.update rest dest (a :: s dest)
    have hsrc (a) : out a bound = bs := by simp [out, rest, Function.update_of_ne hne]
    have recur (a : Bool) := ih (nextLess less a b) (out a) (hsrc a) (by
      intro xs hx hv
      simpa only [out, rest, written_step bound dest hne] using
        hc (a :: xs) (by simp [hx]) ((below_cons ..).mpr hv))
    rw [show fuel+(3*(b::bs).length+2) = (fuel+(3*bs.length+2))+3 by simp; omega]
    have step (r : ℕ) :
        (guessBelow bound dest).AllStopsFrom c (r+3) (some (.read less)) s ↔
        (guessBelow bound dest).AllStopsFrom c r (some (.read (nextLess less false b))) (out false) ∧
        (guessBelow bound dest).AllStopsFrom c r (some (.read (nextLess less true b))) (out true) := by
      simp only [Routine.AllStopsFrom, guessBelow, hs, List.head?_cons, List.tail_cons, Option.elim_some,
        out, rest, Function.update_of_ne hne.symm]
    exact (step _).mpr ⟨recur false, recur true⟩

include hne in
/-- Every nonrejecting branch returns a legal ordinal with the same residual
clock, while every illegal choice has already halted. -/
theorem allStops_guessBelow {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) (c : ℕ → Stacks K → Prop) (fuel : ℕ)
    (hc : ∀ i : Fin n.val, c fuel (written bound dest s
      (BurstRAM.wordBits (Fin.castLE n.isLt.le i : BurstRAM.Word w)))) :
    (guessBelow bound dest).AllStops c (fuel+(3*w+2)) s := by
  have h := allStops_read bound dest hne c fuel false (BurstRAM.wordBits n) s hs (by
    intro xs hx hv
    rw [BurstRAM.length_wordBits] at hx
    have hh : TapeWord.value xs < n.val := by simpa [below, TapeWord.value_wordBits] using hv
    let i : Fin n.val := ⟨TapeWord.value xs, hh⟩
    have same : BurstRAM.wordBits (Fin.castLE n.isLt.le i : BurstRAM.Word w) = xs :=
      TapeWord.eq_of_length_value (by simp [hx]) (by simp [i, TapeWord.value_wordBits])
    simpa only [same] using hc i)
  simpa only [Routine.AllStops, guessBelow, BurstRAM.length_wordBits] using h

include hne in
private theorem stops_read (b : Bool) (bs : List Bool) (s : Stacks K)
    (hs : s bound = bs) (less : Bool) :
    StopsWithin ((guessBelow bound dest).close b) (3*bs.length+3) (some (.read less)) s := by
  induction bs generalizing s less with
  | nil => cases less <;> simp [StopsWithin, guessBelow, Routine.close, hs]
  | cons d ds ih =>
    let rest := Function.update s bound ds
    let out (a : Bool) := Function.update rest dest (a :: rest dest)
    have hsrc (a) : out a bound = ds := by simp [out, rest, Function.update_of_ne hne]
    have step (t : ℕ) : StopsWithin ((guessBelow bound dest).close b) (t+3) (some (.read less)) s ↔
        StopsWithin ((guessBelow bound dest).close b) t (some (.read (nextLess less false d))) (out false) ∧
        StopsWithin ((guessBelow bound dest).close b) t (some (.read (nextLess less true d))) (out true) := by
      simp only [StopsWithin, Routine.close, guessBelow, hs, List.head?_cons, List.tail_cons,
        Option.elim_some, out, rest]
    rw [show 3*(d::ds).length+3 = (3*ds.length+3)+3 by simp; omega, step]
    exact ⟨ih _ (hsrc false) _, ih _ (hsrc true) _⟩

include hne in
/-- Even illegal index guesses halt within the same linear instruction clock. -/
theorem guessBelow_stops (b : Bool) (s : Stacks K) :
    StopsWithin ((guessBelow bound dest).close b) (3*(s bound).length+3)
      (some (guessBelow bound dest).entry) s :=
  stops_read bound dest hne b (s bound) s rfl false

include hne in
/-- Close the returning routine as an accepting machine: its actual binary
branch tree has exactly the specified number of accepting leaves. -/
theorem final_residue_paths {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) :
    stackPaths ((guessBelow bound dest).close true) (3*w+3)
      (some (guessBelow bound dest).entry) s = n.val := by
  rw [Routine.stackPaths_close]
  change (guessBelow bound dest).count _ _ s = _
  rw [show 3*w+3 = 1+(3*w+2) by omega,
    count_guessBelow_fin bound dest hne n s hs]
  simp

end Evaluator.IndexChoice

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordShiftControl.lean
section

/-!
# Finite control for a bounded variable shift

The loop removes a bit from the data and tries to subtract one from the shift
amount. Each successful subtraction fills a vacated slot with zero. If the
amount is zero, the machine puts the current bit back and copies the remaining
data to the output. If the data runs out, it discards the unused amount.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

/-- Stacks for the remaining shift amount, data word, reversed temporary data, output and
scratch bits. -/
inductive Reg
  | amount | data | temp | output | scratch
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.amount, .data, .temp, .output, .scratch}, fun k => by cases k <;> simp⟩

/-- Control for the bounded shift loop, decrementing the amount, inserting zeros, and reversing
data when implementing a left shift. -/
inductive State
  | start | prepare | putPrepare (b : Bool)
  | loop | borrow (b : Bool) | borrowFalse (b : Bool) | borrowOne
  | restore | putTrue | clear (b : Bool) | zero (b : Bool) | consume | discard
  | reverseData | putTemp (b : Bool) | restoreData | putOut (b : Bool)
  | finish | reverseOut | putFinal (b : Bool) | done
  deriving DecidableEq, Fintype

/-- Fixed control that discards at most one data bit per successful decrement and preserves the
word width by filling vacated positions with zeros. -/
def code (left : Bool) : StackCode Reg State
  | .start => .goto (if left then .prepare else .loop)
  | .prepare => .pop .temp fun b => b.elim .loop .putPrepare
  | .putPrepare b => .push .data b .prepare
  | .loop => .pop .data fun b => b.elim .discard .borrow
  | .borrow b => .pop .amount fun a => a.elim (.clear b) fun v =>
      if v then .borrowOne else .borrowFalse b
  | .borrowFalse b => .push .scratch true (.borrow b)
  | .borrowOne => .push .amount false .restore
  | .restore => .pop .scratch fun t => t.elim .consume (fun _ => .putTrue)
  | .putTrue => .push .amount true .restore
  | .clear b => .pop .scratch fun t => t.elim (.zero b) (fun _ => .clear b)
  | .zero b => .push .data b .reverseData
  | .consume => .push .output false .loop
  | .discard => .pop .amount fun a => a.elim .finish (fun _ => .discard)
  | .reverseData => .pop .data fun b => b.elim .restoreData .putTemp
  | .putTemp b => .push .temp b .reverseData
  | .restoreData => .pop .temp fun b => b.elim .finish .putOut
  | .putOut b => .push .output b .restoreData
  | .finish => .goto (if left then .reverseOut else .done)
  | .reverseOut => .pop .output fun b => b.elim .done .putFinal
  | .putFinal b => .push .temp b .reverseOut
  | .done => .halt true

/-- Place the five supplied lists on the shift amount, data, temporary, output and scratch
ports. -/
def store (amount data temp output scratch : List Bool) : Stacks Reg
  | .amount => amount
  | .data => data
  | .temp => temp
  | .output => output
  | .scratch => scratch

theorem update_store (a d t o s bits : List Bool) (k : Reg) :
    Function.update (store a d t o s) k bits = match k with
      | .amount => store bits d t o s
      | .data => store a bits t o s
      | .temp => store a d bits o s
      | .output => store a d t bits s
      | .scratch => store a d t o bits := by
  funext i
  cases k <;> cases i <;> simp [store]

end TapeWord.Shift

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordMulValue.lean
section

/-!
# Multiplication on fixed-width bit tapes

In each round the multiplier supplies its next low bit. A single synchronous
scan of the other two words shifts the multiplicand and adds its selected
bits to the accumulator. Discarding the last shifted bit and the last carry
implements the word RAM's multiplication modulo its word size.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Emit the previous multiplicand bit and the current accumulator sum bit.
The finite control retains the shifted-out bit and the adder carry. -/
def mulScan (use : Bool) : Bool → Bool → List Bool → List Bool → List Bool × List Bool
  | carry, prev, b :: xs, d :: ds =>
    let sum := addBit carry (use && b) d
    let out := mulScan use sum.2 b xs ds
    (prev :: out.1, sum.1 :: out.2)
  | _, _, _, _ => ([], [])

/-- Start one shift-and-add scan with zero incoming shift bit and carry. -/
def mulRound (use : Bool) (x acc : List Bool) : List Bool × List Bool :=
  mulScan use false false x acc

/-- Consume the multiplier from low to high, retaining the two output words
between rounds. -/
def mulFold : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | use :: bits, x, acc =>
    let out := mulRound use x acc
    mulFold bits out.1 out.2

theorem length_mulScan (use carry prev : Bool) {x acc : List Bool}
    (hlen : acc.length = x.length) :
    (mulScan use carry prev x acc).1.length = x.length ∧
      (mulScan use carry prev x acc).2.length = x.length := by
  induction x generalizing carry prev acc with
  | nil => cases acc <;> simp [mulScan]
  | cons b xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons d ds =>
      obtain ⟨hx, ha⟩ := ih (addBit carry (use && b) d).2 b (Nat.succ.inj hlen)
      simp [mulScan, hx, ha]

theorem length_mulRound (use : Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    (mulRound use x acc).1.length = x.length ∧ (mulRound use x acc).2.length = x.length :=
  length_mulScan use false false hlen

theorem length_mulFold (bits : List Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    (mulFold bits x acc).length = x.length := by
  induction bits generalizing x acc with
  | nil => exact hlen
  | cons b bits ih =>
    obtain ⟨hx, ha⟩ := length_mulRound b hlen
    exact (ih (ha.trans hx.symm)).trans hx

/-- Each finite scan discards whole multiples of the word modulus. -/
private theorem mulScan_overflow (use carry prev : Bool) {x acc : List Bool}
    (hlen : acc.length = x.length) :
    ∃ shiftOverflow addOverflow : ℕ,
      2 * value x + prev.toNat =
        value (mulScan use carry prev x acc).1 + 2 ^ x.length * shiftOverflow ∧
      value acc + use.toNat * value x + carry.toNat =
        value (mulScan use carry prev x acc).2 + 2 ^ x.length * addOverflow := by
  induction x generalizing acc carry prev with
  | nil =>
    cases acc with
    | nil => exact ⟨prev.toNat, carry.toNat, by simp [mulScan, value]⟩
    | cons => simp at hlen
  | cons b xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons d ds =>
      let sum := addBit carry (use && b) d
      obtain ⟨shiftOverflow, addOverflow, hx, ha⟩ := ih sum.2 b (Nat.succ.inj hlen)
      have hbit : d.toNat + use.toNat * b.toNat + carry.toNat =
          sum.1.toNat + 2 * sum.2.toNat := by
        cases use <;> cases b <;> cases d <;> cases carry <;> decide
      refine ⟨shiftOverflow, addOverflow, ?_, ?_⟩
      · change 2 * (b.toNat + 2 * value xs) + prev.toNat =
          prev.toNat + 2 * value (mulScan use sum.2 b xs ds).1 +
            2 ^ (xs.length + 1) * shiftOverflow
        rw [pow_succ, Nat.mul_right_comm _ 2 shiftOverflow]
        omega
      · change (d.toNat + 2 * value ds) + use.toNat * (b.toNat + 2 * value xs) +
          carry.toNat = sum.1.toNat + 2 * value (mulScan use sum.2 b xs ds).2 +
            2 ^ (xs.length + 1) * addOverflow
        rw [pow_succ, Nat.mul_right_comm _ 2 addOverflow, Nat.mul_add,
          ← Nat.mul_assoc use.toNat 2, Nat.mul_right_comm use.toNat 2]
        omega

theorem value_mulRound (use : Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    value (mulRound use x acc).1 = (2 * value x) % 2 ^ x.length ∧
      value (mulRound use x acc).2 = (value acc + use.toNat * value x) % 2 ^ x.length := by
  obtain ⟨sx, sa, hx, ha⟩ := mulScan_overflow use false false hlen
  simp only [Bool.toNat_false, Nat.add_zero] at hx ha
  obtain ⟨hxl, hal⟩ := length_mulRound use hlen
  have bx := value_lt (mulRound use x acc).1
  have ba := value_lt (mulRound use x acc).2
  rw [hxl] at bx
  rw [hal] at ba
  unfold mulRound at bx ba
  rw [hx, ha, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt bx, Nat.mod_eq_of_lt ba]
  exact ⟨rfl, rfl⟩

/-- The full shift-and-add computation, including an arbitrary initial
accumulator, is the low word of the mathematical product plus that accumulator. -/
theorem value_mulFold (bits : List Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    value (mulFold bits x acc) = (value acc + value x * value bits) % 2 ^ x.length := by
  induction bits generalizing x acc with
  | nil =>
    have hb := value_lt acc
    rw [hlen] at hb
    simp [mulFold, value, Nat.mod_eq_of_lt hb]
  | cons b bits ih =>
    obtain ⟨hx, ha⟩ := length_mulRound b hlen
    obtain ⟨hvx, hva⟩ := value_mulRound b hlen
    rw [mulFold, ih (ha.trans hx.symm), hx, hvx, hva, value]
    have h := (Nat.mod_modEq (value acc + b.toNat * value x) (2 ^ x.length)).add
      ((Nat.mod_modEq (2 * value x) (2 ^ x.length)).mul_right (value bits))
    calc
      _ = (value acc + b.toNat * value x + (2 * value x) * value bits) % 2 ^ x.length := h
      _ = _ := by congr 1; ring

private theorem value_replicate_false (w : ℕ) : value (List.replicate w false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, value, ih]

/-- Starting with a zero tape produces the canonical bit string of the
word product, including when the word multiplication wraps around. -/
theorem mulFold_wordBits {w : ℕ} (a b : BurstRAM.Word w) :
    mulFold (BurstRAM.wordBits b) (BurstRAM.wordBits a) (List.replicate w false) =
      BurstRAM.wordBits (a * b) := by
  have hlen : (List.replicate w false).length = (BurstRAM.wordBits a).length := by simp
  apply eq_of_length_value
  · simp [length_mulFold _ hlen]
  · rw [value_mulFold _ hlen, value_replicate_false, Nat.zero_add, value_wordBits,
      value_wordBits, value_wordBits, BurstRAM.length_wordBits]
    rfl

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LivePublicExpr.lean
section

/-!
# Length-only operands of the live instruction table

The physical reader supplies the input length, address width, bucket size and
word width. Literals belong to the fixed program. Arithmetic is performed on
natural numbers before packing each output as a word. `Fits` checks every
intermediate result, including inputs to division and logarithms.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveProgram

/-- Public dimensions read by the live processor, comprising input length, site-address width,
bucket capacity, and RAM word width. -/
structure Geometry where
  /-- The physical input length in bits. -/
  n : ℕ
  /-- Bit width of the site address, so a group has two to this power sites. -/
  d : ℕ
  /-- The per-site RAM bucket capacity. -/
  H : ℕ
  /-- Bit width of a RAM word in this geometry. -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Length expression formed from geometry parameters, literals, natural arithmetic, constant
division, binary logarithms, and powers of two. -/
inductive PublicExpr where
  | lit (v : ℕ)
  | n | d | H | w
  | add (a b : PublicExpr)
  | sub (a b : PublicExpr)
  | mul (a b : PublicExpr)
  | divConst (a : PublicExpr) (b : ℕ)
  | log2 (a : PublicExpr)
  | clog2 (a : PublicExpr)
  | pow2 (a : PublicExpr)
  deriving DecidableEq, Repr

namespace PublicExpr

/-- Evaluate a public expression in natural numbers, using truncated subtraction, floor
division, and the indicated floor or ceiling binary logarithm. -/
def eval (g : Geometry) : PublicExpr → ℕ
  | .lit v => v
  | .n => g.n
  | .d => g.d
  | .H => g.H
  | .w => g.w
  | .add a b => a.eval g + b.eval g
  | .sub a b => a.eval g - b.eval g
  | .mul a b => a.eval g * b.eval g
  | .divConst a b => a.eval g / b
  | .log2 a => Nat.log 2 (a.eval g)
  | .clog2 a => Nat.clog 2 (a.eval g)
  | .pow2 a => 2^(a.eval g)

/-- Bound on every intermediate register. The denominator of `divConst` is
also a program literal and must fit if division is performed with word arithmetic. -/
def Fits (g : Geometry) (bound : ℕ) (e : PublicExpr) : Prop :=
  e.eval g < bound ∧ match e with
  | .add a b | .sub a b | .mul a b => a.Fits g bound ∧ b.Fits g bound
  | .divConst a b => a.Fits g bound ∧ b < bound
  | .log2 a | .clog2 a | .pow2 a => a.Fits g bound
  | _ => True

/-- Fixed nonnegative integer powers use repeated multiplication. -/
def natPow (a : PublicExpr) : ℕ → PublicExpr
  | 0 => .lit 1
  | k+1 => .mul (natPow a k) a

@[simp] theorem eval_natPow (a : PublicExpr) (k : ℕ) (g : Geometry) :
    (a.natPow k).eval g = (a.eval g)^k := by
  induction k with
  | zero => simp [natPow, eval]
  | succ k ih => simp [natPow, eval, ih, Nat.pow_succ]

end PublicExpr
end LiveProgram

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordShiftValue.lean
section

/-!
# Logical shifts on fixed-width bit tapes

A right shift drops the low bits and fills the high end with zeros. For a
left shift the tape is reversed before and after the same operation. The
number of zeros is capped at the width, so an overshift clears the tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open BurstRAM

/-- Drop and fill in the orientation determined by the shift direction. -/
def result (left : Bool) (x : List Bool) (n : ℕ) : List Bool :=
  let z := if left then x.reverse else x
  let y := z.drop n ++ List.replicate (min n z.length) false
  if left then y.reverse else y

@[simp] theorem length_result (left : Bool) (x : List Bool) (n : ℕ) :
    (result left x n).length = x.length := by
  cases left <;> simp [result] <;> omega

private theorem value_drop {xs : List Bool} {n : ℕ} (hn : n ≤ xs.length) :
    value (xs.drop n) = value xs / 2 ^ n := by
  have hlen : (xs.take n).length = n := by simp [hn]
  have hlow : value (xs.take n) < 2 ^ n := by simpa only [hlen] using value_lt (xs.take n)
  have h := congrArg value (List.take_append_drop n xs)
  rw [value_append, hlen] at h
  rw [← h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlow, Nat.zero_add]

/-- The bit-string shift computes the RAM shift for every width and amount. -/
theorem result_wordBits {w : ℕ} (left : Bool) (x y : Word w) :
    result left (wordBits x) y.val =
      wordBits ((if left then PrivateRAM.BinaryOp.shiftLeft else .shiftRight).eval x y) := by
  apply eq_of_length_value
  · simp
  rw [value_wordBits]
  by_cases hn : y.val < w
  · have hlen : y.val ≤ (wordBits x).length := by simpa using hn.le
    cases left with
    | false =>
      have hsmall : x.val / 2 ^ y.val < 2 ^ w :=
        (Nat.div_le_self _ _).trans_lt x.isLt
      simp [result, value_append, value_drop hlen, value_wordBits, PrivateRAM.BinaryOp.eval,
        hn, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hsmall]
    | true =>
      have hpow : 2 ^ w = 2 ^ y.val * 2 ^ (w - y.val) := by
        rw [← pow_add, Nat.add_sub_of_le hn.le]
      simp [result, List.drop_reverse, value_append, value_take_mod, value_wordBits, hn.le,
        PrivateRAM.BinaryOp.eval, hn, Nat.shiftLeft_eq, Nat.mul_comm x.val, hpow,
        Nat.mul_mod_mul_left]
  · have hdrop : (wordBits x).length ≤ y.val := by simpa using Nat.le_of_not_gt hn
    have hrev : (wordBits x).reverse.length ≤ y.val := by simpa using hdrop
    cases left <;> simp [result, List.drop_of_length_le hdrop, List.drop_of_length_le hrev,
      PrivateRAM.BinaryOp.eval, hn]

end TapeWord.Shift

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordComparison.lean
section

/-!
# Conditional jumps on staged RAM words

The equality scan remembers whether all pairs of bits have agreed so far.
For an unsigned less-than test, the subtraction scan's final borrow gives
the answer. The machine clears the emitted word before returning, keeping
the branch bit in finite control. The two staged inputs may contain copies
of the same register.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Comparison

open RAMTape BurstRAM

/-- Equality and unsigned less-than operations used by word-RAM conditional branches. -/
inductive Op where
  | eq | lt
  deriving DecidableEq

/-- Initialize the equality flag to true or the subtraction borrow to false. -/
def Op.initial : Op → Bool
  | .eq => true
  | .lt => false

/-- Update the equality flag and emit zero, or perform a subtraction bit step to update the
less-than borrow. -/
def Op.step : Op → Bool → Bool → Bool → Bool × Bool
  | .eq => fun c x y => (false, c && (x == y))
  | .lt => subBit

/-- Evaluate the selected equality or unsigned less-than test directly on two fixed-width
words. -/
def Op.eval {w : ℕ} : Op → Word w → Word w → Bool
  | .eq, a, b => decide (a = b)
  | .lt, a, b => decide (a < b)

/-- Control states for executing the comparison bit scan and returning its branch decision. -/
inductive State where
  | scan (q : ScanState) | done (branch : Bool)
  deriving DecidableEq, Fintype

/-- Install the word scan, using its terminal flag while draining the output. -/
def code (op : Op) : StackCode ScanPort State
  | .scan (.done f) => .pop .out fun b => b.elim (.done f) fun _ => .scan (.done f)
  | .scan q => (scanCode op.step q).rename id State.scan
  | .done _ => .halt true

private theorem eq_flag (c : Bool) (xs ys : List Bool) (hlen : xs.length = ys.length) :
    (TapeWord.scan Op.eq.step c xs ys).2 = (c && decide (xs = ys)) := by
  induction xs generalizing c ys with
  | nil =>
    have hnil : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    simp [TapeWord.scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      rw [TapeWord.scan, ih _ ys (Nat.succ.inj hlen)]
      cases x <;> cases y <;> simp [Op.step]

private theorem flag {w : ℕ} (op : Op) (a b : Word w) :
    (TapeWord.scan op.step op.initial (wordBits a) (wordBits b)).2 = op.eval a b := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  cases op with
  | eq =>
    have he : wordBits a = wordBits b ↔ a = b := by
      refine ⟨fun h => Fin.ext ?_, congrArg wordBits⟩
      simpa only [value_wordBits] using congrArg value h
    simp [eq_flag _ _ _ hlen, Op.initial, Op.eval, he]
  | lt =>
    apply Bool.eq_iff_iff.mpr
    change (subScan false (wordBits a) (wordBits b)).2 = true ↔ decide (a.val < b.val) = true
    simpa only [value_wordBits, Bool.toNat_false, Nat.add_zero, decide_eq_true_eq] using
      subScan_borrow (c := false) hlen

private theorem install_id (base small : Stacks ScanPort) : installStacks id base small = small := by
  funext i
  exact installStacks_at Function.injective_id base small i

private theorem drain (op : Op) (f : Bool) (out : List Bool) :
    StackRuns (code op) (out.length + 1) (.scan (.done f)) (scanStacks [] [] [] out)
      (.done f) (scanStacks [] [] [] []) := by
  have updateOut (x y : List Bool) : Function.update (scanStacks [] [] [] x) .out y =
      scanStacks [] [] [] y := by funext p; cases p <;> simp [scanStacks]
  induction out with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_nil, List.tail_nil, Option.elim_none, updateOut]
    exact .nil ..
  | cons b out ih =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_cons, List.tail_cons, Option.elim_some, updateOut]
    exact ih

/-- From two operand copies, return the exact conditional-jump decision and
empty all four ports in a width-independent control. -/
theorem word_run {w : ℕ} (op : Op) (a b : Word w) :
    StackRuns (code op) (6 * w + 3) (.scan (.left op.initial))
      (scanStacks (wordBits a) (wordBits b) [] [])
      (.done (op.eval a b)) (scanStacks [] [] [] []) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  let u := TapeWord.scan op.step op.initial (wordBits a) (wordBits b)
  have hs := scanRuns op.step op.initial (wordBits a) (wordBits b) [] hlen
  have rows (q : ScanState) (h : (scanCode op.step q).returns = false) :
      code op (.scan q) = (scanCode op.step q).rename id State.scan := by
    cases q <;> first | rfl | contradiction
  have run := hs.lift id Function.injective_id State.scan (fun _ => []) rows
  simp only [install_id, length_wordBits, List.append_nil, flag] at run
  have hw : u.1.length = w := (length_scan op.step op.initial _ _ hlen).trans (length_wordBits a)
  have clear := drain op (op.eval a b) u.1
  rw [hw] at clear
  convert run.trans clear using 1
  omega

end TapeWord.Comparison

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StructuredStackCount.lean
section

/-! # Continuation counts after deterministic stack runs -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q : Type*} [DecidableEq K]

private theorem countFrom_runs (r : Routine K Q) {q q' : Option Q} {s out : Stacks K} {n : ℕ}
    (h : StackRuns r.standalone n q s q' out) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    r.countFrom c (fuel+n) q s = r.countFrom c fuel q' out := by
  induction h with
  | nil => rfl
  | @cons q₀ _ _ _ _ _ _ hs _ ih =>
    cases q₀ with
    | none => cases hs <;> simp [standalone, close] at *
    | some q =>
      cases hs with
      | push h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih
      | pop h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih
      | goto h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih

/-- A deterministic run to a normal return invokes the continuation once,
with exactly the run length deducted from the available budget. -/
theorem Runs.count_eq {r : Routine K Q} {n : ℕ} {s out : Stacks K} (h : r.Runs n s out)
    (c : ℕ → Stacks K → ℕ) (fuel : ℕ) : r.count c (fuel + n) s = c fuel out :=
  (countFrom_runs r h c fuel).trans (countFrom_none ..)

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

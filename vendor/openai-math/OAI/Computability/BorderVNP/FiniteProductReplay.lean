-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.VPVNP.ProjectionDegree
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
import OAI.Computability.VPVNP.RAMTapeISASemantics
import OAI.Computability.VPVNP.FlatteningKronecker
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import Mathlib.Data.Nat.Log
import OAI.Computability.VPVNP.GradedComponents
import OAI.Computability.BorderVNP.TeamGuard
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.StructuredStackClock
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.ParseBatchRecordsValid
import OAI.Computability.BorderVNP.PackedScanSpec

-- OAI/Computability/BorderVNP/TeamTapeInputHeader.lean
section

/-! # Public field lengths in the processor literal

The first bits of a processor's literal are its own self-delimiting machine table. The
two cut lengths follow in compact binary fields. The parser reads the parameters on a
copy of the tape. Its original bit stream, including the machine's complete prefix and
the public length fields themselves, remains available for time-zero memory initialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader SuccessorFields

/-- Named stacks for the full original input, its separate parameter-reader copy, and
the bit-to-tally decoder. Each destination counter is a distinct input-cutter port. -/
inductive Port
  | cut (p : InputPort)
  | peek (p : InputPort)
  | bits | high | scratch
  deriving DecidableEq, Fintype

/-- The binary counts specify the input-memory and physical routing lengths. -/
inductive LengthField | memory | routing
  deriving DecidableEq

/-- The public unary counter obtained after decoding a length parameter. -/
def counter : LengthField → Port
  | .memory => .cut .count
  | .routing => .cut .incidentCount

private def readPorts : Option Unit → Port
  | none => .peek .input
  | some _ => .bits

private def decodePorts (f : LengthField) : AffinePin.Index.Port → Port
  | .bits => .bits
  | .high => .high
  | .index => counter f
  | .tmp => .scratch

/-- Read one tagged binary public length and expand its little-endian bits into a unary
count. The large unary count exists only on work stacks. -/
def readLength (f : LengthField) : FiniteRoutine Port :=
  ((FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts readPorts).followedBy
    (AffinePin.Index.decode.onPorts (decodePorts f))

/-- Scratch fields are empty on entry. The public length's tagged bits are consumed only
from the peek stack, leaving the original input untouched. -/
theorem readLength_runs (f : LengthField) (s : Stacks Port) (bs tail : List Bool)
    (hin : s (.peek .input) = Evaluator.InputBank.fieldBits bs ++ tail)
    (hb : s .bits = []) (hh : s .high = []) (hs : s .scratch = []) (hc : s (counter f) = []) :
    ∃ t ≤ 7*TapeWord.value bs + 9*bs.length+3, (readLength f).Runs t s
      (Function.update (Function.update s (.peek .input) tail) (counter f)
        (List.replicate (TapeWord.value bs) true)) := by
  let u := Function.update (Function.update s (.peek .input) tail) Port.bits bs
  let z := Function.update (Function.update s (.peek .input) tail) (counter f) (List.replicate (TapeWord.value bs) true)
  have raw := Evaluator.InputBank.readField_runs () bs tail (fun _ => [])
  have r : ((FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts readPorts).Runs
      (3*bs.length+1) s u := by
    apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed
      (by decide : Function.Injective readPorts) raw
    · intro k; cases k <;> first | exact hin | exact hb
    · intro k; cases k <;> simp [readPorts, u, Evaluator.InputBank.frame]
    · intro k hk
      have h₁ : k ≠ .peek .input := fun e => hk none e.symm
      have h₂ : k ≠ .bits := fun e => hk (some ()) e.symm
      simp [u, h₁, h₂]
  obtain ⟨t, ht, dec⟩ := AffinePin.Index.decode_runs bs
  have hd : (AffinePin.Index.decode.onPorts (decodePorts f)).Runs t u z := by
    apply AffinePin.Index.decode.runs_onPorts_framed
      (by cases f <;> decide : Function.Injective (decodePorts f)) dec
    · intro k; cases k <;> cases f <;> simp_all [u, decodePorts, counter, AffinePin.Index.bank]
    · intro k; cases k <;> cases f <;> simp_all [z, decodePorts, counter, AffinePin.Index.bank]
    · intro k hk
      have h₁ : k ≠ .bits := fun e => hk .bits e.symm
      have h₂ : k ≠ counter f := fun e => hk .index e.symm
      simp [z, u, h₁, h₂]
  exact ⟨_, by omega, r.followedBy hd⟩

private def copyInput : FiniteRoutine Port :=
  prependCopy (.cut .input) (.peek .input) .scratch

private def readPrefix : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine InputReader.prefixRoutine).onPorts Port.peek

/-- Look at the machine table, then read both length parameters. -/
def header : FiniteRoutine Port :=
  (copyInput.followedBy readPrefix).followedBy ((readLength .memory).followedBy (readLength .routing))

/-- The two tagged binary fields follow the prefix and are themselves part of the literal. -/
def parameters (memory routing : List Bool) : List Bool :=
  Evaluator.InputBank.fieldBits memory ++ Evaluator.InputBank.fieldBits routing

/-- Input bank before any tape bit is consumed. -/
def initial (raw : List Bool) : Stacks Port
  | .cut .input => raw
  | _ => []

/-- Retained raw tape and parsed counters. The peek and prefix stacks also preserve the
public parser's remaining data, allowing another fixed public field to be read later. -/
def prepared (raw savedPrefix rest : List Bool) (mem inc : ℕ) : Stacks Port
  | .cut .input => raw
  | .peek .input => rest
  | .peek .prefix => savedPrefix
  | .cut .count => List.replicate mem true
  | .cut .incidentCount => List.replicate inc true
  | _ => []

/-- The finite table starts on the unmodified whole input. Its running time is linear in
the input length, the tagged binary lengths, and the two decoded numerical values. -/
theorem header_runs (table mem inc rest : List Bool) :
    let pref := UniversalMachine.unary table.length ++ table
    let raw := pref ++ parameters mem inc ++ rest
    ∃ t ≤ 5*raw.length + 10*table.length + 7*(TapeWord.value mem + TapeWord.value inc) +
      9*(mem.length+inc.length) + 14, header.Runs t (initial raw)
      (prepared raw pref rest (TapeWord.value mem) (TapeWord.value inc)) := by
  intro pref raw
  let s := Function.update (initial raw) (.peek .input) raw
  let u := Function.update (Function.update s (.peek .input) (parameters mem inc ++ rest)) (.peek .prefix) pref
  let z := Function.update (Function.update u (.peek .input) (Evaluator.InputBank.fieldBits inc ++ rest))
    (counter .memory) (List.replicate (TapeWord.value mem) true)
  have c : copyInput.Runs (5*raw.length+2) (initial raw) s := by
    have h := prependCopy_runs (Port.cut .input) (.peek .input) .scratch
      (by decide) (by decide) (by decide) (initial raw) rfl
    simpa [copyInput, initial, s] using h
  have p : readPrefix.Runs (10*table.length+6) s u := by
    have src := InputReader.prefixRoutine_runs (s ∘ Port.peek) table (parameters mem inc ++ rest)
      (by simp [s, raw, pref, List.append_assoc]) rfl rfl rfl
    apply (FiniteRoutine.ofRoutine InputReader.prefixRoutine).runs_onPorts_framed
      (by decide : Function.Injective Port.peek) src
    · exact fun _ => rfl
    · intro k; cases k <;> rfl
    · intro k hk
      simp [u, Function.update_of_ne (fun e => hk .input e.symm), Function.update_of_ne (fun e => hk .prefix e.symm)]
  obtain ⟨t₁, ht₁, a⟩ := readLength_runs .memory u mem (Evaluator.InputBank.fieldBits inc ++ rest)
    (by simp [u, parameters, List.append_assoc]) rfl rfl rfl rfl
  obtain ⟨t₂, ht₂, b⟩ := readLength_runs .routing z inc rest rfl rfl rfl rfl rfl
  have out : Function.update (Function.update z (.peek .input) rest) (counter .routing)
        (List.replicate (TapeWord.value inc) true) =
      prepared raw pref rest (TapeWord.value mem) (TapeWord.value inc) := by
    funext k; rcases k with k | k | _ | _ | _ <;> first | cases k <;> rfl | rfl
  rw [out] at b
  refine ⟨_, by omega, (c.followedBy p).followedBy (a.followedBy b)⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeInput.lean
section

/-! # Extracting all input-memory bits from a team processor tape

The literal (including the processor's own machine prefix), exterior inputs and any extra
pins initialize successive RAM addresses. Interior routing bits follow them and go to
a separate stack. The final physical padding must be zero. The cut lengths are decoded
from pinned binary public parameters in the literal and the cutter operates on the
original complete tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader

/-- After the two public counters have been decoded, separate the whole RAM initialization
stream and the interior routing bits. Finally scan the remaining input as zero padding. -/
def cutData : FiniteRoutine Port :=
  (((FiniteRoutine.ofRoutine (InputReader.readField .header)).followedBy
    (FiniteRoutine.ofRoutine (InputReader.readField .incident))).followedBy
    (FiniteRoutine.ofRoutine InputReader.padding)).onPorts Port.cut

/-- Complete tape splitter, including the physical copy and public parameter reads. -/
def program : FiniteRoutine Port := header.followedBy cutData

/-- Final stacks keep the complete initialized data and the separate routing input, in their
original orders, as well as the peek parser's saved machine prefix and suffix. -/
def loaded (savedPrefix suffix data routing : List Bool) : Stacks Port
  | .peek .prefix => savedPrefix
  | .peek .input => suffix
  | .cut .header => data
  | .cut .incident => routing
  | _ => []

private theorem cut_runs (pref rest data routing : List Bool) (z : ℕ) :
    let raw := data ++ routing ++ List.replicate z false
    cutData.Runs (5*data.length+5*routing.length+2*z+5)
      (prepared raw pref rest data.length routing.length) (loaded pref rest data routing) := by
  intro raw
  let s := prepared raw pref rest data.length routing.length
  let a := fieldResult (s ∘ Port.cut) .header data (routing ++ List.replicate z false)
  let b := fieldResult a .incident routing (List.replicate z false)
  have first := readField_runs (s ∘ Port.cut) .header data (routing ++ List.replicate z false)
    (by simp [s, prepared, raw, List.append_assoc]) rfl rfl
  have second := readField_runs a .incident routing (List.replicate z false) rfl rfl rfl
  have last := padding_runs b z rfl
  let src := ((FiniteRoutine.ofRoutine (InputReader.readField .header)).followedBy
    (FiniteRoutine.ofRoutine (InputReader.readField .incident))).followedBy (FiniteRoutine.ofRoutine InputReader.padding)
  have run : src.Runs ((5*data.length+2)+(5*routing.length+2)+(2*z+1))
      (s ∘ Port.cut) (Function.update b .input []) :=
    (FiniteRoutine.Runs.followedBy (a := FiniteRoutine.ofRoutine (InputReader.readField .header))
      (b := FiniteRoutine.ofRoutine (InputReader.readField .incident)) first second).followedBy last
  change (src.onPorts Port.cut).Runs _ _ _
  rw [show 5*data.length+5*routing.length+2*z+5 = (5*data.length+2)+(5*routing.length+2)+(2*z+1) by omega]
  apply src.runs_onPorts_framed (by decide : Function.Injective Port.cut) run
  · exact fun _ => rfl
  · intro k
    cases k <;> simp [b, a, s, fieldResult, Field.output, Field.counter, prepared, loaded]
  · intro k hk
    rcases k with p | p | _ | _ | _
    · exact (hk p rfl).elim
    · cases p <;> rfl
    all_goals rfl

/-- Physical field order inside a processor's initialized RAM segment. Each exterior
field retains its own bit order; the last list gives the optional extra pins. -/
def inputData (literal : List Bool) (exterior : List (List Bool)) (pins : List Bool) : List Bool :=
  literal ++ exterior.flatten ++ pins

/-- On every data and routing assignment with pinned field lengths, the fixed machine
extracts exactly the four-field layout, checks the canonical trailing zeros, and returns
in time linear in the whole input and in the public width parameters. -/
theorem runs (table mem inc literalRest pins routing : List Bool)
    (exterior : List (List Bool)) (z : ℕ) :
    let pref := UniversalMachine.unary table.length ++ table
    let literal := pref ++ parameters mem inc ++ literalRest
    let data := inputData literal exterior pins
    let raw := data ++ routing ++ List.replicate z false
    let rest := literalRest ++ exterior.flatten ++ pins ++ routing ++ List.replicate z false
    TapeWord.value mem = data.length → TapeWord.value inc = routing.length →
      ∃ t ≤ 5*raw.length + 10*table.length + 12*(data.length+routing.length) +
        9*(mem.length+inc.length) + 2*z + 19,
      program.Runs t (initial raw) (loaded pref rest data routing) := by
  intro pref literal data raw rest hm hi
  obtain ⟨t, ht, run⟩ := header_runs table mem inc rest
  change t ≤ 5*(pref ++ parameters mem inc ++ rest).length + 10*table.length +
    7*(TapeWord.value mem + TapeWord.value inc) + 9*(mem.length+inc.length) + 14 at ht
  have hr : pref ++ parameters mem inc ++ rest = raw := by
    simp [raw, data, inputData, literal, rest, List.append_assoc]
  rw [hr, hm, hi] at ht run
  have cut := cut_runs pref rest data routing z
  exact ⟨_, by omega, run.followedBy cut⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeInputLayout.lean
section

/-! # Staging a full processor literal and its routing fields

Both cut lengths fit in `⌈log₂(n+1)⌉` bits at processor length `n`. The parser recovers
the complete prescribed memory segment, including its own program prefix and both length
fields. A following finite table emits exactly two canonical physical slots for each input
bit. Its named-port embedding retains all private parser state and the independent interior
routing bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP BurstRAM RAMTape RAMSerialization

/-- Public lengths occupy a fixed compact binary width determined by the processor input length. -/
def digits (n m : ℕ) : List Bool :=
  BurstRAM.wordBits (Fin.ofNat (2^(Nat.clog 2 (n+1))) m)

theorem digits_value {n m : ℕ} (hm : m ≤ n) : TapeWord.value (digits n m) = m := by
  simp only [digits, TapeWord.value_wordBits, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.lt_succ_of_le hm).trans_le (Nat.le_pow_clog (by decide) _))

/-- Bit count including both delimiters in the pinned compact length fields. -/
theorem length_parameters (n m i : ℕ) :
    (parameters (digits n m) (digits n i)).length = 4*Nat.clog 2 (n+1)+2 := by
  simp [parameters, digits, Evaluator.InputBank.length_fieldBits]
  omega

/-- The complete length-`n` tape, with a literal of length `t₀`, free residual literal
bits, exterior and pin data, routing input and canonical trailing zeros. -/
theorem run_layout (p : UniversalMachine.Program) (n t₀ : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool))
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2+free.length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let publicBits := parameters (digits n m) (digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ publicBits ++ free
    let data := inputData literal exterior pins
    let padding := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ padding
    raw.length = n ∧ literal.length = t₀ ∧ ∃ t ≤ 46*n+19,
      program.Runs t (initial raw)
        (loaded (UniversalMachine.programPrefix p) (free ++ exterior.flatten ++ pins ++ routing ++ padding) data routing) := by
  intro m publicBits literal data pad raw
  have hl : literal.length = t₀ := by simpa [literal, publicBits, length_parameters, Nat.add_assoc] using hf
  have hd : data.length = m := by simp [data, inputData, hl, m, Nat.add_assoc]
  have hr : raw.length = n := by simp only [raw, List.length_append, hd, pad, List.length_replicate]; omega
  have hm : TapeWord.value (digits n m) = data.length := (digits_value (by dsimp [m]; omega)).trans hd.symm
  have hi := digits_value (show routing.length ≤ n by omega)
  obtain ⟨t, ht, htape⟩ := runs (UniversalMachine.tableBits p) (digits n m) (digits n routing.length)
    free pins routing exterior (n-(m+routing.length)) hm hi
  have htab : (UniversalMachine.tableBits p).length ≤ n := by
    have hh : (UniversalMachine.tableBits p).length ≤ (UniversalMachine.programPrefix p).length := by
      simp [UniversalMachine.programPrefix]
    omega
  have hbits : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  change t ≤ 5*raw.length + 10*(UniversalMachine.tableBits p).length + 12*(data.length+routing.length) +
    9*((digits n m).length+(digits n routing.length).length) + 2*(n-(m+routing.length)) + 19 at ht
  simp only [digits, length_wordBits, hr, hd] at ht
  exact ⟨hr, hl, t, by dsimp [m] at *; omega, htape⟩

/-- Processor ports for the input parser and the physical record emitter. -/
abbrev InitPort := Port ⊕ TeamTapeInputEmit.Port

/-- The emitter consumes the actual extracted header. Its other ports hold the staged
address cursor and the growing physical sorting buffer. -/
def emitPort : TeamTapeInputEmit.Port → InitPort
  | .bits => .inl (.cut .header)
  | k => .inr k

private theorem emitPort_inj : Function.Injective emitPort := by
  intro i j h
  cases i <;> cases j <;> simp_all [emitPort]

/-- The joined fixed input splitter and initialization-pair emitter. -/
def parserAndEmitter : FiniteRoutine InitPort :=
  (program.onPorts Sum.inl).followedBy (TeamTapeInputEmit.program.onPorts emitPort)

/-- A staged record buffer and cursor suffice on entry; the emitter's bit port is wired
directly to the output of the parser. Each initialization record is then appended and
the interior routing stack is kept bit for bit. -/
theorem initialize_runs {w H a : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program) (n t₀ : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool))
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2+free.length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n)
    (s : Stacks TeamTapeInputEmit.Port) (rs : List (WordRecord w))
    (ready : TeamTapeInputEmit.Ready hw H a [] rs s) :
    let m := t₀+exterior.flatten.length+pins.length
    let publicBits := parameters (digits n m) (digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ publicBits ++ free
    let data := inputData literal exterior pins
    let padding := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ padding
    2*(a+data.length) ≤ 2^w → rs.length+2*data.length ≤ 4*H →
      ∃ t out, t ≤ 46*n+19 + TeamTapeInputEmit.budget w data.length ∧
        parserAndEmitter.Runs t (Sum.elim (initial raw) s) out ∧
        TeamTapeInputEmit.Ready hw H (a+data.length) []
          (rs ++ TeamTapeInputEmit.records w a data) (out ∘ emitPort) ∧
        out (.inl (.cut .incident)) = routing := by
  intro m publicBits literal data pad raw fits cap
  obtain ⟨_, _, t, ht, hr⟩ := run_layout p n t₀ free pins routing exterior hf hsize
  let u := loaded (UniversalMachine.programPrefix p) (free ++ exterior.flatten ++ pins ++ routing ++ pad) data routing
  let mid : Stacks InitPort := Sum.elim u s
  have parse : (program.onPorts Sum.inl).Runs t (Sum.elim (initial raw) s) mid := by
    apply program.runs_onPorts_framed Sum.inl_injective hr
    · exact fun _ => rfl
    · exact fun _ => rfl
    · rintro (k | k) hk
      · exact (hk k rfl).elim
      · rfl
  have r : TeamTapeInputEmit.Ready hw H a data rs (mid ∘ emitPort) :=
    ⟨rfl, ready.cursor, ready.buffer, ready.fields⟩
  obtain ⟨k, v, hk, hrun, hout⟩ := TeamTapeInputEmit.runs r fits cap
  let out := installStacks emitPort mid v
  have hstart : installStacks emitPort mid (mid ∘ emitPort) = mid :=
    installStacks_eq emitPort_inj mid _ (fun _ => rfl)
  have emit := TeamTapeInputEmit.program.runs_onPorts emitPort_inj mid hrun
  rw [hstart] at emit
  have he : out ∘ emitPort = v := funext fun k => installStacks_at emitPort_inj mid v k
  exact ⟨_, out, Nat.add_le_add ht hk, parse.followedBy emit, he ▸ hout,
    installStacks_outside mid v (fun k => by cases k <;> simp [emitPort])⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelInterpretedGate.lean
section

/-! # Retaining shared operands in arbitrary target rings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Interpreted

open VPVNP

variable {R σ A : Type*} [Ring A] {n m : ℕ} (s : R → A) (x : σ → A)

/-- A value in the target ring is available as an input, scalar, or gate output. -/
def HasWire (p : Program R σ n) (f : A) : Prop :=
  ∃ r : Ref R σ n, r.read s x (p.run s x) = f

/-- Every operand of the first program can be reused in the second. -/
def Preserves (p : Program R σ n) (q : Program R σ m) : Prop :=
  ∀ f, HasWire s x p f → HasWire s x q f

/-- Scalars are free circuit inputs. -/
theorem hasWire_const (p : Program R σ n) (a : R) : HasWire s x p (s a) :=
  ⟨.const a, rfl⟩

/-- Variables are free circuit inputs. -/
theorem hasWire_var (p : Program R σ n) (a : σ) : HasWire s x p (x a) :=
  ⟨.var a, rfl⟩

/-- Appending a binary operation retains all old operands and produces its result. -/
theorem append_binary (p : Program R σ n) (op : BinOp) {a b : A}
    (ha : HasWire s x p a) (hb : HasWire s x p b) :
    ∃ q : Program R σ (n+1), Preserves s x p q ∧ HasWire s x q (op.apply a b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  refine ⟨p.snoc op u v, ?_, .gate (Fin.last _), ?_⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨r.reindex Fin.castSucc, ?_⟩
    cases r <;> simp [Ref.reindex, Ref.read, Program.run]
  · simp [Ref.read, Program.run]

/-- Produce a finite sequence of operands at bounded cost per operand. Every operand is
available for all subsequent steps. -/
theorem extend_fin (p : Program R σ n) (k t : ℕ) (f : ℕ → A)
    (step : ∀ {m} (q : Program R σ m), Preserves s x p q → ∀ i < k,
      ∃ l ≤ m+t, ∃ r : Program R σ l, Preserves s x q r ∧ HasWire s x r (f i)) :
    ∃ l ≤ n+k*t, ∃ r : Program R σ l, Preserves s x p r ∧ ∀ i < k, HasWire s x r (f i) := by
  induction k with
  | zero => exact ⟨n, by simp, p, fun _ h => h, by simp⟩
  | succ k ih =>
    obtain ⟨l, hl, q, hpq, hq⟩ := ih (fun r h i hi => step r h i (by omega))
    obtain ⟨l', hl', r, hqr, hr⟩ := step q hpq k (by omega)
    refine ⟨l', ?_, r, fun g h => hqr g (hpq g h), ?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact hqr _ (hq i h)
      · exact hr

/-- Accumulating a sum of products costs two gates per term and retains the input wires. -/
theorem append_sum_products {ι : Type*} (p : Program R σ n) (T : Finset ι)
    (hz : HasWire s x p 0) (a b : ι → A) (ha : ∀ i ∈ T, HasWire s x p (a i))
    (hb : ∀ i ∈ T, HasWire s x p (b i)) :
    ∃ l ≤ n + 2 * T.card, ∃ q : Program R σ l, Preserves s x p q ∧
      HasWire s x q (∑ i ∈ T, a i * b i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨n, by simp, p, fun _ h => h, by simpa using hz⟩
  | @insert i T hi ih =>
    obtain ⟨l, hl, q, hpq, hsum⟩ := ih
      (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    obtain ⟨r, hqr, hmul⟩ := append_binary s x q .mul
      (hpq _ (ha i (Finset.mem_insert_self ..))) (hpq _ (hb i (Finset.mem_insert_self ..)))
    obtain ⟨r', hrr', hplus⟩ := append_binary s x r .add hmul (hqr _ hsum)
    refine ⟨l + 1 + 1, ?_, r', fun f hf => hrr' f (hqr f (hpq f hf)), ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · rw [Finset.sum_insert hi]
      exact hplus

end Interpreted

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelGateExtension.lean
section

/-! # Extending a circuit while retaining its available operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Homogenize

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n m : ℕ}

/-- A formal polynomial is already available as an input, scalar, or gate output. -/
def HasWire (p : Program R σ n) (f : MvPolynomial σ R) : Prop :=
  ∃ r : Ref R σ n, r.read C X (p.run C X) = f

/-- Every operand of the first program can be reused in the second. -/
def Preserves (p : Program R σ n) (q : Program R σ m) : Prop :=
  ∀ f, HasWire p f → HasWire q f

/-- Scalars are free circuit inputs. -/
theorem hasWire_const (p : Program R σ n) (a : R) : HasWire p (C a) :=
  ⟨.const a, rfl⟩

/-- Variables are free circuit inputs. -/
theorem hasWire_var (p : Program R σ n) (x : σ) : HasWire p (X x) :=
  ⟨.var x, rfl⟩

/-- Appending a binary operation retains all old operands and produces its result. -/
theorem append_binary (p : Program R σ n) (op : BinOp) {a b : MvPolynomial σ R}
    (ha : HasWire p a) (hb : HasWire p b) :
    ∃ q : Program R σ (n+1), Preserves p q ∧ HasWire q (op.apply a b) :=
  Interpreted.append_binary C X p op ha hb

/-- Produce a finite sequence of operands at bounded cost per operand. Every operand is
available for all subsequent steps. -/
theorem extend_fin (p : Program R σ n) (k t : ℕ) (f : ℕ → MvPolynomial σ R)
    (step : ∀ {m} (q : Program R σ m), Preserves p q → ∀ i < k,
      ∃ l ≤ m+t, ∃ r : Program R σ l, Preserves q r ∧ HasWire r (f i)) :
    ∃ l ≤ n+k*t, ∃ r : Program R σ l, Preserves p r ∧ ∀ i < k, HasWire r (f i) :=
  Interpreted.extend_fin C X p k t f step

end Homogenize

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelHomogenizeGate.lean
section

/-! # Homogenization of a multiplication gate

For degree `k` there are `k + 1` possible degree splits. Reading already computed
components through their gate references, one multiplication and one addition per
split suffice to accumulate the product component in any characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Homogenize

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n : ℕ}

/-- Accumulating a sum of products costs two gates per term and retains the input wires. -/
theorem append_sum_products {ι : Type*} (p : Program R σ n) (s : Finset ι)
    (a b : ι → MvPolynomial σ R) (ha : ∀ i ∈ s, HasWire p (a i))
    (hb : ∀ i ∈ s, HasWire p (b i)) :
    ∃ l ≤ n + 2 * s.card, ∃ q : Program R σ l, Preserves p q ∧
      HasWire q (∑ i ∈ s, a i * b i) :=
  Interpreted.append_sum_products C X p s (by simpa only [map_zero] using Interpreted.hasWire_const C X p 0) a b ha hb

/-- One degree component of a product costs at most two gates per degree split.
Every existing reference survives the extension, including the components of both inputs. -/
theorem append_product_component (p : Program R σ n) (k : ℕ) {a b : MvPolynomial σ R}
    (ha : ∀ i ≤ k, HasWire p (homogeneousComponent i a))
    (hb : ∀ i ≤ k, HasWire p (homogeneousComponent i b)) :
    ∃ l ≤ n + 2 * (k + 1), ∃ q : Program R σ l, Preserves p q ∧
      HasWire q (homogeneousComponent k (a * b)) := by
  rw [homogeneousComponent_mul]
  simpa only [Finset.Nat.card_antidiagonal] using
    append_sum_products p (Finset.antidiagonal k) (fun ij => homogeneousComponent ij.1 a)
      (fun ij => homogeneousComponent ij.2 b)
      (fun ij hij => ha ij.1 ((Finset.mem_antidiagonal.mp hij) ▸ Nat.le_add_right ..))
      (fun ij hij => hb ij.2 ((Finset.mem_antidiagonal.mp hij) ▸ Nat.le_add_left ..))

end Homogenize

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamClockedProgram.lean
section

/-! # The signed local processor clock on every physical input

The program measures the length of its own literal input, builds a unary clock, and then
executes the signed stack validator. It rejects if the clock expires. Even malformed inputs
cannot evade this clock. The input length and the fuel are computed inside the machine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamClocked

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

/-- Separate original validator stacks, unary arithmetic stacks, and input-reader scratch. -/
inductive Port (K : Type) where
  | user (p : K)
  | tally (p : SiteFuel.Port)
  | reader (p : InputPort)
  deriving DecidableEq, Fintype

variable {K Q : Type} [DecidableEq K]

private def readerPort (input : K) : InputPort → Port K
  | .input => .user input
  | .size => .tally .length
  | p => .reader p

omit [DecidableEq K] in
private theorem reader_inj (input : K) : Function.Injective (readerPort input) := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [readerPort]

private def guardPort : (K ⊕ Unit) → Port K
  | .inl p => .user p
  | .inr _ => .tally .fuel

omit [DecidableEq K] in
private theorem guard_inj : Function.Injective (guardPort (K := K)) := by
  rintro (p | ⟨⟩) (r | ⟨⟩) <;> simp [guardPort]

/-- Fixed length measurement and unary power routine preceding the validator. -/
def startup (input : K) (u : ℕ) : FiniteRoutine (Port K) :=
  ((FiniteRoutine.ofRoutine InputReader.lengthRoutine).onPorts (readerPort input)).followedBy
    ((FiniteRoutine.ofRoutine (SiteFuel.program u).code).onPorts Port.tally)

/-- Exact number of stack instructions used to construct the clock from the input. -/
def prepSteps (u n : ℕ) : ℕ := 5*n + 2 + (SiteFuel.program u).work (SiteFuel.initial n 0 0)

private def prepared (input : K) (u : ℕ) (raw : Word) : Stacks (Port K) :=
  Function.update (Function.update (labeledInput (Port.user input) raw) (.tally .length)
    (List.replicate raw.length true)) (.tally .fuel) (List.replicate (raw.length^u) true)

private theorem startup_runs (input : K) (u : ℕ) (raw : Word) :
    (startup input u).Runs (prepSteps u raw.length) (labeledInput (Port.user input) raw) (prepared input u raw) := by
  let s := labeledInput (Port.user input) raw
  let mid := Function.update s (.tally .length) (List.replicate raw.length true)
  let small := labeledInput InputPort.input raw
  have pre := InputReader.lengthRoutine_runs small (by simp [small, labeledInput])
  have hpre : ((FiniteRoutine.ofRoutine InputReader.lengthRoutine).onPorts (readerPort input)).Runs
      (5*raw.length+2) s mid := by
    apply FiniteRoutine.runs_onPorts_framed _ (reader_inj input) (h := pre)
    · intro k; cases k <;> simp [readerPort, s, small, labeledInput]
    · intro k; cases k <;> simp [readerPort, mid, s, small, labeledInput]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .size)) ..
  have pow := SiteFuel.runs raw.length 0 0 u
  have hpow : ((FiniteRoutine.ofRoutine (SiteFuel.program u).code).onPorts Port.tally).Runs
      ((SiteFuel.program u).work (SiteFuel.initial raw.length 0 0)) mid (prepared input u raw) := by
    apply FiniteRoutine.runs_onPorts_framed _ (fun _ _ => Port.tally.inj) (h := pow)
    · intro k; cases k <;> simp [mid, s, labeledInput, Tally.encode, SiteFuel.initial]
    · intro k; cases k <;> simp [prepared, labeledInput, Tally.encode, SiteFuel.initial, SiteFuel.result, SiteFuel.powered]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .fuel)) ..
  exact hpre.followedBy hpow

/-- The measured-clock control starts in its deterministic prefix and then follows the
original branching validator, consuming one guard bit per original instruction. -/
def code (input : K) (u : ℕ) (src : StackCode K Q) (start : Q) :
    StackCode (Port K) ((startup input u).State ⊕ TeamGuard.Phase Q)
  | .inl q => ((startup input u).body.code q).rename id
      (Option.elim · (.inr (.check start)) Sum.inl)
  | .inr q => (TeamGuard.code src q).rename guardPort Sum.inr

/-- The sign is read only at the validator's own accepting instruction. -/
def negative (input : K) (u : ℕ) (neg : Q → Bool) : (startup input u).State ⊕ TeamGuard.Phase Q → Bool :=
  Sum.elim (fun _ => false) (TeamGuard.negative neg)

private theorem startup_linked (input : K) (u : ℕ) (src : StackCode K Q) (start : Q) (raw : Word) :
    StackRuns (code input u src start) (prepSteps u raw.length) (.inl (startup input u).body.entry)
      (labeledInput (Port.user input) raw) (.inr (.check start)) (prepared input u raw) := by
  let label (z : Option (startup input u).State) : (startup input u).State ⊕ TeamGuard.Phase Q := z.elim (.inr (.check start)) Sum.inl
  have row (q) (hc : ((startup input u).body.standalone q).returns = false) :
      code input u src start (label q) = ((startup input u).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  let base := labeledInput (Port.user input) raw
  have eqs (s : Stacks (Port K)) : installStacks id base s = s := by
    funext i; exact installStacks_at Function.injective_id base s i
  simpa only [eqs, label, Option.elim_some, Option.elim_none] using (startup_runs input u raw).lift id Function.injective_id label base row

/-- The fixed input-measuring machine halts on every string. Its path value is the original
validator's signed count at exactly `raw.length^u` steps, even when the latter times out. -/
theorem stack_run (input : K) (u : ℕ) (src : StackCode K Q) (neg : Q → Bool) (start : Q) (raw : Word) :
    let T := 2 * raw.length^u + 2 + prepSteps u raw.length
    let P := code input u src start
    let q := Sum.inl (startup input u).body.entry
    let s := labeledInput (Port.user input) raw
    StopsWithin P T q s ∧ TeamStack.paths P (negative input u neg) T q s =
      TeamStack.paths src neg (raw.length^u) start (labeledInput input raw) := by
  intro T P q s
  let sz := raw.length^u
  let data := labeledInput input raw
  let base := prepared input u raw
  have hbase : installStacks guardPort base (TeamGuard.bank data sz) = base := by
    apply installStacks_eq guard_inj
    rintro (p | ⟨⟩) <;> simp [base, data, sz, prepared, guardPort, TeamGuard.bank, labeledInput]
  have ⟨hs, hv⟩ := TeamGuard.executes src neg start data sz
  have hst := (stopsWithin_lift (target := P) guardPort guard_inj Sum.inr base (fun _ => rfl)
    (2*sz+2) (.check start) (TeamGuard.bank data sz)).mpr hs
  have hval := TeamGuard.paths_lift (target := P) (neg := TeamGuard.negative neg) (neg' := negative input u neg)
    guardPort guard_inj Sum.inr base (fun _ => rfl) (fun _ => rfl) (2*sz+2) (.check start) (TeamGuard.bank data sz)
  rw [hbase] at hst hval
  have prep := startup_linked input u src start raw
  exact ⟨(prep.stopsWithin_iff (2*sz+2)).mpr hst,
    (TeamGuard.runs_paths prep (negative input u neg) (2*sz+2)).trans (hval.trans hv)⟩

/-- The complete startup, timeout checks, and quadratic two-tape compilation fit the
actual `n^100` coefficient clock. The length threshold may depend on the fixed stack bank. -/
theorem eventually_tape_clock (ports u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100) :
    ∀ᶠ n : ℕ in atTop, let T := 2*n^u + 2 + prepSteps u n
      T * (6*(n+ports+T)+4) ≤ n^100 := by
  let c := (26*u+113)*2^(u+1)
  filter_upwards [eventually_ge_atTop (max 28 (max ports (c+11)))] with n hn
  have hn28 := (le_max_left ..).trans hn
  have hports := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hc := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have hn1 : 1 ≤ n := by omega
  let B := n^(u+1)
  have hBn : n ≤ B := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hBu : n^u ≤ B := Nat.pow_le_pow_right hn1 (Nat.le_succ u)
  have hp := SiteFuel.work_le n 0 0 u hu (Nat.zero_le _) (Nat.zero_le _)
  have hm : (n+1)^(u+1) ≤ (2*n)^(u+1) := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at hm
  have hh := hp.trans (Nat.mul_le_mul_left (26*u+113) hm)
  rw [← Nat.mul_assoc] at hh
  change _ ≤ c*B at hh
  let T := 2*n^u+2+prepSteps u n
  have hT : T ≤ n^(u+2) := calc
    _ ≤ (c+11)*B := by dsimp only [T, prepSteps]; rw [Nat.add_mul]; omega
    _ ≤ n*B := Nat.mul_le_mul_right _ hc
    _ = _ := (Nat.pow_succ' ..).symm
  have hBig : n ≤ n^(u+2) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  change T * (6*(n+ports+T)+4) ≤ _
  calc
    _ ≤ n^(u+2)*(28*n^(u+2)) := Nat.mul_le_mul hT (by omega)
    _ = 28*n^(2*(u+2)) := by rw [Nat.mul_comm 2 (u+2), pow_mul]; ring
    _ ≤ n*n^(2*(u+2)) := Nat.mul_le_mul_right _ hn28
    _ = n^(2*(u+2)+1) := (Nat.pow_succ' ..).symm
    _ ≤ n^100 := Nat.pow_le_pow_right hn1 hexp

variable [Fintype K] [Fintype Q]

/-- Literal signed universal program that measures its own input and clocks the validator. -/
noncomputable def machine (input : K) (u : ℕ) (src : StackCode K Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamStack.machine (labeledCode (Port.user input) (code input u src start)) (negative input u neg)
    (.inl (startup input u).body.entry)

/-- Every sufficiently long input carrying this single program, including malformed
validator payloads, returns exactly the `n^u`-step signed source computation. -/
theorem eventually_prefix_value (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K Q) (neg : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (machine input u src neg start) ++ payload
      raw.length = n → signedCount raw.get = TeamStack.paths src neg (n^u) start (labeledInput input raw) := by
  filter_upwards [eventually_tape_clock (Fintype.card (Port K)+1) u hu hexp] with n clock
  intro payload raw hlen
  let T := 2*raw.length^u+2+prepSteps u raw.length
  have ⟨hs, hv⟩ := stack_run input u src neg start raw
  have h := TeamGuard.prefix_named (Port.user input) (code input u src start) (negative input u neg)
    (.inl (startup input u).body.entry) payload T hs
  change T * (6 * (raw.length + (Fintype.card (Port K)+1) + T) + 4) ≤ raw.length^100 → _ at h
  exact (h (by simpa only [T, hlen] using clock)).trans (by rw [← hlen]; exact hv)

end TeamClocked

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteOutputStack.lean
section

/-! # Field weights of elementary stack executions

A finite stack program may select its accepting weight from the final control
label. Counts of individual field values are recovered over the integers,
before reduction to the coefficient field. This transports the clock and
named-register proofs also in characteristic two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine
open scoped BigOperators

variable {K Q F : Type*} [DecidableEq K] [Field F]

/-- Field-valued accepting leaves of the bounded stack computation. -/
def paths (c : StackCode K Q) (weight : Q → F) : ℕ → Q → Stacks K → F
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => paths c weight t r (Function.update s k (b :: s k))
    | .pop k f => paths c weight t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => paths c weight t r s
    | .choose l r => paths c weight t l s + paths c weight t r s
    | .halt b => if b then weight q else 0

private def count (c : StackCode K Q) (test : Q → Bool) : ℕ → Q → Stacks K → ℕ
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => count c test t r (Function.update s k (b :: s k))
    | .pop k f => count c test t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => count c test t r s
    | .choose l r => count c test t l s + count c test t r s
    | .halt b => (b && test q).toNat

private theorem sign_difference (c : StackCode K Q) (test : Q → Bool) (t : ℕ)
    (q : Q) (s : Stacks K) :
    TeamStack.paths c (fun _ => false) t q s - TeamStack.paths c test t q s =
      2 * (count c test t q s : ℤ) := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [TeamStack.paths, count, hc] using ih _ _
    | choose l r =>
      simp only [TeamStack.paths, count, hc, Nat.cast_add]
      linarith only [ih l s, ih r s]
    | halt b => cases b <;> cases h : test q <;> simp [TeamStack.paths, count, hc, h, TeamTape.haltWeight]

private theorem paths_eq_count_sum [Fintype F] [DecidableEq F] (c : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths c w t q s = ∑ v : F, (count c (fun r => decide (w r = v)) t q s : F) * v := by
  induction t generalizing q s with
  | zero => simp [paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [paths, count, hc] using ih _ _
    | choose l r =>
      simp only [paths, count, hc, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih]
    | halt b =>
      cases b <;> simp [paths, count, hc, Bool.toNat, ite_mul]

/-- Relabeling a stack bank and its finite control preserves the field value with
arbitrary accepting weights. -/
theorem paths_lift {L R : Type*} [DecidableEq L] {src : StackCode K Q} {target : StackCode L R}
    {w : Q → F} {w' : R → F} (ports : K → L) (hp : Function.Injective ports)
    (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hv : ∀ q, w' (labels q) = w q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths target w' t (labels q) (installStacks ports base s) = paths src w t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [paths, hc, paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hv]

variable {Port State : Type} [DecidableEq Port]

/-- Clock machinery returns zero at all its own states. The accepting source label
carries the original field weight. -/
def clockWeight (input : Port) (u : ℕ) (w : State → F) :
    (TeamClocked.startup input u).State ⊕ TeamGuard.Phase State → F
  | .inr (.execute q) => w q
  | _ => 0

/-- The named clock wrapper produces the genuine field-valued sum at the chosen
source fuel limit, even for malformed physical inputs. -/
theorem clock_value [Fintype F] (input : Port) (u : ℕ) (src : StackCode Port State)
    (w : State → F) (start : State) (raw : Word) :
    let T := 2 * raw.length^u + 2 + TeamClocked.prepSteps u raw.length
    let P := TeamClocked.code input u src start
    let q := Sum.inl (TeamClocked.startup input u).body.entry
    let s := StackCompiler.labeledInput (TeamClocked.Port.user input) raw
    paths P (clockWeight input u w) T q s =
      paths src w (raw.length^u) start (StackCompiler.labeledInput input raw) := by
  classical
  intro T P q s
  have test (neg : State → Bool) : TeamStack.paths P (TeamClocked.negative input u neg) T q s =
      TeamStack.paths src neg (raw.length^u) start (StackCompiler.labeledInput input raw) :=
    (TeamClocked.stack_run input u src neg start raw).2
  have hzero : TeamClocked.negative input u (fun _ : State => false) = fun _ => false := by
    funext z
    rcases z with _ | (_ | _ | _) <;> rfl
  rw [paths_eq_count_sum, paths_eq_count_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 ≠ v := Ne.symm hv
  let neg := fun z => decide (w z = v)
  have hneg : TeamClocked.negative input u neg = fun z => decide (clockWeight input u w z = v) := by
    funext z
    rcases z with _ | (_ | _ | _) <;> simp [TeamClocked.negative, TeamGuard.negative, clockWeight, neg, hv']
    exact decide_eq_decide.mpr Iff.rfl
  have htotal := test (fun _ => false)
  rw [hzero] at htotal
  have htest := test neg
  rw [hneg] at htest
  have h₁ := sign_difference P (fun z => decide (clockWeight input u w z = v)) T q s
  have h₂ := sign_difference src neg (raw.length^u) start (StackCompiler.labeledInput input raw)
  have hcount : count P (fun z => decide (clockWeight input u w z = v)) T q s =
      count src neg (raw.length^u) start (StackCompiler.labeledInput input raw) := by omega
  rw [hcount]

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteOutputClock.lean
section

/-! # Running a fixed field-valued stack validator on its own literal prefix

The universal processor writes the whole field code at each accepting leaf.
That fixed extra cost is reserved once on a path, after the simulated stack
instructions. The named validator still enforces its prescribed fuel bound
on every input, including malformed metadata and padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {k : ℕ} {Q F : Type*} [Fintype Q] [Field F] [Fintype F]

/-- An accepting state in the ready phase supplies its value to the finite-field writer. -/
def phaseWeight (w : Q → F) : Phase k Q → F
  | .ready q => w q
  | _ => 0

/-- Literal tape table for the elementary field-valued stack interpreter. -/
noncomputable abbrev machine (code : StackCode (Fin k) Q) (w : Q → F) (start : Q) : Program :=
  FieldTape.machine (.ready start) (rows code) (phaseWeight w)

private noncomputable abbrev physical (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) : F :=
  FieldTape.value (.ready start) (rows code) (phaseWeight w) ticks (.ready q)
    (tapeList (packed s)) (tapeList [])

private theorem physical_step (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    {t B ticks : ℕ} {q s r s'} (step : StackStep code q s r s') (size : (packed s).length+t+1 ≤ B)
    (clock : (t+1)*(6*B+4)+Fintype.card F ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4)+Fintype.card F ≤ left →
      physical code w start left r s' = paths code w t r s') :
    physical code w start ticks q s = paths code w t r s' := by
  obtain ⟨d, hd, run⟩ := step_run code step
  have grow := step_size code step
  have bound : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at clock
  have he : ticks - d + d = ticks := by omega
  have hr := FieldTape.runs_value run (.ready start) (phaseWeight w) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- Under the physical clock including the field-code trailer, every accepting stack
path has its prescribed field weight in the literal program. -/
theorem physical_eq (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (size : (packed s).length+t ≤ B)
    (clock : t*(6*B+4)+Fintype.card F ≤ ticks) :
    FieldTape.value (.ready start) (rows code) (phaseWeight w) ticks (.ready q)
      (tapeList (packed s)) (tapeList []) = paths code w t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.push h) (by omega) clock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.pop h) (by omega) clock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.goto h) (by omega) clock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [FieldTape.value_step _ _ _ _ _ _ _ (by omega)]
      simp only [rows, h, FieldTape.after, update_stay, paths]
      exact congrArg₂ (· + ·) (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [FieldTape.value_step _ _ _ _ _ _ _ (by omega)]
      simp only [rows, h, FieldTape.after, phaseWeight, paths]

/-- The one-hot output is evaluated on a machine that includes its own transition table
in the word it reads. -/
theorem prefix_value (code : StackCode (Fin (k+1)) Q) (w : Q → F) (start : Q)
    (payload : Word) (T : ℕ) :
    let raw := programPrefix (machine code w start) ++ payload
    StopsWithin code T start (inputStacks raw) →
    T * (6*(raw.length+(k+1)+T)+4)+Fintype.card F ≤ raw.length^100 →
      FPath.U F raw.get = paths code w T start (inputStacks raw) := by
  intro raw stops clock
  rw [FieldTape.initial_value]
  have ht : tapeList (packed (inputStacks (k := k) raw)) = Turing.Tape.mk₁ (raw.map fun b => if b then 2 else 1) := by
    rw [packed_input]
    exact congrArg (fun r => Turing.Tape.mk' (Turing.ListBlank.mk []) r)
      (show Turing.ListBlank.mk (raw.map bit ++ List.replicate (k+1) 0) = Turing.ListBlank.mk (raw.map bit) from
        Quotient.sound (Or.inr ⟨k+1,rfl⟩))
  change FieldTape.value (.ready start) (rows code) (phaseWeight w) (raw.length^100) (.ready start)
    (Turing.Tape.mk₁ (raw.map fun b => if b then 2 else 1)) (tapeList []) = _
  rw [← ht]
  exact physical_eq code w start T start (inputStacks raw) (raw.length+(k+1)+T)
    (raw.length^100) stops (by simp [packed_input]) clock

variable {K S : Type} [Fintype K] [DecidableEq K] [Fintype S]

/-- The named-port validator embeds into the elementary tape interpreter with the same
input word, path weights and accepting multiplicities. -/
theorem prefix_named (input : K) (code : StackCode K S) (w : S → F) (start : S)
    (payload : Word) (T : ℕ) :
    let raw := programPrefix (machine (labeledCode input code) w start) ++ payload
    StopsWithin code T start (labeledInput input raw) →
    T*(6*(raw.length+(Fintype.card K+1)+T)+4)+Fintype.card F ≤ raw.length^100 →
      FPath.U F raw.get = paths code w T start (labeledInput input raw) := by
  intro raw stops clock
  have h := (stopsWithin_lift (target := labeledCode input code) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have hp := paths_lift (target := labeledCode input code) (w := w) (w' := w) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) (fun _ => rfl) T start (labeledInput input raw)
  rw [installedInput] at h hp
  exact (prefix_value (labeledCode input code) w start payload T h clock).trans hp

/-- The fixed program that installs the length-dependent source fuel before the interpreter. -/
noncomputable def clockedMachine (input : K) (u : ℕ) (src : StackCode K S) (w : S → F) (start : S) : Program :=
  machine (labeledCode (TeamClocked.Port.user input) (TeamClocked.code input u src start))
    (clockWeight input u w) (.inl (TeamClocked.startup input u).body.entry)

/-- All sufficiently long physical inputs carrying this one prefix return the field-valued
source path sum with exactly the advertised source clock. The threshold is independent of
the number of processors, links and all payload values. -/
theorem eventually_prefix_value (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K S) (w : S → F) (start : S) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (clockedMachine input u src w start) ++ payload
      raw.length = n → FPath.U F raw.get = paths src w (n^u) start (labeledInput input raw) := by
  let ports := Fintype.card (TeamClocked.Port K)+1
  filter_upwards [TeamClocked.eventually_tape_clock (ports+Fintype.card F) u hu hexp] with n hclock
  intro payload raw hlen
  let T := 2*raw.length^u+2+TeamClocked.prepSteps u raw.length
  have ⟨hs,_⟩ := TeamClocked.stack_run input u src (fun _ => false) start raw
  have hv := clock_value input u src w start raw
  have h := prefix_named (TeamClocked.Port.user input) (TeamClocked.code input u src start)
    (clockWeight input u w) (.inl (TeamClocked.startup input u).body.entry) payload T hs
  change T*(6*(raw.length+ports+T)+4)+Fintype.card F ≤ raw.length^100 → _ at h
  rw [← hlen] at hclock ⊢
  change T*(6*(raw.length+(ports+Fintype.card F)+T)+4) ≤ raw.length^100 at hclock
  have ht : 1 ≤ T := by dsimp [T]; omega
  have hcard := Nat.mul_le_mul_right (Fintype.card F) ht
  rw [one_mul] at hcard
  exact (h (le_trans (by nlinarith only [hcard]) hclock)).trans hv

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteOutputProduct.lean
section

/-! # Local field multipliers in the finite-field processors

A fixed finite field is held in the finite control. Each local table lookup
can multiply the accumulator by the element attached to its selected control
label. Compiling the accumulator preserves the instruction count, and the
literal one-hot field machine realizes the resulting path products.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

/-- Sum of the products of local field weights on the accepting paths. -/
def productPaths (c : StackCode K Q) (factor terminal : Q → F) : ℕ → Q → Stacks K → F
  | 0, _, _ => 0
  | t+1, q, s => factor q * (match c q with
    | .push k b r => productPaths c factor terminal t r (Function.update s k (b :: s k))
    | .pop k f => productPaths c factor terminal t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => productPaths c factor terminal t r s
    | .choose l r => productPaths c factor terminal t l s + productPaths c factor terminal t r s
    | .halt b => if b then terminal q else 0)

/-- The field accumulator uses one of finitely many control states. Its numbering
works for fields in any type universe. -/
abbrev ProductState (Q : Type) (F : Type*) [Fintype F] := Q × Fin (Fintype.card F)

/-- Each transition carries its running product into the following control label. -/
noncomputable def productCode (c : StackCode K Q) (factor : Q → F) : StackCode K (ProductState Q F) :=
  fun x => (c x.1).rename id
    (fun q => (q, Fintype.equivFin F ((Fintype.equivFin F).symm x.2 * factor x.1)))

/-- The last instruction's factor and terminal output are included at an accepting halt. -/
noncomputable def productOutput (factor terminal : Q → F) (x : ProductState Q F) : F :=
  (Fintype.equivFin F).symm x.2 * factor x.1 * terminal x.1

/-- One elementary instruction suffices for each source instruction with field weight.
Branch multiplicities and the initial accumulator are retained exactly. -/
theorem productCode_value (c : StackCode K Q) (factor terminal : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (acc : F) :
    paths (productCode c factor) (productOutput factor terminal) t (q,Fintype.equivFin F acc) s =
      acc * productPaths c factor terminal t q s := by
  induction t generalizing q s acc with
  | zero => simp [paths, productPaths]
  | succ t ih =>
    rw [paths, productPaths]
    cases h : c q <;> simp only [productCode, Equiv.symm_apply_apply, h, StackOp.rename,
      id_eq, Function.comp_apply, ih, productOutput]
    all_goals simp [mul_assoc, mul_add, mul_ite]

variable [Fintype K] [Fintype Q]

/-- A single fixed literal field program realizes the weighted local validator at
every sufficiently large processor length, including arbitrary link and advice bits. -/
theorem eventually_product_program (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K Q) (factor terminal : Q → F) (start : Q) :
    ∃ P : Program, ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix P ++ payload
      raw.length = n → FPath.U F raw.get =
        productPaths src factor terminal (n^u) start (labeledInput input raw) := by
  let q := (start,Fintype.equivFin F 1)
  refine ⟨clockedMachine input u (productCode src factor) (productOutput factor terminal) q, ?_⟩
  filter_upwards [eventually_prefix_value input u hu hexp (productCode src factor)
    (productOutput factor terminal) q] with n compiled
  intro payload raw hlen
  simpa only [q, productCode_value, one_mul] using compiled payload hlen

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteTeamReplay.lean
section

/-! # Exact field-valued replay leaves

A dictionary key records exactly the binary instructions taken on a bounded stack
execution. Its value is the field element returned by the accepting state. An accepted
zero is a dictionary entry. A rejecting instruction or a timeout has no entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldReplay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K] {F : Type*}

private def consChoice {V : Type*} (b : Bool) : (List Bool × V) ↪ List Bool × V where
  toFun z := (b :: z.1, z.2)
  inj' := by rintro ⟨xs,u⟩ ⟨ys,v⟩ eq; simpa using eq

private theorem disjoint_prefix {V : Type*} (lo hi : Finset (List Bool × V)) :
    Disjoint (lo.map (consChoice false)) (hi.map (consChoice true)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨⟨xs,u⟩,_,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨⟨ys,v⟩,_,eq⟩ := Finset.mem_map.mp hq
  change (true :: ys,v) = (false :: xs,u) at eq
  simp at eq

private theorem mem_prefix {V : Type*} (b : Bool) (bs : List Bool) (v : V)
    (l : Finset (List Bool × V)) :
    (bs,v) ∈ l.map (consChoice b) ↔ ∃ tail, bs = b :: tail ∧ (tail,v) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨ys,u⟩,hu,he⟩ := Finset.mem_map.mp h
    change (b :: ys,u) = (bs,v) at he
    cases he
    exact ⟨ys,rfl,hu⟩
  · rintro ⟨tail,rfl,h⟩
    exact Finset.mem_map.mpr ⟨(tail,v),h,rfl⟩

/-- Exact choice strings paired with their field output, up to the given tick bound.
The leading choice bit keeps the child dictionaries disjoint. -/
def leaves (C : StackCode K Q) (w : Q → F) : ℕ → Q → Stacks K → Finset (List Bool × F)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C w n u (Function.update s i (b :: s i))
    | .pop i f => leaves C w n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C w n u s
    | .choose l h => (leaves C w n l s).map (consChoice false) |>.disjUnion
        ((leaves C w n h s).map (consChoice true)) (disjoint_prefix ..)
    | .halt ok => if ok then {([],w q)} else ∅

/-- At a binary row the first consumed bit uniquely determines the child dictionary. -/
theorem mem_choose_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (l h : Q) (op : C q = .choose l h) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w (t+1) q s ↔
      (∃ tail, bs = false :: tail ∧ (tail,v) ∈ leaves C w t l s) ∨
      (∃ tail, bs = true :: tail ∧ (tail,v) ∈ leaves C w t h s) := by
  rw [leaves,op]
  simp only [Finset.mem_disjUnion,mem_prefix]

/-- The sum of the accepting dictionary entries is the native stack field value. -/
theorem paths_eq_sum [Field F] (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q) (s : Stacks K) :
    FieldStack.paths C w t q s = ∑ p ∈ leaves C w t q s, p.2 := by
  induction t generalizing q s with
  | zero => simp [FieldStack.paths, leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h => simp only [FieldStack.paths, leaves, op, ih, Finset.sum_disjUnion, Finset.sum_map]; rfl
    | halt b => cases b <;> simp [FieldStack.paths, leaves, op]
    | _ => simp [FieldStack.paths, leaves, op, ih]

private theorem mem_test_iff [DecidableEq F] (C : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔
      (bs,true) ∈ TeamContraction.Replay.leaves C (fun u => decide (w u = v)) t q s := by
  induction t generalizing q s bs with
  | zero => simp [leaves,TeamContraction.Replay.leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h =>
      let check := fun u => decide (w u = v)
      rw [leaves,TeamContraction.Replay.leaves,op]
      change (bs,v) ∈ ((leaves C w t l s).map (consChoice false)).disjUnion
        ((leaves C w t h s).map (consChoice true)) _ ↔
        (bs,true) ∈ (TeamContraction.Replay.leaves C check t l s).map (consChoice false) ∪
          (TeamContraction.Replay.leaves C check t h s).map (consChoice true)
      simp only [Finset.mem_disjUnion,Finset.mem_union,mem_prefix,ih,check]
    | halt b => cases b <;> simp [leaves, TeamContraction.Replay.leaves,op,eq_comm]
    | _ => simp [leaves,TeamContraction.Replay.leaves,op,ih]

/-- A dictionary entry is exactly a native accepting replay at the stated clock, with
all of its choice bits consumed and the indicated scalar returned by its terminal state. -/
theorem mem_leaves_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔ ∃ k < t, ∃ u out,
      StackRuns (replay C) k (q,bs) s (u,[]) out ∧ C u = .halt true ∧ w u = v := by
  classical
  rw [mem_test_iff, TeamContraction.Replay.mem_leaves_iff]
  simp

/-- A complete consumed choice tape determines at most one field output, including zero. -/
theorem output_unique (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {v v' : F}
    (hv : (bs,v) ∈ leaves C w t q s) (hv' : (bs,v') ∈ leaves C w t q s) : v = v' := by
  obtain ⟨_,_,u,_,run,halt,rfl⟩ := (mem_leaves_iff ..).mp hv
  obtain ⟨_,_,u',_,run',halt',rfl⟩ := (mem_leaves_iff ..).mp hv'
  have he := TeamContraction.Replay.terminal_unique run run'
    (show replay C (u,[]) = .halt true by simp [replay,halt])
    (show replay C (u',[]) = .halt true by simp [replay,halt'])
  exact congrArg w (congrArg Prod.fst he.2.1)

end FieldReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProductReplay.lean
section

/-! # Bijection on physical choice tapes under field instrumentation

The field accumulator changes only the next control label. Supplying the same
choice bits to the original and augmented stack programs yields identical
stacks and elapsed time, and one uniquely determined final field element.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape TeamPrivateFragment
open private step_unique from OAI.Computability.BorderVNP.PackedScanSpec
variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

omit [DecidableEq K] in
private theorem replay_row (c : StackCode K Q) (w : Q → F) (q : Q) (bs : List Bool) (acc : F) :
    replay (productCode c w) ((q,Fintype.equivFin F acc),bs) =
      (replay c (q,bs)).rename id (fun z => ((z.1,Fintype.equivFin F (acc*w q)),z.2)) := by
  cases op : c q with
  | choose l h => cases bs with
    | nil => simp [replay,productCode,op,StackOp.rename]
    | cons b bs => cases b <;> simp [replay,productCode,op,StackOp.rename]
  | _ => simp [replay,productCode,op,StackOp.rename,Function.comp_def]

private theorem lift_step (c : StackCode K Q) (w : Q → F) {q s u out}
    (h : StackStep (replay c) q s u out) (acc : F) :
    StackStep (replay (productCode c w)) ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F (acc*w q.1)),u.2) out := by
  cases h with
  | push h => exact .push (by rw [replay_row,h]; rfl)
  | @pop k f h =>
    exact .pop (k := k) (f := fun b => (((f b).1,Fintype.equivFin F (acc*w q.1)),(f b).2))
      (by rw [replay_row,h]; rfl)
  | goto h => exact .goto (by rw [replay_row,h]; rfl)

/-- Every replay on the original program has a field-augmented replay with exactly
the same steps, consumed choice suffix and stack contents. -/
theorem replay_lift (c : StackCode K Q) (w : Q → F) {q s u out t}
    (h : StackRuns (replay c) t q s u out) (acc : F) :
    ∃ v : F, StackRuns (replay (productCode c w)) t ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F v),u.2) out := by
  induction h generalizing acc with
  | nil => exact ⟨acc,.nil ..⟩
  | cons step _ ih =>
    obtain ⟨v,tail⟩ := ih (acc * w _)
    exact ⟨v,.cons (lift_step c w step acc) tail⟩

/-- Forgetting the finite control's accumulator recovers the literal original replay. -/
theorem replay_project (c : StackCode K Q) (w : Q → F) {q s u out t bs rest v v'}
    (h : StackRuns (replay (productCode c w)) t ((q,v),bs) s ((u,v'),rest) out) :
    StackRuns (replay c) t (q,bs) s (u,rest) out := by
  have lift := TeamLink.replay_lift h c id Function.injective_id Prod.fst s (by
    rintro ⟨z,i⟩ _
    simp only [productCode]
    cases c z <;> rfl)
  have same (b : Stacks K) : installStacks id s b = b := funext fun i => installStacks_at Function.injective_id s b i
  simpa only [same] using lift

private theorem same_end {R : Type} {C : StackCode K R} {t q s u v out out'}
    (h : StackRuns C t q s u out) (h' : StackRuns C t q s v out') : u = v ∧ out = out' := by
  induction h with
  | nil => cases h'; exact ⟨rfl,rfl⟩
  | cons step _ ih =>
    cases h' with
    | cons step' tail =>
      have eq : _ ∧ _ := show _ from step_unique step step'
      obtain ⟨rfl,rfl⟩ := eq
      exact ih tail

/-- There is a bijection on bounded executions and the final accumulator is
unique even when it is zero. No additional choice tape is required. -/
theorem replay_unique_iff (c : StackCode K Q) (w : Q → F) (t : ℕ) (q u : Q) (bs rest : List Bool)
    (s out : Stacks K) (acc : F) :
    (∃! v : F, StackRuns (replay (productCode c w)) t ((q,Fintype.equivFin F acc),bs) s
      ((u,Fintype.equivFin F v),rest) out) ↔ StackRuns (replay c) t (q,bs) s (u,rest) out := by
  constructor
  · rintro ⟨v,h,_⟩; exact replay_project c w h
  · intro h
    obtain ⟨v,hv⟩ := replay_lift c w h acc
    refine ⟨v,hv,?_⟩
    intro u hu
    apply (Fintype.equivFin F).injective
    exact congrArg (fun z => z.1.2) (same_end hu hv).1

omit [DecidableEq K] in
private theorem halt_iff (c : StackCode K Q) (w : Q → F) (q : Q) (v : Fin (Fintype.card F)) :
    productCode c w (q,v) = .halt true ↔ c q = .halt true := by
  cases op : c q <;> simp [productCode,op]

/-- The accepting field leaves and signed leaves have precisely the same physical
choice tapes at the same clock. -/
theorem accepting_choices_iff (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (acc : F) :
    (∃ v, (bs,v) ∈ FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) ↔
      ∃ sg, (bs,sg) ∈ TeamContraction.Replay.leaves c neg t q s := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨k,hk,⟨u,acc'⟩,out,run,halt,_⟩ := (FieldReplay.mem_leaves_iff ..).mp hv
    exact ⟨neg u,(TeamContraction.Replay.mem_leaves_iff ..).mpr ⟨k,hk,u,out,replay_project c w run,
      (halt_iff ..).mp halt,rfl⟩⟩
  · rintro ⟨sg,hm⟩
    obtain ⟨k,hk,u,out,run,halt,_⟩ := (TeamContraction.Replay.mem_leaves_iff ..).mp hm
    obtain ⟨v,hr⟩ := replay_lift c w run acc
    exact ⟨_,(FieldReplay.mem_leaves_iff ..).mpr ⟨k,hk,_,out,hr,(halt_iff ..).mpr halt,rfl⟩⟩

/-- Match each original signed accepting leaf with the unique instrumented leaf
having exactly the same physical choice tape. -/
noncomputable def leafEquiv (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (acc : F) :
    ↥(TeamContraction.Replay.leaves c neg t q s) ≃
    ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) := by
  let forward (x : ↥(TeamContraction.Replay.leaves c neg t q s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mpr ⟨x.val.2,x.property⟩
  let backward (x : ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mp ⟨x.val.2,x.property⟩
  refine { toFun := fun x => ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩
           invFun := fun x => ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩
           left_inv := ?_
           right_inv := ?_ }
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact TeamContraction.Replay.sign_unique c neg t q s x.val.1 (backward ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩).choose_spec x.property
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact FieldReplay.output_unique _ _ _ _ _ x.val.1 (forward ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩).choose_spec x.property

/-- Matching leaves preserves the entire consumed bit list. -/
theorem leafEquiv_choices (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (acc : F) (x : ↥(TeamContraction.Replay.leaves c neg t q s)) :
    ((leafEquiv c w term neg t q s acc) x).val.1 = x.val.1 := rfl

end FieldStack

end BorderVNP
end Computability
end OAI

end

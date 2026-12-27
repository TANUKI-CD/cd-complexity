-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.VPVNP.RAMTapeSuccessorFields
import OAI.Computability.VPVNP.StructuredStackCall
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas

-- OAI/Computability/BorderVNP/TeamTapeInputEntry.lean
section

/-! # From the processor tape alone to its initialized record buffer

In the pinned literal, the public starting address follows the two cut lengths. It is
a padded binary word of width `w`. The public buffer capacity follows as a compact
binary field. This single instruction table starts on the raw tape with empty workspace,
decodes the four public fields, prepares the cursor and buffer, and emits the physical
pairs from the entire RAM initialization segment. The interior routing bytes survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput.Entry

open VPVNP BurstRAM RAMTape RAMSerialization TeamTapeInputEmit.Setup

/-- Parser workspace, public staging parameters and physical record buffer. -/
abbrev Port := TeamTapeInput.Port ⊕ TeamTapeInputEmit.Setup.Port

private abbrev peekPort : Port := .inl (.peek .input)
private abbrev dataPort : Port := .inl (.cut .header)
private abbrev incidentPort : Port := .inl (.cut .incident)

/-- The emitter consumes the extracted initialization segment directly from the parser. -/
def setupPort : TeamTapeInputEmit.Setup.Port → Port
  | .emit .bits => dataPort
  | p => .inr p

private theorem setup_injective : Function.Injective setupPort := by
  intro i j h
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    first | cases i <;> cases j <;> simp_all [setupPort] | cases i <;> simp_all [setupPort] |
      cases j <;> simp_all [setupPort] | simp_all [setupPort]

private def taggedPorts (dst : Port) : Option Unit → Port
  | none => peekPort
  | some _ => dst

private def tagged (dst : Port) : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts (taggedPorts dst)

private theorem tagged_runs (dst : Port) (hd : dst ≠ peekPort) (s : Stacks Port) (bs tail : List Bool)
    (hin : s peekPort = Evaluator.InputBank.fieldBits bs ++ tail) (hs : s dst = []) :
    (tagged dst).Runs (3*bs.length+1) s (Function.update (Function.update s peekPort tail) dst bs) := by
  have inj : Function.Injective (taggedPorts dst) := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all [taggedPorts]
  apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed inj
    (Evaluator.InputBank.readField_runs () bs tail (fun _ => []))
  · rintro (_ | ⟨⟩) <;> assumption
  · rintro (_ | ⟨⟩) <;> simp [taggedPorts, Evaluator.InputBank.frame, hd.symm]
  · intro p hp
    have h₁ : p ≠ peekPort := fun e => hp none e.symm
    have h₂ : p ≠ dst := fun e => hp (some ()) e.symm
    simp [h₁, h₂]

private def decodePorts : AffinePin.Index.Port → Port
  | .bits => .inl .bits
  | .high => .inl .high
  | .index => .inr .bucket
  | .tmp => .inl .scratch

/-- Parse both public staging fields, expanding the bucket capacity to a unary tally. -/
def readSetup : FiniteRoutine Port :=
  ((tagged (.inr .start)).followedBy (tagged (.inl .bits))).followedBy
    (AffinePin.Index.decode.onPorts decodePorts)

/-- Public staging fields as they appear in the literal, before any variable literal bits. -/
def setupBits (w n a H : ℕ) : List Bool :=
  Evaluator.InputBank.fieldBits (BurstRAM.wordBits (TeamTapeInputEmit.word w a)) ++
    Evaluator.InputBank.fieldBits (TeamTapeInput.digits n H)

/-- The full deterministic public-input and initialization procedure. -/
def program : FiniteRoutine Port :=
  ((TeamTapeInput.program.onPorts Sum.inl).followedBy readSetup).followedBy
    ((TeamTapeInputEmit.Setup.setup.onPorts setupPort).followedBy
      (TeamTapeInputEmit.program.onPorts (setupPort ∘ TeamTapeInputEmit.Setup.Port.emit)))

private theorem readSetup_runs (w n a H : ℕ) (hH : H ≤ n)
    (tail : List Bool) (s : Stacks Port) (hin : s peekPort = setupBits w n a H ++ tail)
    (hs : s (.inr .start) = []) (hb : s (.inl .bits) = []) (hh : s (.inl .high) = [])
    (ht : s (.inl .scratch) = []) (hc : s (.inr .bucket) = []) :
    let u := Function.update (Function.update (Function.update s peekPort tail)
      (.inr .start) (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
    ∃ t ≤ 3*w + 9*Nat.clog 2 (n+1) + 7*H+4, readSetup.Runs t s u := by
  intro u
  let addr := BurstRAM.wordBits (TeamTapeInputEmit.word w a)
  let bs := TeamTapeInput.digits n H
  let m := Function.update (Function.update s peekPort (Evaluator.InputBank.fieldBits bs ++ tail)) (.inr .start) addr
  let z := Function.update (Function.update m peekPort tail) (.inl .bits) bs
  have first := tagged_runs (.inr .start) (by decide) s addr (Evaluator.InputBank.fieldBits bs ++ tail)
    (by simpa [setupBits, addr, bs, List.append_assoc] using hin) hs
  have second := tagged_runs (.inl .bits) (by decide) m bs tail rfl (by simpa [m] using hb)
  obtain ⟨t, htime, dec⟩ := AffinePin.Index.decode_runs bs
  have hv : TapeWord.value bs = H := TeamTapeInput.digits_value hH
  rw [hv] at dec htime
  have run : (AffinePin.Index.decode.onPorts decodePorts).Runs t z u := by
    apply AffinePin.Index.decode.runs_onPorts_framed (by decide : Function.Injective decodePorts) dec
    · intro i; cases i <;> simp [z, m, decodePorts, AffinePin.Index.bank, hh, hc, ht]
    · intro i; cases i <;> simp [u, decodePorts, AffinePin.Index.bank, hb, hh, ht]
    · intro k hk
      have kb : k ≠ .inl .bits := fun e => hk .bits e.symm
      have kc : k ≠ .inr .bucket := fun e => hk .index e.symm
      by_cases kp : k = peekPort <;> by_cases ka : k = .inr .start <;>
        simp_all [z, m, u, addr]
  refine ⟨_, ?_, (first.followedBy second).followedBy run⟩
  simp only [addr, bs, TeamTapeInput.digits, length_wordBits] at htime ⊢
  omega

/-- Exact physical startup from the raw tape, with no preloaded cursor, buffer or width.
The caller can now append its ordinary/burst probe records and subsequently close and sort
the same buffer. The retained routing bits are independently available to that caller. -/
theorem runs {w : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program) (n t₀ a H : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool)) (hH : H ≤ n)
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2 +
      (setupBits w n a H ++ free).length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let pub := TeamTapeInput.parameters (TeamTapeInput.digits n m) (TeamTapeInput.digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ pub ++ (setupBits w n a H ++ free)
    let data := TeamTapeInput.inputData literal exterior pins
    let pad := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ pad
    2*(a+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
    ∃ t out, t ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
        (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
      program.Runs t (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready hw H (a+data.length) [] (TeamTapeInputEmit.records w a data)
        (out ∘ setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out incidentPort = routing ∧
      out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) ∧
      out peekPort = free ++ exterior.flatten ++ pins ++ routing ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate H true := by
  intro m pub lit data pad raw fits cap
  let tail := free ++ exterior.flatten ++ pins ++ routing ++ pad
  let parsed := TeamTapeInput.loaded (UniversalMachine.programPrefix p) (setupBits w n a H ++ tail) data routing
  let s : Stacks Port := Sum.elim parsed (fun _ => [])
  obtain ⟨_, _, t, htime, run⟩ := TeamTapeInput.run_layout p n t₀ (setupBits w n a H ++ free)
    pins routing exterior hf hsize
  have parse : (TeamTapeInput.program.onPorts Sum.inl).Runs t
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) s := by
    apply TeamTapeInput.program.runs_onPorts_framed Sum.inl_injective run
    · exact fun _ => rfl
    · intro k; cases k <;> first | rfl | (rename_i p'; cases p' <;> simp [s, parsed, TeamTapeInput.loaded, tail, data, lit, pub, m, pad, List.append_assoc])
    · rintro (k | k) hk
      · exact (hk k rfl).elim
      · rfl
  obtain ⟨t', ht', read⟩ := readSetup_runs w n a H hH tail s rfl rfl rfl rfl rfl rfl
  let u := Function.update (Function.update (Function.update s peekPort tail) (.inr .start)
    (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
  have su : u ∘ setupPort = TeamTapeInputEmit.Setup.input w H a data := by
    funext i
    rcases i with _ | _ | k <;> first | rfl | (cases k <;> rfl)
  let v := installStacks setupPort u (TeamTapeInputEmit.Setup.prepared w H a data)
  have setup := TeamTapeInputEmit.Setup.setup.runs_onPorts setup_injective u (TeamTapeInputEmit.Setup.setup_runs w H a data)
  rw [← su, installStacks_eq setup_injective u (u ∘ setupPort) (fun _ => rfl)] at setup
  let small := setupPort ∘ TeamTapeInputEmit.Setup.Port.emit
  have sv : v ∘ small = TeamTapeInputEmit.Setup.prepared w H a data ∘ TeamTapeInputEmit.Setup.Port.emit :=
    funext fun i => installStacks_at setup_injective u _ _
  have ready : TeamTapeInputEmit.Ready hw H a data [] (v ∘ small) := sv.symm ▸ TeamTapeInputEmit.Setup.ready hw H a data
  obtain ⟨k, smallOut, hk, hr, hfinal⟩ := TeamTapeInputEmit.runs ready fits (by simpa using cap)
  let out := installStacks small v smallOut
  have inj : Function.Injective small := setup_injective.comp (fun _ _ => TeamTapeInputEmit.Setup.Port.emit.inj)
  have emit := TeamTapeInputEmit.program.runs_onPorts inj v hr
  rw [installStacks_eq inj v (v ∘ small) (fun _ => rfl)] at emit
  have he : out ∘ small = smallOut := funext fun i => installStacks_at inj v smallOut i
  have outside : ∀ i, setupPort i ≠ incidentPort := by
    rintro (_ | _ | k)
    · simp [setupPort]
    · simp [setupPort]
    · cases k <;> simp [setupPort, incidentPort, dataPort]
  have hx : out incidentPort = routing := (installStacks_outside v smallOut (fun i => outside (.emit i))).trans
    (installStacks_outside u _ outside)
  have preserved (i : TeamTapeInput.Port) (hi : i ≠ .cut .header) : out (.inl i) = u (.inl i) := by
    have h : ∀ j, setupPort j ≠ .inl i := by
      rintro (_ | _ | j)
      · simp [setupPort]
      · simp [setupPort]
      · cases j <;> simp [setupPort, dataPort, hi.symm]
    exact (installStacks_outside v smallOut (fun j => h (.emit j))).trans (installStacks_outside u _ h)
  have hs : out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .start)
  have hb : out (.inr .bucket) = List.replicate H true :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .bucket)
  exact ⟨_, out, Nat.add_le_add (Nat.add_le_add htime ht') (Nat.add_le_add_left hk _),
    (parse.followedBy read).followedBy (setup.followedBy emit), by change TeamTapeInputEmit.Ready _ _ _ _ _ (out ∘ small); rw [he]; simpa only [List.nil_append] using hfinal, hx, hs,
    preserved (.peek .input) (by decide), preserved .bits (by decide),
    preserved .high (by decide), preserved .scratch (by decide), hb⟩

end TeamTapeInput.Entry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPublicWords.lean
section

/-! # Loading the fixed public operands from the team literal

Immediately after the length and initialization fields, the literal holds one logical
width-`w` word per public operand in increasing register order. A fixed finite parser
consumes exactly these bits, retaining the remainder for the subsequent routing and handoff
checks. These same bits already occur in the time-zero memory records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicWords

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

/-- Input, logical width tally, scratch, and public register stacks. -/
inductive Port (k : ℕ) | input | width | tmp | pub (i : Fin k)
  deriving DecidableEq, Fintype

variable {k w : ℕ}

private def onePort (i : Fin k) : SuccessorFields.WordPort → Port k
  | .input => .input | .width => .width | .tmp => .tmp | .out => .pub i

private theorem inj (i : Fin k) : Function.Injective (onePort i) := by
  intro a b eq; cases a <;> cases b <;> first | rfl | cases eq

private def one (i : Fin k) : FiniteRoutine (Port k) :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (onePort i) .collect (fun q => decide (q = .done))

private theorem one_runs (i : Fin k) (s : Stacks (Port k)) (xs rest : List Bool)
    (hi : s .input = xs ++ rest) (hw : s .width = List.replicate xs.length true) (ht : s .tmp = []) :
    (one i).Runs (6*xs.length+2) s (Function.update (Function.update s .input rest) (.pub i) (xs ++ s (.pub i))) := by
  let small := s ∘ onePort i
  unfold one
  apply FiniteRoutine.runs_ofStackCode_framed (src := SuccessorFields.wordCode) (s := s) (inj i) (normal := fun q : SuccessorFields.Phase => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl (fun q h => by have := of_decide_eq_true h; subst q; rfl)
    (SuccessorFields.word_runs small xs rest hi hw ht) (fun _ => rfl)
  · intro j; cases j <;> simp [small, onePort]
  · intro j hj
    have h1 := Ne.symm (hj .out)
    have h2 := Ne.symm (hj .input)
    change j ≠ Port.pub i at h1
    change j ≠ Port.input at h2
    simp [h1, h2]

private def read : List (Fin k) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (one i).followedBy (read is)

private def loaded (s : Stacks (Port k)) (is : List (Fin k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .input => tail
  | .pub i => if i ∈ is then wordBits (pub i) ++ s (.pub i) else s (.pub i)
  | p => s p

private theorem read_runs (s : Stacks (Port k)) (is : List (Fin k)) (hd : is.Nodup) (pub : Fin k → Word w)
    (tail : List Bool) (hin : s .input = is.flatMap (wordBits ∘ pub) ++ tail)
    (hw : s .width = List.replicate w true) (ht : s .tmp = []) :
    (read is).Runs (is.length*(6*w+2)+1) s (loaded s is pub tail) := by
  induction is generalizing s with
  | nil =>
    have hl : loaded s [] pub tail = s := by funext p; cases p <;> simp_all [loaded]
    rw [hl, List.length_nil, Nat.zero_mul, Nat.zero_add]; exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap (wordBits ∘ pub) ++ tail
    let mid := Function.update (Function.update s .input rest) (.pub i) (wordBits (pub i) ++ s (.pub i))
    have step : (one i).Runs (6*w+2) s mid := by
      simpa only [length_wordBits] using one_runs i s (wordBits (pub i)) rest
        (by simpa only [List.flatMap_cons, List.append_assoc, Function.comp_apply, rest] using hin)
        (by simpa using hw) ht
    have next := ih mid hd.of_cons (by simp [mid, rest]) (by simpa [mid] using hw) (by simpa [mid] using ht)
    have hl : loaded mid is pub tail = loaded s (i :: is) pub tail := by
      funext p
      cases p with
      | pub j => by_cases e : j = i <;> simp [loaded, mid, e, hd.notMem]
      | input | width | tmp => simp [loaded, mid]
    rw [hl] at next
    simpa only [read, List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using step.followedBy next

/-- Fixed table for the `k` public register operands of a RAM template. -/
def program (k : ℕ) : FiniteRoutine (Port k) := read (List.finRange k)

/-- Actual public-word bytes embedded in the processor literal. -/
def bytes (pub : Fin k → Word w) : List Bool := (List.finRange k).flatMap (wordBits ∘ pub)

theorem bytes_length (pub : Fin k → Word w) : (bytes pub).length = k*w := by
  simp [bytes, List.length_flatMap, List.map_const', Function.comp_def]

/-- The decoder fills all initially empty public registers with the literal word values. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hin : s .input = bytes pub ++ tail) (hw : s .width = List.replicate w true) (ht : s .tmp = [])
    (empty : ∀ i, s (.pub i) = []) :
    let out : Stacks (Port k) := fun | .input => tail | .pub i => wordBits (pub i) | p => s p
    (program k).Runs (k*(6*w+2)+1) s out := by
  have h := read_runs s (List.finRange k) (List.nodup_finRange k) pub tail hin hw ht
  have eq : loaded s (List.finRange k) pub tail = _ := show _ =
    (fun | .input => tail | .pub i => wordBits (pub i) | p => s p) from by
      funext p; cases p <;> simp [loaded, empty]
  simpa only [program, List.length_finRange, eq] using h

end TeamPublicWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPublicStartup.lean
section

/-! # Public RAM registers from the remaining literal bits

The retained physical start-address word has one extra high bit for the paired sorting
records. The startup measures that word and drops one width marker before decoding the
public register bank. The rest of the literal remains available to the routing parser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicStartup

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

variable {w k : ℕ}

/-- Existing entry workspace and the logical public operand workspace. -/
abbrev Port (k : ℕ) := TeamTapeInput.Entry.Port ⊕ TeamPublicWords.Port k

private abbrev peek : Port k := .inl (.inl (.peek .input))
private abbrev start : Port k := .inl (.inr .start)
private abbrev width : Port k := .inr .width
private abbrev tmp : Port k := .inr .tmp

/-- The logical public-word reader consumes the literal remainder. -/
def readPort : TeamPublicWords.Port k → Port k
  | .input => peek
  | p => .inr p

private theorem read_injective : Function.Injective (readPort (k := k)) := by
  intro a b h; cases a <;> cases b <;> simp_all [readPort]

private def removeMarker : FiniteRoutine (Port k) :=
  FiniteRoutine.ofRoutine (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret)

/-- Measure the retained physical address width and decode each fixed public register. -/
def program (k : ℕ) : FiniteRoutine (Port k) :=
  ((WordCopy.mapWord tmp width (fun _ => true) start).followedBy removeMarker).followedBy
    ((TeamPublicWords.program k).onPorts readPort)

/-- The output of the fixed physical public-operand loader. -/
def loaded (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .inl (.inl (.peek .input)) => tail
  | .inr .width => List.replicate w true
  | .inr (.pub i) => wordBits (pub i)
  | p => s p

/-- The loader reads its actual logical word width from the already decoded physical start
word. It consumes exactly the contiguous public fields and preserves the record buffer,
routing stream and all unrelated workspace. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hs : (s start).length = w+1) (hi : s peek = TeamPublicWords.bytes pub ++ tail)
    (hw : s width = []) (ht : s tmp = []) (hp : ∀ i, s (.inr (.pub i)) = []) :
    (program k).Runs ((5*(w+1)+2+2) + (k*(6*w+2)+1)) s (loaded s pub tail) := by
  let marked := Function.update s width (List.replicate (w+1) true)
  let ready := Function.update s width (List.replicate w true)
  have measure : (WordCopy.mapWord tmp width (fun _ => true) start).Runs (5*(w+1)+2) s marked := by
    simpa only [hs, hw, marked, List.map_const', List.reverse_replicate, List.append_nil] using
      WordCopy.mapWord_run tmp width (fun _ => true) (show (start : Port k) ≠ tmp from by intro e; cases e)
        (by intro e; cases e) (by intro e; cases e) s ht
  have marker : marked width = true :: List.replicate w true := by simp [marked, List.replicate_succ]
  have one : (removeMarker (k := k)).Runs 2 marked ready := by
    change (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret).Runs 2 marked ready
    simpa only [marked, ready, Function.update_idem] using
      Routine.runs_popCase_true width (Routine.halt false) (Routine.halt false) Routine.ret marker
        (Routine.runs_ret (Function.update marked width (List.replicate w true)))
  let small := ready ∘ readPort
  have smallRun := TeamPublicWords.runs small pub tail (by simpa [small, ready, readPort] using hi)
    (by simp [small, ready, readPort]) (by simpa [small, ready, readPort] using ht)
    (fun i => by simpa [small, ready, readPort] using hp i)
  have read : ((TeamPublicWords.program k).onPorts readPort).Runs (k*(6*w+2)+1) ready (loaded s pub tail) := by
    apply (TeamPublicWords.program k).runs_onPorts_framed read_injective smallRun (fun _ => rfl)
    · intro p; cases p <;> simp [small, loaded, readPort, ready]
    · intro p h
      have hn := Ne.symm (h .input)
      have hwidth := Ne.symm (h .width)
      have hpub (i) := Ne.symm (h (.pub i))
      rcases p with p | p
      · rcases p with p | p
        · rcases p with p | p | _ | _ | _ <;> first | cases p <;> simp_all [readPort, loaded, ready, peek, width] | simp [loaded, ready]
        · rfl
      · cases p <;> simp_all [readPort, loaded, ready, peek, width]
  exact (measure.followedBy one).followedBy read

end TeamPublicStartup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeBalancing.lean
section

/-!
# Independent cell labels and cable-count variance

For Lemma 8.2, a bit contributes to a specified count when the labels on its
incident cells take specified values. Cable bits have two distinct incident cells
and incoming data bits have one. Indicators on disjoint sets of cells are independent.
This gives a second-moment bound using only the number of bits incident at a cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- The required labels at a finite set of cells. Values off that set are ignored. -/
structure Pattern (C L : Type*) where
  /-- Cells whose labels are prescribed. -/
  sites : Finset C
  /-- The prescribed label at each participating cell. -/
  value : C → L

/-- A bit's zero-or-one contribution at a given full labeling. -/
def hit (p : Pattern C L) (x : C → L) : ℝ := if ∀ c ∈ p.sites, x c = p.value c then 1 else 0

/-- Probability of hitting the specified labels under uniform independent sampling. -/
noncomputable def chance (p : Pattern C L) : ℝ := (Fintype.card L : ℝ)⁻¹ ^ p.sites.card

omit [Fintype L] [Nonempty L] in
private theorem hit_bounds (p : Pattern C L) (x : C → L) : 0 ≤ hit p x ∧ hit p x ≤ 1 := by
  unfold hit; split <;> norm_num

/-- A finite product with `k` prescribed labels has density `|L|^(-k)`. -/
theorem expect_hit (p : Pattern C L) : (𝔼 x, hit p x) = chance p := by
  classical
  let fibers (c : C) := if c ∈ p.sites then {p.value c} else (univ : Finset L)
  have mem (x : C → L) : x ∈ Fintype.piFinset fibers ↔ ∀ c ∈ p.sites, x c = p.value c := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h c hc; simpa [fibers,hc] using h c
    · intro h c; by_cases hc : c ∈ p.sites <;> simp [fibers,hc,h]
  have hcard : (Fintype.piFinset fibers).card = Fintype.card L ^ p.sitesᶜ.card := by
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ c : C, (if c ∈ p.sitesᶜ then Fintype.card L else 1) := by
        apply prod_congr rfl
        intro c _; by_cases h : c ∈ p.sites <;> simp [fibers, h]
      _ = _ := by rw [Fintype.prod_ite_mem]; simp
  have htot : p.sitesᶜ.card + p.sites.card = Fintype.card C := by
    simp
  have hpos : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  simp only [hit, ← mem, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one, hcard,
    Fintype.card_fun, Nat.cast_pow, chance, ← htot, pow_add, inv_pow]
  field_simp
  push_cast
  rfl

/-- Independence of two bit indicators with disjoint endpoint sets. -/
theorem expect_hit_mul (p q : Pattern C L) (hd : Disjoint p.sites q.sites) :
    (𝔼 x, hit p x * hit q x) = chance p * chance q := by
  classical
  let r : Pattern C L := ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩
  have eqh (x : C → L) : hit p x * hit q x = hit r x := by
    have hr : (∀ c ∈ r.sites, x c = r.value c) ↔
        (∀ c ∈ p.sites, x c = p.value c) ∧ (∀ c ∈ q.sites, x c = q.value c) := by
      constructor
      · intro h
        exact ⟨fun c hc ↦ by simpa [r,hc] using h c (mem_union_left _ hc),
          fun c hc ↦ by simpa [r,Finset.disjoint_right.mp hd hc] using h c (mem_union_right _ hc)⟩
      · rintro ⟨hp,hq⟩ c hc
        rcases mem_union.mp hc with h | h
        · simpa [r,h] using hp c h
        · simpa [r,Finset.disjoint_right.mp hd h] using hq c h
    simp only [hit, hr]
    split_ifs <;> simp_all
  simp_rw [eqh, expect_hit]
  simp [chance, r, Finset.card_union_of_disjoint hd, pow_add]

private theorem covariance (p q : Pattern C L) :
    (𝔼 x, (hit p x - chance p) * (hit q x - chance q)) =
      (𝔼 x, hit p x * hit q x) - chance p * chance q := by
  simp_rw [sub_mul, mul_sub]
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, Finset.expect_sub_distrib,
    ← Finset.expect_mul, ← Finset.mul_expect, Fintype.expect_const, expect_hit, expect_hit]
  ring

variable {E : Type*} [Fintype E]

/-- Total number of bits whose prescribed cell labels match. -/
def load (p : E → Pattern C L) (x : C → L) : ℝ := ∑ i, hit (p i) x

/-- Cable or data count variance is bounded by the number of ordered pairs of bits
that have an endpoint in common. -/
theorem variance_le_overlaps (p : E → Pattern C L) :
    (𝔼 x, (load p x - ∑ i, chance (p i)) ^ 2) ≤
      ∑ i : E, ∑ j : E, if Disjoint (p i).sites (p j).sites then (0 : ℝ) else 1 := by
  classical
  have cov (i j : E) :
      (𝔼 x, (hit (p i) x - chance (p i)) * (hit (p j) x - chance (p j))) ≤
        if Disjoint (p i).sites (p j).sites then (0 : ℝ) else 1 := by
    rw [covariance]
    by_cases hd : Disjoint (p i).sites (p j).sites
    · simp [hd, expect_hit_mul _ _ hd]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
      have h : (𝔼 x, hit (p i) x * hit (p j) x) ≤ 1 :=
        Finset.expect_le univ_nonempty fun x _ ↦
          (mul_le_of_le_one_left (hit_bounds _ _).1 (hit_bounds _ _).2).trans (hit_bounds _ _).2
      have hp : 0 ≤ chance (p i) * chance (p j) := by unfold chance; positivity
      linarith
  have expand (x : C → L) : (load p x - ∑ i, chance (p i)) ^ 2 =
      ∑ i, ∑ j, (hit (p i) x - chance (p i)) * (hit (p j) x - chance (p j)) := by
    rw [load, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.expect_sum_comm]
  apply sum_le_sum fun i _ ↦ ?_
  rw [Finset.expect_sum_comm]
  exact sum_le_sum fun j _ ↦ cov i j

/-- A bit with at most `r` incident cells overlaps at most `r*M` bits if at
most `M` bits meet each cell. -/
theorem variance_le_incidence (p : E → Pattern C L) (r M : ℕ)
    (hr : ∀ i, (p i).sites.card ≤ r)
    (hM : ∀ c, (univ.filter (fun i ↦ c ∈ (p i).sites)).card ≤ M) :
    (𝔼 x, (load p x - ∑ i, chance (p i))^2) ≤ Fintype.card E * (r * M : ℕ) := by
  classical
  let inc (c : C) := univ.filter (fun j ↦ c ∈ (p j).sites)
  have bound (i : E) : ∑ j : E, (if Disjoint (p i).sites (p j).sites then (0:ℝ) else 1) ≤
      (r*M : ℕ) := by
    let s := (p i).sites.biUnion inc
    have eq (j : E) : (if Disjoint (p i).sites (p j).sites then (0:ℝ) else 1) =
        if j ∈ s then 1 else 0 := by
      have h : j ∈ s ↔ ¬ Disjoint (p i).sites (p j).sites := by
        simp [s,inc, Finset.not_disjoint_iff]
      by_cases h' : Disjoint (p i).sites (p j).sites <;> simp [h,h']
    simp_rw [eq, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_biUnion_le_card_mul (p i).sites inc M
      (fun c _ ↦ hM c)).trans (Nat.mul_le_mul_right M (hr i))
  exact (variance_le_overlaps p).trans ((sum_le_sum fun i _ ↦ bound i).trans_eq (by simp))

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabels.lean
section

/-!
# Balancing all ordered cable counts and incoming data counts

Lemma 8.2 obtains one common labeling by bounding the sum of squared deviations
from the uniform means. This module gives the finite quantitative statement,
including the `u = v` cable counts, with an explicit numerical sufficient condition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L E A : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]
  [Fintype E] [Fintype A]

/-- The two endpoint prescriptions for one oriented cable bit. -/
def cable (src dst : E → C) (u v : L) (e : E) : Pattern C L :=
  ⟨{src e, dst e}, fun c ↦ if c = src e then u else v⟩

/-- The label required at the receiving cell of a single data bit. -/
def datum (recv : A → C) (u : L) (b : A) : Pattern C L := ⟨{recv b}, fun _ ↦ u⟩

/-- The sum of squared deviations over all ordered cable bins and incoming data bins. -/
noncomputable def deviation (src dst : E → C) (recv : A → C) (x : C → L) : ℝ :=
  (∑ p : L × L, (load (cable src dst p.1 p.2) x -
    Fintype.card E/(Fintype.card L : ℝ)^2)^2) +
    ∑ u : L, (load (datum recv u) x - Fintype.card A/(Fintype.card L : ℝ))^2

/-- Any labeling whose total deviation is at most the uniform mean meets all bin bounds. -/
theorem balanced_of_le_mean (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (Fintype.card L : ℝ)^2 * (4*W*M) + Fintype.card L * (W*M) ≤
      (W / (Fintype.card L : ℝ)^2)^2) (x : C → L)
    (hchoice : deviation src dst recv x ≤ 𝔼 y : C → L, deviation src dst recv y) :
      (∀ u v, load (cable src dst u v) x ≤ 4*W/(Fintype.card L : ℝ)^2) ∧
      (∀ u, load (datum recv u) x ≤ 4*W/Fintype.card L) := by
  classical
  let Z : ℝ := Fintype.card L
  have hZ : 1 ≤ Z := by
    change (1 : ℝ) ≤ Fintype.card L
    exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans hdata
  let μ := (Fintype.card E : ℝ) / Z^2
  let ν := (Fintype.card A : ℝ) / Z
  let cvar (p : L × L) (x : C → L) := (load (cable src dst p.1 p.2) x - μ)^2
  let dvar (u : L) (x : C → L) := (load (datum recv u) x - ν)^2
  have hcp (u v : L) : (∑ e : E, chance (cable src dst u v e)) = μ := by
    simp [chance, cable, Finset.card_pair (hne _), μ, Z, div_eq_mul_inv, inv_pow]
  have hdp (u : L) : (∑ b : A, chance (datum recv u b)) = ν := by
    simp [chance, datum, ν, Z, div_eq_mul_inv]
  have cableBound (p : L × L) : (𝔼 x, cvar p x) ≤ 4*W*M := by
    have h := variance_le_incidence (cable src dst p.1 p.2) 2 M
      (fun e ↦ (Finset.card_pair (hne e)).le) hE
    rw [hcp] at h
    change (𝔼 x, cvar p x) ≤ _
    apply h.trans
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hcable (Nat.cast_nonneg M)]
  have dataBound (u : L) : (𝔼 x, dvar u x) ≤ W*M := by
    have h := variance_le_incidence (datum recv u) 1 M (by simp [datum])
      (fun c ↦ by simpa only [datum, Finset.mem_singleton] using hA c)
    rw [hdp] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hdata (Nat.cast_nonneg M))
  let dev (x : C → L) := (∑ p : L × L, cvar p x) + ∑ u : L, dvar u x
  have meanBound : (𝔼 x, dev x) ≤ (W / Z^2)^2 := by
    unfold dev
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm, Finset.expect_sum_comm]
    apply (add_le_add (sum_le_sum fun p _ ↦ cableBound p) (sum_le_sum fun u _ ↦ dataBound u)).trans
    simpa [Z, sq, mul_assoc] using hbudget
  have hx : dev x ≤ (W / Z^2)^2 := hchoice.trans meanBound
  have cnon p : 0 ≤ cvar p x := sq_nonneg _
  have dnon u : 0 ≤ dvar u x := sq_nonneg _
  have csum := Finset.sum_nonneg (s := univ) fun i _ ↦ cnon i
  have dsum := Finset.sum_nonneg (s := univ) fun i _ ↦ dnon i
  have slack : 0 ≤ W/Z^2 := div_nonneg hW (sq_nonneg _)
  have one (z m : ℝ) (h : (z-m)^2 ≤ (W/Z^2)^2) : z ≤ m + W/Z^2 := by
    have ha : |z-m| ≤ W/Z^2 := (sq_le_sq₀ (abs_nonneg _) slack).mp (by simpa using h)
    linarith only [(le_abs_self _).trans ha]
  have hzle : W/Z^2 ≤ W/Z :=
    div_le_div_of_nonneg_left hW hZpos (by nlinarith only [sq_nonneg (Z-1), hZ])
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · have hb := Finset.single_le_sum (fun p _ ↦ cnon p) (Finset.mem_univ (u,v))
    have hs : cvar (u,v) x ≤ (W/Z^2)^2 := (hb.trans (le_add_of_nonneg_right dsum)).trans hx
    have hm := div_le_div_of_nonneg_right hcable (sq_nonneg Z)
    change _ ≤ 4*W/Z^2
    have hl := one _ μ hs
    dsimp only [μ] at hl
    rw [mul_div_assoc] at hm ⊢
    linarith only [hl, hm, slack]
  · have hb := Finset.single_le_sum (fun j _ ↦ dnon j) (Finset.mem_univ u)
    have hs : dvar u x ≤ (W/Z^2)^2 := (hb.trans (le_add_of_nonneg_left csum)).trans hx
    have hm := div_le_div_of_nonneg_right hdata hZpos.le
    change _ ≤ 4*W/Z
    have hl := one _ ν hs
    dsimp only [ν] at hl
    rw [mul_div_assoc]
    linarith only [hl, hm, hzle, div_nonneg hW hZpos.le]

/-- One common labeling meets all the cable and incoming-data bounds. The final
numeric hypothesis states that the second-moment estimate fits within the squared
slack `(W/Z²)²`, where `Z` is the number of labels. -/
theorem exists_balanced_labels (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (Fintype.card L : ℝ)^2 * (4*W*M) + Fintype.card L * (W*M) ≤
      (W / (Fintype.card L : ℝ)^2)^2) :
    ∃ x : C → L,
      (∀ u v, load (cable src dst u v) x ≤ 4*W/(Fintype.card L : ℝ)^2) ∧
      (∀ u, load (datum recv u) x ≤ 4*W/Fintype.card L) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_expect_le (f := deviation (L := L) src dst recv)
    univ_nonempty le_rfl
  exact ⟨x, balanced_of_le_mean src dst recv W M hne hcable hdata hE hA hbudget x hx⟩

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeConditioning.lean
section

/-!
# Conditional scores of cable and data counts

Fixing labels one cell at a time uses conditional means and covariances. A
pattern's mean reads only its own endpoint labels. A pair covariance vanishes
unless the two supports overlap, even after conditioning. Thus the conditional
score for a count has exactly the local records described in Section 8.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- Keep the labels of the fixed cells and assign the free cells using `y`. -/
def fill (s : Finset C) (x y : C → L) (c : C) : L := if c ∈ s then x c else y c

/-- Conditional probability of a bit-pattern given labels on a fixed set. -/
noncomputable def pinnedChance (p : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ s, x c = p.value c then
    (Fintype.card L : ℝ)⁻¹ ^ (p.sites \ s).card else 0

private def freePart (p : Pattern C L) (s : Finset C) : Pattern C L :=
  ⟨p.sites \ s, p.value⟩

omit [Fintype L] [Nonempty L] in
private theorem split_hit (p : Pattern C L) (s : Finset C) (x y : C → L) :
    hit p (fill s x y) =
      if ∀ c ∈ p.sites ∩ s, x c = p.value c then hit (freePart p s) y else 0 := by
  have iff : (∀ c ∈ p.sites, fill s x y c = p.value c) ↔
      (∀ c ∈ p.sites ∩ s, x c = p.value c) ∧ (∀ c ∈ p.sites \ s, y c = p.value c) := by
    constructor
    · intro h
      exact ⟨fun c hc ↦ by simpa [fill,(mem_inter.mp hc).2] using h c (mem_inter.mp hc).1,
        fun c hc ↦ by simpa [fill,(mem_sdiff.mp hc).2] using h c (mem_sdiff.mp hc).1⟩
    · rintro ⟨h₁,h₂⟩ c hc
      by_cases hs : c ∈ s
      · simpa [fill,hs] using h₁ c (mem_inter.mpr ⟨hc,hs⟩)
      · simpa [fill,hs] using h₂ c (mem_sdiff.mpr ⟨hc,hs⟩)
  simp only [hit, freePart, iff]; split_ifs <;> simp_all

/-- The conditional mean uses only the pattern's own cell labels and the
number of them still unfixed. -/
theorem expect_pinned_hit (p : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y)) = pinnedChance p s x := by
  simp_rw [split_hit]
  by_cases h : ∀ c ∈ p.sites ∩ s, x c = p.value c
  · simp only [pinnedChance,ite_eq_left h,expect_hit,chance,freePart]
  · simp only [pinnedChance,ite_eq_right h,Fintype.expect_const]

private def combine (p q : Pattern C L) : Pattern C L :=
  ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩

/-- Conditional joint probability for a pair of bit-patterns. -/
noncomputable def jointChance (p q : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then pinnedChance (combine p q) s x else 0

omit [Fintype L] [Nonempty L] in
private theorem combined_hit (p q : Pattern C L) (y : C → L) :
    hit p y * hit q y =
      if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then hit (combine p q) y else 0 := by
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · have iff : (∀ c ∈ (combine p q).sites, y c = (combine p q).value c) ↔
        (∀ c ∈ p.sites, y c = p.value c) ∧ (∀ c ∈ q.sites, y c = q.value c) := by
      constructor
      · intro h
        refine ⟨fun c hcp ↦ by simpa [combine,hcp] using h c (mem_union_left _ hcp), ?_⟩
        intro c hcq
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp,hc c (mem_inter.mpr ⟨hcp,hcq⟩)] using h c (mem_union_right _ hcq)
        · simpa [combine,hcp] using h c (mem_union_right _ hcq)
      · rintro ⟨hp,hq⟩ c h
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp] using hp c hcp
        · simpa [combine,hcp] using hq c ((mem_union.mp h).resolve_left hcp)
    simp only [hit, iff]; split_ifs <;> simp_all
  · simp only [hc, ↓reduceIte, hit]
    split_ifs with hp hq
    · exact (hc (fun c h ↦ (hp c (mem_inter.mp h).1).symm.trans (hq c (mem_inter.mp h).2))).elim
    all_goals simp

/-- The joint conditional mean reads only the union of the two endpoint sets. -/
theorem expect_pinned_product (p q : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y) * hit q (fill s x y)) = jointChance p q s x := by
  simp_rw [combined_hit]
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · simp only [jointChance,ite_eq_left hc,expect_pinned_hit]
  · simp only [jointChance,ite_eq_right hc,Fintype.expect_const]

/-- After conditioning on fixed cell labels, patterns with disjoint endpoint sets
still have zero covariance. -/
theorem pinned_independent (p q : Pattern C L) (s : Finset C) (x : C → L)
    (hd : Disjoint p.sites q.sites) :
    jointChance p q s x = pinnedChance p s x * pinnedChance q s x := by
  rw [← expect_pinned_product]
  simp_rw [split_hit]
  have hfree : Disjoint (freePart p s).sites (freePart q s).sites :=
    hd.mono sdiff_subset sdiff_subset
  by_cases hp : ∀ c ∈ p.sites ∩ s, x c = p.value c <;>
    by_cases hq : ∀ c ∈ q.sites ∩ s, x c = q.value c <;>
      unfold pinnedChance
  · simp only [ite_eq_left hp,ite_eq_left hq]
    exact expect_hit_mul _ _ hfree
  · simp only [ite_eq_right hq,mul_zero,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]

variable {E : Type*} [Fintype E]

/-- The conditional squared deviation uses the squared mean shift and one covariance
per ordered pair of descriptors sharing a cell. The widths are the multiplicities
of cable or data bits represented by each descriptor. -/
theorem sparse_conditional_score (p : E → Pattern C L) (w : E → ℝ) (m : ℝ)
    (s : Finset C) (x : C → L) :
    (𝔼 y, ((∑ i, w i * hit (p i) (fill s x y)) - m)^2) =
      ((∑ i, w i * pinnedChance (p i) s x) - m)^2 +
      ∑ i, ∑ j with ¬ Disjoint (p i).sites (p j).sites,
        w i * w j * (jointChance (p i) (p j) s x - pinnedChance (p i) s x * pinnedChance (p j) s x) := by
  let X (i : E) (y : C → L) := w i * hit (p i) (fill s x y)
  let M (i : E) := w i * pinnedChance (p i) s x
  have hx (i : E) : (𝔼 y, X i y) = M i := by
    dsimp [X,M]; rw [← Finset.mul_expect, expect_pinned_hit]
  have hp (i j : E) : (𝔼 y, X i y * X j y) = w i * w j * jointChance (p i) (p j) s x := by
    simp only [X, mul_mul_mul_comm (w i) _ (w j)]
    rw [← Finset.mul_expect, expect_pinned_product]
  have hm : (𝔼 y, ∑ i, X i y) = ∑ i, M i := by rw [Finset.expect_sum_comm]; simp only [hx]
  have hsq : (𝔼 y, (∑ i, X i y)^2) = ∑ i, ∑ j, w i*w j*jointChance (p i) (p j) s x := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simpa only [mul_comm (X i _) (X j _)] using hp i j
  have localRow (i : E) :
      (∑ j with ¬ Disjoint (p i).sites (p j).sites, w i*w j *
        (jointChance (p i) (p j) s x - pinnedChance (p i) s x * pinnedChance (p j) s x)) =
      (∑ j, w i*w j * jointChance (p i) (p j) s x) - M i * ∑ j, M j := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : Disjoint (p i).sites (p j).sites
    · simp [h,M,pinned_independent _ _ _ _ h]; ring
    · simp [h,M]; ring
  change (𝔼 y, ((∑ i, X i y)-m)^2) = ((∑ i, M i)-m)^2 + _
  simp_rw [localRow]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp_rw [sub_sq]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.expect_mul, ← Finset.mul_expect, hm, hsq]
  ring

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGreedy.lean
section

/-!
# Deterministic minimization of conditional label scores

Section 8.1 fixes the labels in a public order, breaking ties by label order.
An explicit finite minimum and the tower identity for one uniform coordinate
show that the completed labeling costs at most the initial mean. The conditional
scores for cable and data bins are the sparse expressions in `CubeConditioning`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- Find the first minimum by scanning the finite indices in their natural order. -/
def firstMinimum {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β) : Fin (n+1) :=
  ((List.finRange (n+1)).argmin f).getD 0

/-- The result of the scan has value no greater than any other index. -/
theorem firstMinimum_le {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β)
    (i : Fin (n+1)) : f (firstMinimum f) ≤ f i := by
  cases h : (List.finRange (n+1)).argmin f with
  | none =>
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp h] at hm
    contradiction
  | some j =>
    simpa only [firstMinimum,h,Option.getD_some] using
      List.le_of_mem_argmin (List.mem_finRange i) (show j ∈ (List.finRange (n+1)).argmin f from h)

namespace Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [Nonempty L]

/-- Conditional mean of an arbitrary score, given the current fixed labels. -/
noncomputable def conditioned (f : (C → L) → ℝ) (s : Finset C) (x : C → L) : ℝ :=
  𝔼 y, f (fill s x y)

private def coordinateSwap (c : C) : L × (C → L) ≃ (C → L) × L where
  toFun p := (Function.update p.2 c p.1,p.2 c)
  invFun p := (p.1 c,Function.update p.1 c p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem mean_product {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa using Finset.expect_product univ univ f

/-- Averaging the possible values for one fresh cell recovers the parent score. -/
theorem conditioned_insert (f : (C → L) → ℝ) (s : Finset C) (x : C → L) {c : C}
    (hc : c ∉ s) : (𝔼 v, conditioned f (insert c s) (Function.update x c v)) =
      conditioned f s x := by
  let g (p : L × (C → L)) := f (fill (insert c s) (Function.update x c p.1) p.2)
  let h (p : (C → L) × L) := f (fill s x p.1)
  have same (p : L × (C → L)) : g p = h (coordinateSwap c p) := by
    apply congrArg f; funext j
    by_cases hj : j = c
    · subst j; simp [fill,coordinateSwap,hc]
    · simp [fill,coordinateSwap,hj]
  calc
    _ = 𝔼 p, g p := (mean_product g).symm
    _ = 𝔼 p, h p := Fintype.expect_equiv (coordinateSwap c) g h same
    _ = _ := by rw [mean_product]; simp only [h,Fintype.expect_const,conditioned]

/-- Fix labels in the supplied cell order, each time using the first minimizing symbol. -/
noncomputable def chooseLabels {z : ℕ} (f : (C → Fin (z+1)) → ℝ) :
    List C → Finset C → (C → Fin (z+1)) → (C → Fin (z+1))
  | [], _, x => x
  | c :: cs, s, x =>
    if c ∈ s then chooseLabels f cs s x else
      let score v := conditioned f (insert c s) (Function.update x c v)
      chooseLabels f cs (insert c s) (Function.update x c (firstMinimum score))

/-- Conditional expected cost never increases during the greedy traversal. -/
theorem chooseLabels_bound {z : ℕ} (f : (C → Fin (z+1)) → ℝ) (cs : List C)
    (s : Finset C) (x : C → Fin (z+1)) :
    conditioned f (cs.toFinset ∪ s) (chooseLabels f cs s x) ≤ conditioned f s x := by
  induction cs generalizing s x with
  | nil => simp [chooseLabels]
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ s := by ext; simp; grind
      simpa only [chooseLabels,ite_eq_left hc,he] using ih s x
    · let score v := conditioned f (insert c s) (Function.update x c v)
      have hmean : score (firstMinimum score) ≤ 𝔼 v, score v := by
        apply Finset.le_expect univ_nonempty; exact fun v _ ↦ firstMinimum_le score v
      have hr : (𝔼 v, score v) = conditioned f s x := conditioned_insert f s x hc
      have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ insert c s := by ext; simp
      rw [chooseLabels,ite_eq_right hc,he]
      exact (ih _ _).trans (hmean.trans hr.le)

/-- After every cell has been visited, the deterministic labeling's actual score
is at most the uniform mean. The initial labels are arbitrary. -/
theorem chooseLabels_le_mean {z : ℕ} (f : (C → Fin (z+1)) → ℝ) (cs : List C)
    (hcs : cs.toFinset = univ) (x : C → Fin (z+1)) :
    f (chooseLabels f cs ∅ x) ≤ 𝔼 y, f y := by
  have h := chooseLabels_bound f cs ∅ x
  have all (x y : C → Fin (z+1)) : fill univ x y = x := by ext; simp [fill]
  have none (x y : C → Fin (z+1)) : fill ∅ x y = y := by ext; simp [fill]
  simpa [hcs,conditioned,all,none,Fintype.expect_const] using h

end Balancing
end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelChoice.lean
section

/-!
# Deterministically balanced cell labels

The public greedy choice of labels realizes Lemma 8.2's two simultaneous budgets.
The statement works for any supplied visiting order covering the cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A]

/-- The specific greedy output obeys the cable and incoming-data bounds simultaneously. -/
theorem chosen_labels_balanced (z : ℕ) (src dst : E → C) (recv : A → C)
    (cs : List C) (hcs : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (z+1 : ℝ)^2 * (4*W*M) + (z+1) * (W*M) ≤ (W / (z+1 : ℝ)^2)^2) :
    let x := chooseLabels (deviation (L := Fin (z+1)) src dst recv) cs ∅ (fun _ ↦ 0)
    (∀ u v, load (cable src dst u v) x ≤ 4*W/(z+1 : ℝ)^2) ∧
      ∀ u, load (datum recv u) x ≤ 4*W/(z+1 : ℝ) := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    balanced_of_le_mean (L := Fin (z+1)) src dst recv W M hne hcable hdata hE hA
      (by simpa using hbudget) _ (chooseLabels_le_mean _ cs hcs (fun _ ↦ 0))

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeSparseRecords.lean
section

/-!
# Endpoint indexing for conditional-expectation records

In Section 8.1 the public computation processes compressed cable descriptors with
widths. Each covariance record concerns two descriptors sharing a cell and is
indexed at the at most three cells in their union. Fixing a different cell has
no effect on that record. Counting visits to these indices bounds the total work
over the traversal, without expanding the cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L E : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Nonempty L] [Fintype E] [DecidableEq E]

/-- The list of descriptors touching a cell, before any labels have been fixed. -/
def incident (sites : E → Finset C) (c : C) := univ.filter fun i ↦ c ∈ sites i

/-- Ordered covariance records. A descriptor also has its own self-pair record. -/
def overlapRecords (sites : E → Finset C) : Finset (E × E) :=
  univ.filter fun p ↦ ¬ Disjoint (sites p.1) (sites p.2)

/-- Listing pairs in each incidence list gives a quadratic bound in the maximum
number of descriptors at a single cell. -/
theorem overlapRecords_card (sites : E → Finset C) {M : ℕ}
    (hM : ∀ c, (incident sites c).card ≤ M) :
    (overlapRecords sites).card ≤ Fintype.card C * M^2 := by
  let lists (c : C) := (incident sites c) ×ˢ (incident sites c)
  have cover : overlapRecords sites = univ.biUnion lists := by
    ext p; simp [overlapRecords,lists,incident,Finset.not_disjoint_iff]
  rw [cover]
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _c : C, M^2 := Finset.sum_le_sum fun c _ ↦ by
      simp only [lists,Finset.card_product,sq]; exact Nat.mul_le_mul (hM c) (hM c)
    _ = _ := by simp

/-- Total indexed covariance visits over the entire traversal. This counts a
record once for each of its endpoint cells, even when the same pair shares two. -/
theorem overlapRecord_visits (sites : E → Finset C) {M : ℕ}
    (hM : ∀ c, (incident sites c).card ≤ M) (hr : ∀ i, (sites i).card ≤ 2) :
    (∑ c : C, ((overlapRecords sites).filter fun p ↦ c ∈ sites p.1 ∪ sites p.2).card) ≤
      3 * Fintype.card C * M^2 := by
  have support (p : E × E) (hp : p ∈ overlapRecords sites) : (sites p.1 ∪ sites p.2).card ≤ 3 := by
    have hinter : (sites p.1 ∩ sites p.2).Nonempty := by
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2
      exact ⟨c,mem_inter.mpr ⟨hc,hc'⟩⟩
    have hc := Finset.card_union_add_card_inter (sites p.1) (sites p.2)
    have := hinter.card_pos
    have := hr p.1
    have := hr p.2
    omega
  calc
    _ = ∑ p ∈ overlapRecords sites, (sites p.1 ∪ sites p.2).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Fintype.sum_ite_mem,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ ≤ ∑ _p ∈ overlapRecords sites, 3 := Finset.sum_le_sum support
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      calc
        _ ≤ (Fintype.card C * M^2) * 3 := Nat.mul_le_mul_right _ (overlapRecords_card _ hM)
        _ = _ := by ring

omit [Nonempty L] in
/-- An unaffected descriptor keeps its exact pinned chance during a trial assignment. -/
theorem pinnedChance_unchanged (p : Pattern C L) (s : Finset C) (x : C → L)
    (c : C) (hc : c ∉ p.sites) (v : L) :
    pinnedChance p (insert c s) (Function.update x c v) = pinnedChance p s x := by
  have hsites : p.sites ∩ insert c s = p.sites ∩ s := by ext; simp; grind
  have condition : (∀ i ∈ p.sites ∩ s, Function.update x c v i = p.value i) ↔
      ∀ i ∈ p.sites ∩ s, x i = p.value i := by
    have eq (i : C) (hi : i ∈ p.sites ∩ s) : Function.update x c v i = x i :=
      Function.update_of_ne (show i ≠ c from fun h ↦ hc (h ▸ (mem_inter.mp hi).1)) _ _
    exact ⟨fun h i hi ↦ (eq i hi).symm.trans (h i hi), fun h i hi ↦ (eq i hi).trans (h i hi)⟩
  simp only [pinnedChance,hsites,condition,Finset.sdiff_insert_of_notMem hc]

omit [Nonempty L] in
/-- A covariance is unchanged at every cell outside the union of its two supports. -/
theorem covariance_unchanged (p q : Pattern C L) (s : Finset C) (x : C → L)
    (c : C) (hc : c ∉ p.sites ∪ q.sites) (v : L) :
    jointChance p q (insert c s) (Function.update x c v) -
      pinnedChance p (insert c s) (Function.update x c v) *
      pinnedChance q (insert c s) (Function.update x c v) =
    jointChance p q s x - pinnedChance p s x * pinnedChance q s x := by
  rw [pinnedChance_unchanged p s x c (fun h ↦ hc (mem_union_left _ h)) v,
    pinnedChance_unchanged q s x c (fun h ↦ hc (mem_union_right _ h)) v]
  unfold jointChance
  split
  · rw [pinnedChance_unchanged _ s x c hc v]
  · rfl

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScoreUpdates.lean
section

/-!
# Updating the balancing score from incident descriptors

A trial label changes only the mean records touching that cell and the covariance
records indexed at it. One can consequently keep two running values per bin and
obtain the exact next score from the local lists. All arithmetic in the public
update is rational, including for the original integer cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L E : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Fintype E] [DecidableEq E]

/-- Rational mean of one bit-pattern after pinning a partial labeling. -/
def probability (p : Pattern C L) (s : Finset C) (x : C → L) : ℚ :=
  if ∀ c ∈ p.sites ∩ s, x c = p.value c then
    (Fintype.card L : ℚ)⁻¹ ^ (p.sites \ s).card else 0

/-- Rational joint mean for two bit-patterns. -/
def joint (p q : Pattern C L) (s : Finset C) (x : C → L) : ℚ :=
  if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then
    probability ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩ s x
  else 0

/-- Rational public arithmetic gives the exact real conditional mean. -/
theorem probability_cast (p : Pattern C L) (s : Finset C) (x : C → L) :
    (probability p s x : ℝ) = pinnedChance p s x := by
  unfold probability pinnedChance
  split <;> simp

/-- Rational joint means give the actual real conditional joint means. -/
theorem joint_cast (p q : Pattern C L) (s : Finset C) (x : C → L) :
    (joint p q s x : ℝ) = jointChance p q s x := by
  unfold joint jointChance
  split
  · exact probability_cast _ _ _
  · norm_num

/-- One compressed mean record with rational multiplicity. -/
def meanRecord (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (e : E) :=
  w e * probability (p e) s x

/-- One covariance record for an ordered pair of compressed descriptors. -/
def covRecord (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (e : E × E) :=
  w e.1*w e.2*(joint (p e.1) (p e.2) s x -
    probability (p e.1) s x * probability (p e.2) s x)

/-- The mean and variance values maintained for one label bin. -/
def moments (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) : ℚ × ℚ :=
  (∑ e, meanRecord p w s x e, ∑ e ∈ overlapRecords (fun i ↦ (p i).sites), covRecord p w s x e)

/-- Exact squared-deviation score from the two cached rational values. -/
def score (m : ℚ) (v : ℚ × ℚ) := (v.1-m)^2 + v.2

omit [DecidableEq E] in
/-- The cached rational score equals the conditional mean of the squared deviation. -/
theorem score_cast [Nonempty L] (p : E → Pattern C L) (w : E → ℚ) (m : ℚ)
    (s : Finset C) (x : C → L) :
    (score m (moments p w s x) : ℝ) =
      𝔼 y, ((∑ e, (w e : ℝ)*hit (p e) (fill s x y))-(m:ℝ))^2 := by
  rw [sparse_conditional_score]
  simp only [score,moments,meanRecord,covRecord,overlapRecords,Finset.sum_filter]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_sum,Rat.cast_mul,apply_ite Rat.cast,
    Rat.cast_zero,joint_cast,probability_cast,Fintype.sum_prod_type]

private theorem sum_update {T : Type*} [DecidableEq T] (I J : Finset T) (hJ : J ⊆ I)
    (f g : T → ℚ) (hout : ∀ e ∈ I, e ∉ J → f e = g e) :
    (∑ e ∈ I, f e) + ∑ e ∈ J, (g e-f e) = ∑ e ∈ I, g e := by
  rw [← Finset.sum_sdiff hJ (f := f), ← Finset.sum_sdiff hJ (f := g),
    Finset.sum_sub_distrib]
  have eq := Finset.sum_congr (s₁ := I \ J) rfl (fun e he ↦ hout e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)
  rw [eq]; ring

/-- Update the two public cached values using only incident mean and covariance
record IDs. Both lists can be constructed from the public endpoint data in advance. -/
def updateMoments (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (c : C) (v : L)
    (meanIDs : Finset E) (covIDs : Finset (E × E)) (old : ℚ × ℚ) : ℚ × ℚ :=
  let s' := insert c s
  let x' := Function.update x c v
  (old.1 + ∑ e ∈ meanIDs, (meanRecord p w s' x' e - meanRecord p w s x e),
    old.2 + ∑ e ∈ covIDs, (covRecord p w s' x' e - covRecord p w s x e))

/-- The public endpoint-indexed update agrees with recalculating the full moments. -/
theorem updateMoments_eq (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L)
    (c : C) (v : L) :
    let meanIDs := incident (fun e ↦ (p e).sites) c
    let covIDs := (overlapRecords (fun e ↦ (p e).sites)).filter fun e ↦
      c ∈ (p e.1).sites ∪ (p e.2).sites
    updateMoments p w s x c v meanIDs covIDs (moments p w s x) =
      moments p w (insert c s) (Function.update x c v) := by
  dsimp only [moments,updateMoments]
  apply Prod.ext
  · apply sum_update _ _ (Finset.subset_univ _)
    intro e _ h
    have hc : c ∉ (p e).sites := by simpa [incident] using h
    unfold meanRecord
    congr 1
    apply Rat.cast_injective (α := ℝ)
    rw [probability_cast,probability_cast,pinnedChance_unchanged _ _ _ _ hc]
  · apply sum_update _ _ (Finset.filter_subset _ _)
    intro e he hn
    have hc : c ∉ (p e.1).sites ∪ (p e.2).sites := fun h ↦ hn (mem_filter.mpr ⟨he,h⟩)
    unfold covRecord
    congr 1
    apply Rat.cast_injective (α := ℝ)
    push_cast
    simp only [joint_cast,probability_cast,covariance_unchanged _ _ _ _ _ hc v]

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePublicLabels.lean
section

/-!
# Executable rational public label choice

The public algorithm caches mean and variance for each cable or data bin.
Its inputs include lists of affected record IDs indexed by cell. A trial uses
the local updates and rational comparisons. Its output agrees with greedy
minimization of the full conditional real score.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C J E : Type*} [Fintype C] [DecidableEq C] [Fintype J] [Fintype E]
  [DecidableEq E] {z : ℕ}

/-- A compressed bin of weighted descriptors and its target mean. -/
structure Bin (C L E : Type*) where
  /-- Endpoint prescriptions for each public descriptor. -/
  pattern : E → Pattern C L
  /-- Width represented by the descriptor. -/
  weight : E → ℚ
  /-- Mean before any cells are pinned. -/
  target : ℚ

/-- Index lists for the trial update at one cell of one bin. -/
structure RecordIDs (E : Type*) where
  /-- Mean records incident to the cell. -/
  mean : Finset E
  /-- Overlapping descriptor pairs with the cell at an endpoint. -/
  covariance : Finset (E × E)

/-- The incidence lists determined by the public endpoints. -/
def index (b : Bin C (Fin (z+1)) E) (c : C) : RecordIDs E :=
  ⟨incident (fun e ↦ (b.pattern e).sites) c,
   (overlapRecords (fun e ↦ (b.pattern e).sites)).filter fun e ↦
     c ∈ (b.pattern e.1).sites ∪ (b.pattern e.2).sites⟩

/-- Full squared-deviation objective of a collection of bins. -/
noncomputable def binDeviation (bins : J → Bin C (Fin (z+1)) E) (x : C → Fin (z+1)) : ℝ :=
  ∑ j, ((∑ e, ((bins j).weight e : ℝ)*hit ((bins j).pattern e) x) - (bins j).target)^2

/-- Initial or reference moments for the bins under a partial labeling. -/
def initialMoments (bins : J → Bin C (Fin (z+1)) E) (s : Finset C) (x : C → Fin (z+1)) :=
  fun j ↦ moments (bins j).pattern (bins j).weight s x

/-- Update the entire array of bin moments from its cell-indexed lists. -/
def nextMoments (bins : J → Bin C (Fin (z+1)) E) (idx : J → C → RecordIDs E)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) (old : J → ℚ × ℚ) :=
  fun j ↦ updateMoments (bins j).pattern (bins j).weight s x c v
    (idx j c).mean (idx j c).covariance (old j)

/-- Evaluate the objective from the bin moments, with exact rational arithmetic. -/
def totalScore (bins : J → Bin C (Fin (z+1)) E) (cache : J → ℚ × ℚ) : ℚ :=
  ∑ j, score (bins j).target (cache j)

/-- Execute one least-minimizer scan per fresh cell. The mathematical finite functions
`idx` are the incidence tables supplied by the public reconstruction. -/
def publicLabels (bins : J → Bin C (Fin (z+1)) E) (idx : J → C → RecordIDs E) :
    List C → Finset C → (C → Fin (z+1)) → (J → ℚ × ℚ) → (C → Fin (z+1))
  | [], _, x, _ => x
  | c :: cs, s, x, old =>
    if c ∈ s then publicLabels bins idx cs s x old else
      let trials v := nextMoments bins idx s x c v old
      let v := firstMinimum (fun t ↦ totalScore bins (trials t))
      publicLabels bins idx cs (insert c s) (Function.update x c v) (trials v)

private theorem firstMinimum_ratCast (f : Fin (z+1) → ℚ) :
    firstMinimum (fun i ↦ (f i : ℝ)) = firstMinimum f := by
  have eq (l : List (Fin (z+1))) : l.argmin (fun i ↦ (f i : ℝ)) = l.argmin f := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.argmin_cons,List.argmin_cons,ih]
      cases l.argmin f <;> simp
  exact congrArg (fun o : Option (Fin (z+1)) ↦ o.getD 0) (eq _)

omit [DecidableEq E] in
private theorem totalScore_cast (bins : J → Bin C (Fin (z+1)) E)
    (s : Finset C) (x : C → Fin (z+1)) :
    (totalScore bins (initialMoments bins s x) : ℝ) = conditioned (binDeviation bins) s x := by
  simp only [totalScore,initialMoments,Rat.cast_sum,score_cast,conditioned,binDeviation]
  rw [Finset.expect_sum_comm]

/-- The finite rational algorithm with the public incidence tables outputs
exactly the same labeling as the full conditional expectation scan. -/
theorem publicLabels_eq (bins : J → Bin C (Fin (z+1)) E)
    (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    publicLabels bins (fun j ↦ index (bins j)) cs s x (initialMoments bins s x) =
      chooseLabels (binDeviation bins) cs s x := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [publicLabels,chooseLabels,ite_eq_left hc] using ih s x
    · have upd (v : Fin (z+1)) :
          nextMoments bins (fun j ↦ index (bins j)) s x c v (initialMoments bins s x) =
            initialMoments bins (insert c s) (Function.update x c v) := by
        funext j; exact updateMoments_eq _ _ _ _ _ _
      rw [publicLabels,chooseLabels,ite_eq_right hc,ite_eq_right hc]
      simp_rw [upd]
      have eq : firstMinimum (fun v ↦ conditioned (binDeviation bins) (insert c s) (Function.update x c v)) =
          firstMinimum (fun v ↦ totalScore bins (initialMoments bins (insert c s) (Function.update x c v))) := by
        simp_rw [← totalScore_cast]; exact firstMinimum_ratCast _
      rw [eq]
      exact ih _ _

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeCableChoice.lean
section

/-!
# Compressed cable labels and their bitwise loads

The public label scan runs on weighted descriptors. Expanding a descriptor of width
`w` into `w` bit indicators gives the identical objective. This identifies the
executable scan's output with the labeling satisfying Lemma 8.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] {z : ℕ}

/-- Individual bit positions of compressed public descriptors. -/
abbrev Bits {I : Type*} (w : I → ℕ) := (i : I) × Fin (w i)

/-- All ordered cable and incoming-data bins of the public label scan.
Unused descriptor kinds have zero width and empty support. -/
def labelBins (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :
    (Fin (z+1) × Fin (z+1)) ⊕ Fin (z+1) → Bin C (Fin (z+1)) (E ⊕ A)
  | .inl (u,t) =>
    ⟨Sum.elim (cable src dst u t) (fun _ ↦ ⟨∅, fun _ ↦ u⟩),
     Sum.elim (fun e ↦ w e) (fun _ ↦ 0), Fintype.card (Bits w)/(z+1 : ℚ)^2⟩
  | .inr u =>
    ⟨Sum.elim (fun _ ↦ ⟨∅,fun _ ↦ u⟩) (datum recv u),
     Sum.elim (fun _ ↦ 0) (fun a ↦ v a), Fintype.card (Bits v)/(z+1 : ℚ)⟩

/-- Summing over individual bits of a descriptor is multiplication by its width. -/
theorem sum_bits {I : Type*} [Fintype I] (w : I → ℕ) (f : I → ℝ) :
    (∑ i : Bits w, f i.1) = ∑ i : I, (w i : ℝ)*f i := by
  rw [Fintype.sum_sigma]; simp

omit [DecidableEq E] [DecidableEq A] in
/-- The objective computed from compressed descriptors equals the true bitwise objective. -/
theorem labelBins_deviation (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :
    binDeviation (labelBins (z := z) src dst recv w v) =
      deviation (L := Fin (z+1)) (fun b : Bits w ↦ src b.1) (fun b ↦ dst b.1)
        (fun b : Bits v ↦ recv b.1) := by
  funext x
  rw [binDeviation,deviation,Fintype.sum_sum_type]
  simp only [labelBins,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Rat.cast_natCast,
    Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,Rat.cast_div,Rat.cast_pow,
    Rat.cast_add,Rat.cast_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  congr 1
  · apply Finset.sum_congr rfl; intro p _
    rw [load]
    change ((∑ e, (w e : ℝ)*hit (cable src dst p.1 p.2 e) x)-_)^2 =
      ((∑ e : Bits w, hit (cable src dst p.1 p.2 e.1) x)-_)^2
    rw [sum_bits w (fun e ↦ hit (cable src dst p.1 p.2 e) x)]
  · apply Finset.sum_congr rfl; intro u _
    rw [load]
    change ((∑ a, (v a : ℝ)*hit (datum recv u a) x)-_)^2 =
      ((∑ a : Bits v, hit (datum recv u a.1) x)-_)^2
    rw [sum_bits v (fun a ↦ hit (datum recv u a) x)]

/-- The public executable labeling operating on weighted cable and data descriptors
meets the simultaneous bit-load bounds of Lemma 8.2. -/
theorem public_labels_balanced (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ)
    (cs : List C) (hcs : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card (Bits w) : ℝ) ≤ 2*W) (hdata : (Fintype.card (Bits v) : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun b : Bits w ↦ c ∈ ({src b.1,dst b.1} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b : Bits v ↦ c = recv b.1)).card ≤ M)
    (hbudget : (z+1 : ℝ)^2 * (4*W*M) + (z+1)*(W*M) ≤ (W/(z+1 : ℝ)^2)^2) :
    let bins := labelBins (z := z) src dst recv w v
    let x := publicLabels bins (fun j ↦ index (bins j)) cs ∅ (fun _ ↦ 0)
      (initialMoments bins ∅ (fun _ ↦ 0))
    (∀ u t, load (cable (fun b : Bits w ↦ src b.1) (fun b ↦ dst b.1) u t) x ≤
      4*W/(z+1 : ℝ)^2) ∧
      ∀ u, load (datum (fun b : Bits v ↦ recv b.1) u) x ≤ 4*W/(z+1 : ℝ) := by
  dsimp only
  rw [publicLabels_eq,labelBins_deviation]
  exact chosen_labels_balanced _ _ _ _ cs hcs W M (fun b ↦ hne b.1) hcable hdata hE hA hbudget

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import OAI.Computability.BorderVNP.ParseBatchRecordsValid
import OAI.Computability.VPVNP.RAMTapeWordSimple
import OAI.Computability.VPVNP.StructuredStackCount
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import OAI.Computability.VPVNP.RAMTapeSuccessorFields
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

-- OAI/Computability/BorderVNP/TeamProbeWordLift.lean
section

/-! # Appending a high zero bit to a physical RAM operand

Every read/write sort pair uses an extra phase bit in its address ordinal. The
ordinary RAM still has its full address space. Before staging the five sorter
words, a fixed table overwrites each scratch copy of a RAM operand by its exact
zero extension. Both the source and all unrelated stacks are preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP RAMTape SuccessorFields SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Clear the old copy, push its high zero, then prepend the low bits of the unchanged source. -/
def extendWord (src dst tmp : K) : FiniteRoutine K :=
  ((clear dst).followedBy (FiniteRoutine.ofRoutine (Routine.push dst false))).followedBy
    (prependCopy src dst tmp)

/-- Bit-exact zero extension. The width of the RAM word affects only the execution time. -/
theorem extendWord_runs (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : Stacks K) (hs : s tmp = []) :
    (extendWord src dst tmp).Runs ((s dst).length + 5*(s src).length + 4) s
      (Function.update s dst (s src ++ [false])) := by
  let u := Function.update s dst []
  let v := Function.update s dst [false]
  have a := clear_runs dst s
  have b : (FiniteRoutine.ofRoutine (Routine.push dst false)).Runs 1 u v := by
    change (Routine.push dst false).Runs _ _ _
    simpa [u, v, Function.update_idem] using Routine.runs_push dst false u
  have c := prependCopy_runs src dst tmp hsd hst hdt v (by simpa [v, hdt.symm] using hs)
  simpa only [extendWord, u, v, Function.update_of_ne hsd, Function.update_self, Function.update_idem,
    show (s dst).length+1+1+(5*(s src).length+2) = (s dst).length+5*(s src).length+4 by omega] using
      (a.followedBy b).followedBy c

/-- Straight-line table of zero extensions, one per operand. -/
def extendAll {ι : Type} (tmp : K) (src dst : ι → K) : List ι → FiniteRoutine K
  | [] => .ret
  | k :: ks => (extendWord (src k) (dst k) tmp).followedBy (extendAll tmp src dst ks)

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamProbeEmit.lean
section

/-! # Appending an arbitrary ordinary or burst probe to the physical sorter

The four source ports contain the full logical RAM words. The fixed callback preserves
them, zero-extends them into one-bit-wider work registers, then emits the read half
and write half of the probe at the common tick. This supports every logical RAM address
and every previous and resulting word, including values at the top of the word range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

variable {w H : ℕ}

/-- Companion-paper record prescribed by the four current RAM registers. -/
def probe (z : Operand → Word w) : TeamRecords.Record (Word w) :=
  ⟨(z .address).val, (z .tick).val, z .before, z .after⟩

/-- Extra width gives an unused phase bit at both ends of the whole address space. -/
theorem probeFits (z : Operand → Word w) : TeamTapeSorting.ProbeFits (widenRecord (probe z)) :=
  probeFits_widenRecord (probe z) (z .address).isLt (z .tick).isLt

/-- Both physical emissions are exactly the old read/write pair of the widened logical probe. -/
theorem halves_eq_pair (z : Operand → Word w) :
    [half (widen ∘ z) false, half (widen ∘ z) true] =
      TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z) := by
  have hf := (probeFits z).1
  change 2*(z .address).val+1 < 2^(w+1) at hf
  simp only [TeamTapeSorting.wordPair, List.cons.injEq, and_true]
  constructor <;> apply WordRecord.record_injective <;>
    simp [half, probe, widenRecord, widen, WordRecord.record, WordRecord.ofRecord,
      TeamRecords.inputRecord, TeamRecords.outputRecord,
      Nat.mod_eq_of_lt (show 2*(z .address).val < 2^(w+1) by omega), Nat.mod_eq_of_lt hf]

private def widenedBank (ks : List Operand) (z : Operand → Word w) (s : Stacks Port) : Stacks Port
  | .lifted i => if i ∈ ks then BurstRAM.wordBits (widen (z i)) else s (.lifted i)
  | k => s k

private theorem widenAll_runs (ks : List Operand) (z : Operand → Word w) (s : Stacks Port)
    (hz : ∀ k, s (.operand k) = BurstRAM.wordBits (z k)) (ht : s .temp = [])
    (hold : ∀ k, (s (.lifted k)).length ≤ w+1) :
    ∃ t ≤ ks.length*(6*w+5)+1, (extendAll .temp Port.operand Port.lifted ks).Runs t s (widenedBank ks z s) := by
  induction ks generalizing s with
  | nil =>
    have he : widenedBank [] z s = s := by funext k; cases k <;> simp [widenedBank]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    let u := Function.update s (.lifted k) (BurstRAM.wordBits (widen (z k)))
    have head := extendWord_runs (.operand k) (.lifted k) .temp (by simp) (by simp) (by simp) s ht
    rw [hz, length_wordBits, ← wordBits_widen] at head
    have hu (i) : u (.operand i) = BurstRAM.wordBits (z i) := by simpa [u] using hz i
    have hlen (i) : (u (.lifted i)).length ≤ w+1 := by
      by_cases hi : i = k
      · simp [u, hi]
      · simpa [u, hi] using hold i
    obtain ⟨t, htime, tail⟩ := ih u hu (by simpa [u] using ht) hlen
    have hbank : widenedBank ks z u = widenedBank (k::ks) z s := by
      funext p
      cases p with
      | lifted i => by_cases hi : i=k <;> simp [widenedBank, u, hi]
      | _ => simp [widenedBank, u]
    rw [hbank] at tail
    refine ⟨_, ?_, head.followedBy tail⟩
    rw [List.length_cons, Nat.succ_mul ks.length (6*w+5)]; have := hold k; omega

private def operands : List Operand := [.address, .tick, .before, .after]

private theorem mem_operands (k : Operand) : k ∈ operands := by cases k <;> decide

/-- One reusable fixed stack table. Scratch copies from the last probe may still be present. -/
def program : FiniteRoutine Port :=
  (extendAll .temp Port.operand Port.lifted operands).followedBy
    ((emitHalf false).followedBy (emitHalf true))

/-- Interface at the four arbitrary word operands and the current physical sorter buffer. -/
structure Staged (hw : 2 ≤ w+1) (H : ℕ) (z : Operand → Word w)
    (rs : List (WordRecord (w+1))) (s : Stacks Port) : Prop where
  operands : ∀ k, s (.operand k) = BurstRAM.wordBits (z k)
  scratch : s .temp = []
  work : ∀ k, (s (.lifted k)).length ≤ w+1
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ w+1

/-- Explicit deterministic bound and postcondition for appending the read of the old word
and write of the new word. The same four RAM inputs remain available on return. -/
theorem runs {hw : 2 ≤ w+1} {z : Operand → Word w} {rs : List (WordRecord (w+1))}
    {s : Stacks Port} (hs : Staged hw H z rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 154*w+207 ∧ program.Runs t s out ∧
      Staged hw H z (rs ++ TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z)) out := by
  obtain ⟨t, htime, lift⟩ := widenAll_runs operands z s hs.operands hs.scratch hs.work
  let u := widenedBank operands z s
  have ready : Ready hw H (widen ∘ z) rs u :=
    ⟨fun k => by simp [u, widenedBank, mem_operands], hs.buffer, hs.fields⟩
  have hbound := (probeFits z).1
  change 2*(z .address).val+1 < 2^(w+1) at hbound
  obtain ⟨n, mid, hn, one, hm, preserved, htmp⟩ :=
    emitHalf_runs (phase := false) ready (by change 2*(z .address).val+0 < 2^(w+1); omega) (by omega)
  obtain ⟨m, out, hm', two, hend, hsaved, htmp'⟩ :=
    emitHalf_runs (phase := true) hm hbound (by simp; omega)
  have he : (rs ++ [half (widen ∘ z) false]) ++ [half (widen ∘ z) true] =
      rs ++ TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z) := by
    rw [← halves_eq_pair, List.append_assoc]; rfl
  rw [he] at hend
  refine ⟨_, out, ?_, lift.followedBy (one.followedBy two), ?_⟩
  · change t ≤ 4*(6*w+5)+1 at htime; omega
  · exact ⟨fun k => (hsaved k).trans ((preserved k).trans (hs.operands k)),
      htmp'.trans (htmp.trans hs.scratch), fun k => by rw [hend.lifted k, length_wordBits],
      hend.buffer, hend.fields⟩

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamWordAssignments.lean
section

/-! # Overwriting words between the RAM registers and physical probe slots

Clearing the destination and prepending a preserved source copies one complete word in
its original little-endian order. Sequencing the copies leaves the common scratch empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamWords

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Overwrite a separate destination by the complete source word. -/
def assign (src dst tmp : K) : FiniteRoutine K :=
  (clear dst).followedBy (SuccessorFields.prependCopy src dst tmp)

/-- A complete copy is linear in the old destination length and source word width. -/
theorem assign_runs (src dst tmp : K) (hd : src ≠ dst) (ht : src ≠ tmp) (dt : dst ≠ tmp)
    (s : Stacks K) (blank : s tmp = []) :
    (assign src dst tmp).Runs ((s dst).length + 5*(s src).length + 3) s
      (Function.update s dst (s src)) := by
  have a := clear_runs dst s
  have b := SuccessorFields.prependCopy_runs src dst tmp hd ht dt (Function.update s dst [])
    (by simpa [dt.symm] using blank)
  simpa only [assign, Function.update_of_ne hd, Function.update_self, Function.update_idem, List.append_nil,
    show (s dst).length + 1 + (5*(s src).length+2) = (s dst).length+5*(s src).length+3 by omega] using
    a.followedBy b

end TeamWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamBurstProbeGuard.lean
section

/-! # Checking a burst probe against its cap and address space

The controller preserves all three RAM operands. It consumes their temporary copies in
little-endian order, subtracting the requested length from the cap and adding it to
the starting address. A carry out of the address sum is legal precisely when every
lower sum bit was zero, so a half-open interval may end at the address-space boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstGuard

open VPVNP RAMTape BurstRAM TapeWord

/-- Original operands, their disposable copies, the common copy scratch, and the verdict stack. -/
inductive Port
  | address | length | cap | addressCopy | lengthCopy | capCopy | temp | flag
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- Three one-bit registers carried from a less significant column to the next. -/
private structure Flags where
  carry : Bool
  nonzero : Bool
  borrow : Bool
  deriving DecidableEq, Fintype

private def initial : Flags := ⟨false, false, false⟩

private def next (f : Flags) (a q c : Bool) : Flags :=
  let digit := addBit f.carry a q
  ⟨digit.2, f.nonzero || digit.1, (subBit f.borrow c q).2⟩

private def ok (f : Flags) : Bool := !f.borrow && !(f.carry && f.nonzero)

private def test (f : Flags) (as qs cs : List Bool) : Prop :=
  value qs + f.borrow.toNat ≤ value cs ∧
    value as + value qs + f.carry.toNat + f.nonzero.toNat ≤ 2^as.length

private instance (f : Flags) (as qs cs : List Bool) : Decidable (test f as qs cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem subtract_column (b q c : Bool) (x y : ℕ) :
    q.toNat + 2*x + b.toNat ≤ c.toNat + 2*y ↔ x + (subBit b c q).2.toNat ≤ y := by
  cases b <;> cases q <;> cases c <;> simp [subBit] <;> omega

private theorem add_column (k z a q : Bool) (x y limit : ℕ) :
    a.toNat + 2*x + (q.toNat + 2*y) + k.toNat + z.toNat ≤ limit*2 ↔
      x + y + (addBit k a q).2.toNat + (z || (addBit k a q).1).toNat ≤ limit := by
  cases k <;> cases z <;> cases a <;> cases q <;> simp [addBit] <;> omega

private theorem test_cons (f : Flags) (a q c : Bool) (as qs cs : List Bool) :
    test f (a :: as) (q :: qs) (c :: cs) ↔ test (next f a q c) as qs cs := by
  simp only [test, next, value, List.length_cons, pow_succ, subtract_column, add_column]

private theorem ok_nil (f : Flags) : ok f = decide (test f [] [] []) := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> decide

private inductive Phase
  | address (f : Flags)
  | length (f : Flags) (a : Bool)
  | cap (f : Flags) (a q : Bool)
  | finish (b : Bool)
  deriving Fintype

private def readCopies : Routine Port Phase where
  entry := .address initial
  code
    | .address f => .pop .addressCopy fun v => some (v.elim (.finish (ok f)) (.length f))
    | .length f a => .pop .lengthCopy fun v => some (v.elim (.finish false) (.cap f a))
    | .cap f a q => .pop .capCopy fun v => some (v.elim (.finish false) (fun c => .address (next f a q c)))
    | .finish b => .push .flag b none

private def frame (s : Stacks Port) (as qs cs flags : List Bool) : Stacks Port
  | .addressCopy => as | .lengthCopy => qs | .capCopy => cs | .flag => flags
  | k => s k

private theorem write_address (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .addressCopy bits = frame s bits qs cs fs := by
  funext i; cases i <;> rfl

private theorem write_length (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .lengthCopy bits = frame s as bits cs fs := by
  funext i; cases i <;> rfl

private theorem write_cap (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .capCopy bits = frame s as qs bits fs := by
  funext i; cases i <;> rfl

private theorem write_flag (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .flag bits = frame s as qs cs bits := by
  funext i; cases i <;> rfl

private theorem read_runs (s : Stacks Port) (flags : List Bool) (f : Flags) (as qs cs : List Bool)
    (hq : as.length = qs.length) (hc : as.length = cs.length) :
    StackRuns readCopies.standalone (3*as.length+2) (some (.address f)) (frame s as qs cs flags)
      none (frame s [] [] [] (decide (test f as qs cs) :: flags)) := by
  induction as generalizing f qs cs with
  | nil =>
    cases qs <;> cases cs <;> simp_all only [List.length_cons, List.length_nil, Nat.zero_ne_add_one]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simp only [frame, write_address, write_flag, List.tail_nil, ok_nil]
    exact .nil ..
  | cons a as ih =>
    cases qs with
    | nil => simp at hq
    | cons q qs =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        rw [List.length_cons, show 3*(as.length+1)+2 = ((3*as.length+2)+1)+1+1 by omega]
        refine .cons (.pop rfl) (.cons (.pop rfl) (.cons (.pop rfl) ?_))
        simp only [frame, write_address, write_length, write_cap, List.head?_cons, List.tail_cons, Option.elim_some]
        simpa only [test_cons] using ih (next f a q c) qs cs (Nat.succ.inj hq) (Nat.succ.inj hc)

/-- Fixed finite routine for validating one burst. It pushes one decision bit. -/
def program : FiniteRoutine Port :=
  (((SuccessorFields.prependCopy .address .addressCopy .temp).followedBy
     (SuccessorFields.prependCopy .length .lengthCopy .temp)).followedBy
     (SuccessorFields.prependCopy .cap .capCopy .temp)).followedBy (.ofRoutine readCopies)

/-- Input representation for the guard, including all four initially empty work stacks. -/
structure Ready {w : ℕ} (a q c : Word w) (s : Stacks Port) : Prop where
  /-- Little-endian address. -/
  address : s .address = wordBits a
  /-- Little-endian requested length. -/
  length : s .length = wordBits q
  /-- Little-endian public cap. -/
  cap : s .cap = wordBits c
  /-- No pending address-copy bits. -/
  addressCopy : s .addressCopy = []
  /-- No pending length-copy bits. -/
  lengthCopy : s .lengthCopy = []
  /-- No pending cap-copy bits. -/
  capCopy : s .capCopy = []
  /-- The shared copy scratch is clean. -/
  temp : s .temp = []

/-- The complete physical guard costs exactly eighteen instructions per bit and eight
instructions for empty scans and the verdict. The sole change to the bank is the new flag. -/
theorem runs {w : ℕ} (a q c : Word w) (s : Stacks Port) (h : Ready a q c s) :
    program.Runs (18*w+8) s
      (Function.update s .flag (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: s .flag)) := by
  let as := wordBits a
  let qs := wordBits q
  let cs := wordBits c
  let fs := s .flag
  have clean : frame s [] [] [] fs = s := by
    funext i; cases i <;> first | rfl | exact h.addressCopy.symm | exact h.lengthCopy.symm | exact h.capCopy.symm
  have h1 := SuccessorFields.prependCopy_runs Port.address .addressCopy .temp (by decide) (by decide)
    (by decide) (frame s [] [] [] fs) h.temp
  have h2 := SuccessorFields.prependCopy_runs Port.length .lengthCopy .temp (by decide) (by decide)
    (by decide) (frame s as [] [] fs) h.temp
  have h3 := SuccessorFields.prependCopy_runs Port.cap .capCopy .temp (by decide) (by decide)
    (by decide) (frame s as qs [] fs) h.temp
  simp only [frame, write_address, h.address, length_wordBits, List.append_nil] at h1
  simp only [frame, write_length, h.length, length_wordBits, List.append_nil] at h2
  simp only [frame, write_cap, h.cap, length_wordBits, List.append_nil] at h3
  have h4 := read_runs s fs initial as qs cs (by simp [as, qs]) (by simp [as, cs])
  have he : test initial as qs cs ↔ q.val ≤ c.val ∧ a.val+q.val ≤ 2^w := by
    simp [test, initial, as, qs, cs, value_wordBits]
  have h4' : (FiniteRoutine.ofRoutine readCopies).Runs (3*w+2) (frame s as qs cs fs)
      (frame s [] [] [] (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs)) := by
    change StackRuns readCopies.standalone (3*w+2) (some (.address initial)) _ none _
    simpa only [as, length_wordBits, he] using h4
  have all := ((h1.followedBy h2).followedBy h3).followedBy h4'
  rw [← write_flag s [] [] [] fs (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs), clean] at all
  simpa only [program, show 5*w+2+(5*w+2)+(5*w+2)+(3*w+2) = 18*w+8 by omega] using all

/-- Every continuation receives the decision and the exact remaining fuel. -/
theorem allStops {w : ℕ} (a q c : Word w) (s : Stacks Port) (h : Ready a q c s)
    (cont : ℕ → Stacks Port → Prop) (fuel : ℕ) :
    program.body.AllStops cont (fuel+(18*w+8)) s ↔
      cont fuel (Function.update s .flag (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: s .flag)) :=
  (runs a q c s h).allStops_iff cont fuel

end TeamBurstGuard

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeHandoffCodec.lean
section

/-!
# Physical decoding and serialization of a team successor frame

The status occupies one bit. The finite register count fixes the field order
in the control table. A reusable unary width stack delimits each field, so the
same table handles every word width. Both routines leave the following link
data at the indicated suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Codec

open VPVNP RAMTape BurstRAM

/-- Physical link, unary word width, scratch space, status and individual word stacks. -/
inductive Port (k : ℕ) where
  | wire | width | tmp | tag | field (i : Fin (k + 2))
  deriving DecidableEq, Fintype

variable {w k : ℕ}

private theorem words_length (f : Frame w k) : f.words.length = k + 2 := by
  cases f <;> simp [Frame.words]

/-- The word held on an individual field stack after decoding. -/
def fields (f : Frame w k) (i : Fin (k + 2)) : List Bool :=
  wordBits (f.words.get (Fin.cast (words_length f).symm i))

theorem fields_length (f : Frame w k) (i : Fin (k + 2)) : (fields f i).length = w :=
  length_wordBits _

theorem fields_flatten (f : Frame w k) :
    (List.ofFn (fields f)).flatten = f.words.flatMap wordBits := by
  have h := List.ofFn_congr (words_length f) (fun i => wordBits (f.words.get i))
  unfold fields
  rw [← h, List.ofFn_comp', List.ofFn_get, List.flatMap_def]

/-- The wire before decoding, with the unary width and empty destination stacks. -/
def incoming (k w : ℕ) (raw : List Bool) : Stacks (Port k)
  | .wire => raw
  | .width => List.replicate w true
  | _ => []

/-- Physical status and words of a frame, with subsequent wire bits ready to read. -/
def bank (f : Frame w k) (suffix : List Bool) : Stacks (Port k)
  | .wire => suffix
  | .width => List.replicate w true
  | .tmp => []
  | .tag => [f.halted]
  | .field i => fields f i

private def wordPorts (i : Fin (k + 2)) : SuccessorFields.WordPort → Port k
  | .input => .wire
  | .width => .width
  | .tmp => .tmp
  | .out => .field i

private theorem wordPorts_injective (i : Fin (k + 2)) : Function.Injective (wordPorts i) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private def readWord (i : Fin (k + 2)) : FiniteRoutine (Port k) :=
  .ofStackCode SuccessorFields.wordCode (wordPorts i) .collect (fun q => decide (q = .done))

private theorem readWord_runs (i : Fin (k + 2)) (s : Stacks (Port k)) (data tail : List Bool)
    (hin : s .wire = data ++ tail) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) : (readWord i).Runs (6 * data.length + 2) s
      (Function.update (Function.update s .wire tail) (.field i) (data ++ s (.field i))) := by
  let small := s ∘ wordPorts i
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective i)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro j
    cases j <;> simp [wordPorts, small]
  · intro j hj
    have hi : j ≠ .wire := Ne.symm (hj .input)
    have ho : j ≠ .field i := Ne.symm (hj .out)
    simp [hi, ho]

private def readWords : List (Fin (k + 2)) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (readWord i).followedBy (readWords is)

private def afterRead (s : Stacks (Port k)) (data : Fin (k + 2) → List Bool)
    (is : List (Fin (k + 2))) (tail : List Bool) : Stacks (Port k)
  | .wire => tail
  | .field i => if i ∈ is then data i ++ s (.field i) else s (.field i)
  | p => s p

private theorem readWords_runs (data : Fin (k + 2) → List Bool) (hdata : ∀ i, (data i).length = w)
    (is : List (Fin (k + 2))) (hd : is.Nodup) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = is.flatMap data ++ tail) (hw : s .width = List.replicate w true)
    (ht : s .tmp = []) :
    (readWords is).Runs (is.length * (6 * w + 2) + 1) s (afterRead s data is tail) := by
  induction is generalizing s with
  | nil =>
    have he : afterRead s data [] tail = s := by
      funext p
      cases p <;> simp_all [afterRead]
    rw [he, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap data ++ tail
    let mid := Function.update (Function.update s .wire rest) (.field i) (data i ++ s (.field i))
    have first : (readWord i).Runs (6 * w + 2) s mid := by
      rw [← hdata i]
      exact readWord_runs i s (data i) rest (by simpa [rest, List.append_assoc] using hin)
        (by simpa [hdata] using hw) ht
    obtain ⟨hni, hdis⟩ := List.nodup_cons.mp hd
    have last := ih hdis mid (by simp [mid, rest])
      (by simpa [mid] using hw) (by simpa [mid] using ht)
    have he : afterRead mid data is tail = afterRead s data (i :: is) tail := by
      funext p
      cases p with
      | field j => by_cases hj : j = i <;> simp_all [afterRead, mid]
      | wire | tag | width | tmp => simp [afterRead, mid]
    rw [he] at last
    rw [List.length_cons, Nat.add_mul, Nat.one_mul,
      show is.length * (6 * w + 2) + (6 * w + 2) + 1 =
        (6 * w + 2) + (is.length * (6 * w + 2) + 1) by omega]
    exact first.followedBy last

private def readTag (k : ℕ) : FiniteRoutine (Port k) :=
  .ofRoutine (Routine.popCase .wire (Routine.halt false)
    (Routine.push .tag false) (Routine.push .tag true))

private theorem readTag_runs (b : Bool) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = b :: tail) :
    (readTag k).Runs 2 s (Function.update (Function.update s .wire tail) .tag (b :: s .tag)) := by
  have push := Routine.runs_push (.tag : Port k) b (Function.update s .wire tail)
  simp only [Function.update_of_ne (show (Port.tag : Port k) ≠ .wire by simp)] at push
  cases b with
  | false => exact Routine.runs_popCase_false _ _ _ _ hin push
  | true => exact Routine.runs_popCase_true _ _ _ _ hin push

/-- Pop the status and then the fixed number of word fields. A missing tag or
premature end in a word reaches a rejecting halt. -/
def decode (k : ℕ) : FiniteRoutine (Port k) :=
  (readTag k).followedBy (readWords (List.finRange (k + 2)))

private theorem field_order (f : Frame w k) :
    (List.finRange (k + 2)).flatMap (fields f) = f.words.flatMap wordBits := by
  rw [List.flatMap_def, ← List.ofFn_eq_map, fields_flatten]

/-- Decode the actual checked link bits, including canonical zero PC and
registers for a halted predecessor. The width stack is restored even at width zero. -/
theorem decode_runs (f : Frame w k) (suffix : List Bool) :
    (decode k).Runs ((k + 2) * (6 * w + 2) + 3)
      (incoming k w (f.bits ++ suffix)) (bank f suffix) := by
  let raw := incoming k w (f.bits ++ suffix)
  let tail := f.words.flatMap wordBits ++ suffix
  let mid := Function.update (Function.update raw .wire tail) .tag [f.halted]
  have first : (readTag k).Runs 2 raw mid := readTag_runs f.halted raw tail rfl
  have last := readWords_runs (fields f) (fields_length f) (List.finRange (k + 2))
    (List.nodup_finRange _) mid suffix (by simp [mid, tail, field_order])
    (by simp [mid, raw, incoming]) (by simp [mid, raw, incoming])
  have he : afterRead mid (fields f) (List.finRange (k + 2)) suffix = bank f suffix := by
    funext p
    cases p <;> simp [afterRead, bank, mid, raw, incoming]
  rw [he, List.length_finRange] at last
  rw [show (k + 2) * (6 * w + 2) + 3 = 2 + ((k + 2) * (6 * w + 2) + 1) by omega]
  exact first.followedBy last

private def prependWords : List (Fin (k + 2)) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (prependWords is).followedBy (SuccessorFields.prependCopy (.field i) .wire .tmp)

private theorem prependWords_runs (is : List (Fin (k + 2))) (s : Stacks (Port k))
    (ht : s .tmp = []) (hw : ∀ i, (s (.field i)).length = w) :
    (prependWords is).Runs (is.length * (5 * w + 2) + 1) s
      (Function.update s .wire (is.flatMap (fun i => s (.field i)) ++ s .wire)) := by
  induction is with
  | nil =>
    simp only [prependWords, List.length_nil, Nat.zero_mul, Nat.zero_add, List.flatMap_nil,
      List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | cons i is ih =>
    let tail := is.flatMap (fun j => s (.field j)) ++ s .wire
    let mid := Function.update s .wire tail
    have first : (prependWords is).Runs (is.length * (5 * w + 2) + 1) s mid := ih
    have last := SuccessorFields.prependCopy_runs (Port.field i) .wire .tmp
      (by simp) (by simp) (by simp) mid (by simpa [mid] using ht)
    simp only [mid, Function.update_of_ne (show Port.field i ≠ .wire by simp), hw,
      Function.update_self, Function.update_idem] at last
    rw [List.length_cons, Nat.add_mul, Nat.one_mul,
      show is.length * (5 * w + 2) + (5 * w + 2) + 1 =
        is.length * (5 * w + 2) + 1 + (5 * w + 2) by omega]
    simp only [List.flatMap_cons, List.append_assoc]
    exact first.followedBy last

/-- Restore each source field while serializing onto the outgoing link, then prepend the status. -/
def serialize (k : ℕ) : FiniteRoutine (Port k) :=
  (prependWords (List.finRange (k + 2))).followedBy (SuccessorFields.prependCopy .tag .wire .tmp)

/-- The outgoing wire contains the canonical successor frame followed by its original suffix. -/
theorem serialize_runs (f : Frame w k) (suffix : List Bool) :
    (serialize k).Runs ((k + 2) * (5 * w + 2) + 8) (bank f suffix)
      (Function.update (bank f suffix) .wire (f.bits ++ suffix)) := by
  let mid := Function.update (bank f suffix) .wire (f.words.flatMap wordBits ++ suffix)
  have first : (prependWords (List.finRange (k + 2))).Runs
      ((k + 2) * (5 * w + 2) + 1) (bank f suffix) mid := by
    simpa only [List.length_finRange, bank, field_order, mid] using
      prependWords_runs (List.finRange (k + 2)) (bank f suffix) rfl (fields_length f)
  have last := SuccessorFields.prependCopy_runs (Port.tag : Port k) .wire .tmp
    (by simp) (by simp) (by simp) mid (by simp [mid, bank])
  simpa [serialize, mid, bank, Frame.bits, Nat.add_assoc] using first.followedBy last

end TeamTapeHandoff.Codec

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeHandoffLink.lean
section

/-!
# Physical sender and receiver on a shared team link

The sender builds its message from the local field stacks before comparing it
with the guessed link. At the other endpoint the receiver reads those same
shared bits before the next part of its incident stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Link

open VPVNP.RAMTape

variable {w k : ℕ}

/-- The codec workspace and the independent incoming guess of the outgoing wire. -/
abbrev Port (k : ℕ) := Codec.Port k ⊕ Unit

/-- The fixed states of the sender's word serializer and bit comparison. -/
abbrev State (k : ℕ) := (Codec.serialize k).State ⊕ CompareState

private def afterWrite : Option (Codec.serialize k).State → State k
  | some q => .inl q
  | none => .inr (.left true)

private def comparePort : Bool → Port k
  | false => .inl .wire
  | true => .inr ()

private theorem comparePort_injective : Function.Injective (@comparePort k) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

/-- The sender serializes the locally computed fields onto its wire workspace,
then compares that stack with the physical candidate until the first end test. -/
def sender (k : ℕ) : StackCode (Port k) (State k)
  | .inl q => ((Codec.serialize k).body.code q).rename Sum.inl afterWrite
  | .inr q => (compareCode q).rename comparePort Sum.inr

/-- Workspace with the local successor fields and the physical guess on a separate stack. -/
def senderBank (f : Frame w k) (raw : List Bool) : Stacks (Port k) :=
  Sum.elim (Codec.bank f []) (fun _ => raw)

/-- Sender execution starts at the entry instruction of the width-independent serializer. -/
def entry (k : ℕ) : State k := .inl (Codec.serialize k).body.entry

/-- Every raw guess, including a truncated or overlong one, reaches the comparison outcome
after the stated number of bit instructions. Only the wire and guess stacks may be consumed. -/
theorem sender_run (f : Frame w k) (raw : List Bool) :
    ∃ out, StackRuns (sender k)
      ((k + 2) * (5 * w + 2) + 8 + (2 * min (1 + (k + 2) * w) raw.length + 2))
      (entry k) (senderBank f raw) (.inr (.done (decide (f.bits = raw)))) out ∧
      ∀ p : Codec.Port k, p ≠ .wire → out (.inl p) = Codec.bank f [] p := by
  let start := senderBank f raw
  let staged := Function.update (Codec.bank f []) .wire f.bits
  let mid : Stacks (Port k) := Sum.elim staged (fun _ => raw)
  have serialize := Codec.serialize_runs f []
  rw [List.append_nil] at serialize
  have first := serialize.lift (target := sender k) Sum.inl Sum.inl_injective
    afterWrite start (fun q h => by cases q <;> first | rfl | contradiction)
  have hstart : installStacks Sum.inl start (Codec.bank f []) = start :=
    installStacks_eq Sum.inl_injective start _ (fun _ => rfl)
  have hmid : installStacks Sum.inl start staged = mid := by
    apply installStacks_frame (target := mid) (small := staged) Sum.inl_injective (fun _ => rfl)
    intro p hp
    cases p with
    | inl p => exact (hp p rfl).elim
    | inr => rfl
  rw [hstart, hmid] at first
  obtain ⟨lastStacks, comparison⟩ := outgoing_checked f raw
  have last := comparison.lift (target := sender k) comparePort comparePort_injective
    Sum.inr mid (fun _ _ => rfl)
  have hcmp := installStacks_eq comparePort_injective mid (streams f.bits raw)
    (fun b => by
      cases b with
      | false => exact Function.update_self .wire f.bits (Codec.bank f [])
      | true => rfl)
  rw [hcmp] at last
  refine ⟨_, first.trans last, ?_⟩
  intro p hp
  have outside : ∀ b, comparePort b ≠ Sum.inl p := by
    intro b
    cases b <;> simp [comparePort, hp.symm]
  rw [installStacks_outside _ _ outside]
  exact Function.update_of_ne hp ..

/-- A physical guess admits an accepting sender execution exactly when it equals
the locally prescribed frame, including the zero PC and registers at a halt. -/
theorem sender_accept_iff (f : Frame w k) (raw : List Bool) :
    (∃ t out, StackRuns (sender k) t (entry k) (senderBank f raw) (.inr (.done true)) out) ↔
      f.bits = raw := by
  obtain ⟨s, run, _⟩ := sender_run f raw
  constructor
  · rintro ⟨t, out, accept⟩
    let bound := (k + 2) * (5 * w + 2) + 8 + (2 * min (1 + (k + 2) * w) raw.length + 2)
    have a := accept.paths (bound + 1)
    have b := run.paths (t + 1)
    rw [show bound + 1 + t = t + 1 + bound by omega, b] at a
    simpa [stackPaths, sender, compareCode, StackOp.rename] using a
  · intro h
    exact ⟨_, s, by simpa only [h, decide_true] using run⟩

/-- The actual accepting sender branch determines every field read by the next endpoint,
leaves its incident suffix available, and allows just one typed interpretation of the guess. -/
theorem receiver_of_accept (f : Frame w k) (raw suffix : List Bool) {t : ℕ}
    {out : Stacks (Port k)} (accept : StackRuns (sender k) t (entry k) (senderBank f raw)
      (.inr (.done true)) out) :
    (Codec.decode k).Runs ((k + 2) * (6 * w + 2) + 3)
        (Codec.incoming k w (raw ++ suffix)) (Codec.bank f suffix) ∧
      ∃! g : Frame w k, g.bits = raw := by
  have he := (sender_accept_iff f raw).mp ⟨t, out, accept⟩
  exact ⟨he ▸ Codec.decode_runs f suffix, unique_frame_on_link raw f he⟩

/-- A raw halt with a separately supplied PC, register file and timestamp passes the
physical sender check exactly for the canonical zeros and the prescribed elapsed time. -/
theorem halted_candidate_iff (pc ticks guessTime : VPVNP.BurstRAM.Word w)
    (regs : Fin k → VPVNP.BurstRAM.Word w) :
    let f : Frame w k := .accepted ticks
    let raw := true :: (Frame.live pc regs guessTime).words.flatMap VPVNP.BurstRAM.wordBits
    (∃ t out, StackRuns (sender k) t (entry k) (senderBank f raw) (.inr (.done true)) out) ↔
      pc = 0 ∧ regs = (fun _ => 0) ∧ guessTime = ticks := by
  intro f raw
  rw [sender_accept_iff]
  constructor
  · intro h
    have he : (Frame.live 0 (fun _ : Fin k => 0) ticks).bits =
        (Frame.live pc regs guessTime).bits := by
      apply congrArg (List.cons false)
      simpa only [f, Frame.words, List.ofFn_const] using (List.cons.inj h).2
    obtain ⟨hpc, hregs, htime⟩ := Frame.live.inj (Frame.bits_injective he)
    exact ⟨hpc.symm, hregs.symm, htime.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp only [f, raw, Frame.bits, Frame.halted, Frame.words, List.ofFn_const]

end TeamTapeHandoff.Link

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeInputEmitSetup.lean
section

/-! # Initializing the team record-buffer stacks from the processor's public fields

The padded binary starting address supplies the width for the zero word. Four scans
of the unary bucket capacity allocate every sorting slot. The header, the address
word, and the public capacity are preserved while the fixed named-stack table prepares
the cursor and buffer. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit.Setup

open VPVNP BurstRAM RAMTape

/-- Public data and named ports of the emitter. -/
inductive Port where
  | start | bucket | emit (p : TeamTapeInputEmit.Port)
  deriving DecidableEq, Fintype

private abbrev scratch := Port.emit (.buffer .temp)
private abbrev zeros := Port.emit (.buffer .zeros)
private abbrev remaining := Port.emit (.buffer .remaining)

private def copyCursor := SuccessorFields.prependCopy Port.start (.emit .cursor) scratch
private def zeroWord := WordCopy.mapWord scratch zeros (fun _ => false) .start
private def addSlots := WordCopy.mapWord scratch remaining (fun _ => true) .bucket

private def slotCopies : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => addSlots.followedBy (slotCopies k)

/-- Copy the starting address, form the zero word and install four free slots per
unit of the public capacity. -/
def setup : FiniteRoutine Port :=
  (copyCursor.followedBy zeroWord).followedBy (slotCopies 4)

/-- Initial public parameters and input bits, with empty scratch and record storage. -/
def input (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .start => wordBits (word w a)
  | .bucket => List.replicate H true
  | .emit .bits => bs
  | _ => []

/-- Public parameters preserved, cursor and empty record buffer installed. -/
def prepared (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .emit .cursor => wordBits (word w a)
  | .emit (.buffer .zeros) => List.replicate w false
  | .emit (.buffer .remaining) => List.replicate (4*H) true
  | p => input w H a bs p

private theorem slotCopies_runs (k H : ℕ) (s : Stacks Port) (hs : s scratch = [])
    (hH : (s .bucket).length = H) :
    (slotCopies k).Runs (k*(5*H+2)+1) s
      (Function.update s remaining (List.replicate (k*H) true ++ s remaining)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let mid := Function.update s remaining (List.replicate H true ++ s remaining)
    have h₁ : addSlots.Runs (5*H+2) s mid := by
      simpa [addSlots, mid, List.map_const', hH] using
        WordCopy.mapWord_run scratch remaining (fun _ => true) (by decide : Port.bucket ≠ scratch)
          (by decide) (by decide) s hs
    have h₂ := ih mid (by simpa [mid] using hs) (by simpa [mid] using hH)
    have run := h₁.followedBy h₂
    rw [show (k+1)*(5*H+2)+1 = (5*H+2)+(k*(5*H+2)+1) by ring, Nat.succ_mul k H, List.replicate_add]
    simpa only [slotCopies, mid, Function.update_self, Function.update_idem, List.append_assoc] using run

/-- Exact deterministic execution from the parsed layout and header. The table derives the
word width from the address and the free-slot marks from the bucket tally. -/
theorem setup_runs (w H a : ℕ) (bs : List Bool) :
    setup.Runs (10*w+20*H+13) (input w H a bs) (prepared w H a bs) := by
  let s := input w H a bs
  let x := Function.update s (.emit .cursor) (wordBits (word w a))
  let y := Function.update x zeros (List.replicate w false)
  have hx : copyCursor.Runs (5*w+2) s x := by
    simpa [copyCursor, s, x, input] using SuccessorFields.prependCopy_runs Port.start (.emit .cursor)
      scratch (by decide) (by decide) (by decide) s rfl
  have hy : zeroWord.Runs (5*w+2) x y := by
    simpa [zeroWord, x, y, s, input] using WordCopy.zero_template scratch zeros
      (by decide : Port.start ≠ scratch) (by decide) (by decide) x rfl rfl
  have hz := slotCopies_runs 4 H y rfl (by simp [y,x,s,input])
  have hout : Function.update y remaining (List.replicate (4*H) true ++ y remaining) =
      prepared w H a bs := by
    funext p; cases p with
    | start => rfl
    | bucket => rfl
    | emit q =>
      cases q with
      | bits => rfl
      | cursor => rfl
      | buffer r => cases r <;> simp [prepared,y,x,s,input]
  rw [hout] at hz
  simpa only [setup, show 5*w+2+(5*w+2)+(4*(5*H+2)+1) = 10*w+20*H+13 by omega] using
    (hx.followedBy hy).followedBy hz

/-- The prepared bank meets every entry condition of the physical initialization emitter. -/
theorem ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool) :
    Ready hw H a bs [] (prepared w H a bs ∘ Port.emit) :=
  ⟨rfl, rfl, ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩, fun _ => Nat.zero_le _⟩

end TeamTapeInputEmit.Setup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochDirections.lean
section

/-!
# Perpendicular directions in a shortening epoch

The signed coordinate permutations on pages 18–19 of the border-circuit paper act on
the product of real tangent planes indexed by the Boolean cube. The argument works for
any real inner-product space in place of a tangent plane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

noncomputable section

namespace Epoch

/-- Addresses of the `2^D` factors. -/
abbrev Cube (D : ℕ) := Fin D → Bool

/-- Flip one bit of a factor address. -/
def flip {D : ℕ} (i : Fin D) (x : Cube D) : Cube D :=
  fun k => if k = i then !(x k) else x k

@[simp] private theorem flip_twice {D : ℕ} (i : Fin D) (x : Cube D) :
    flip i (flip i x) = x := by
  funext k
  by_cases h : k = i <;> simp [flip, h]

private theorem flip_comm {D : ℕ} (i j : Fin D) (x : Cube D) :
    flip j (flip i x) = flip i (flip j x) := by
  funext k
  simp only [flip]
  split_ifs <;> rfl

private def flipEquiv {D : ℕ} (i : Fin D) : Equiv.Perm (Cube D) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_twice i
  right_inv := flip_twice i

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- The sign is negative precisely when an odd number of earlier bits are set. -/
def prefixSign {D : ℕ} (j : Fin D) (x : Cube D) : ℝ :=
  ∏ k ∈ Finset.Iio j, bitSign (x k)

/-- The accumulated sign squares to one in every component. -/
theorem prefixSign_sq {D : ℕ} (j : Fin D) (x : Cube D) :
    prefixSign j x * prefixSign j x = 1 := by
  unfold prefixSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  cases x k <;> simp [bitSign]

private theorem prefixSign_flip {D : ℕ} (i j : Fin D) (x : Cube D) :
    prefixSign j (flip i x) = (if i < j then -1 else 1) * prefixSign j x := by
  unfold prefixSign
  calc
    _ = ∏ k ∈ Finset.Iio j, ((if k = i then -1 else 1) * bitSign (x k)) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : k = i
      · subst k
        cases hb : x i <;> simp [flip, bitSign, hb]
      · simp [flip, h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp

/-- The Euclidean product of all factor spaces. Each factor is a tangent plane in Lemma 6.1. -/
abbrev Direction (D : ℕ) (E : Type*) := PiLp 2 fun _ : Cube D => E

variable {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The signed permutation `Aᵢ` flips factor bit `i` and multiplies the entire component
by the parity sign of the preceding bits. -/
def signedFlip (i : Fin D) : Direction D E →ₗ[ℝ] Direction D E where
  toFun u := WithLp.toLp 2 fun x => prefixSign i x • u (flip i x)
  map_add' u v := by ext x; simp [smul_add]
  map_smul' r u := by
    ext x
    change prefixSign i x • (r • u (flip i x)) = r • (prefixSign i x • u (flip i x))
    exact smul_comm _ _ _

private theorem signedFlip_apply (i : Fin D) (u : Direction D E) (x : Cube D) :
    signedFlip i u x = prefixSign i x • u (flip i x) := rfl

/-- Each signed coordinate permutation is an involution. -/
theorem signedFlip_involutive (i : Fin D) :
    Function.Involutive (signedFlip i (E := E)) := by
  intro u
  ext x
  simp [signedFlip_apply, prefixSign_flip, smul_smul, prefixSign_sq]

/-- Flipping a bit is self-adjoint for the real product inner product. -/
theorem signedFlip_symmetric (i : Fin D) (u v : Direction D E) :
    inner ℝ (signedFlip i u) v = inner ℝ u (signedFlip i v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [signedFlip_apply, real_inner_smul_left, real_inner_smul_right]
  let f := fun x : Cube D => prefixSign i x * inner ℝ (u x) (v (flip i x))
  calc
    _ = ∑ x, f (flipEquiv i x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [f, flipEquiv, prefixSign_flip]
    _ = _ := Equiv.sum_comp (flipEquiv i) f

/-- Distinct signed flips anticommute. The minus sign arises exactly once,
from the smaller index occurring in the larger index's sign prefix. -/
theorem signedFlip_anticommute {i j : Fin D} (h : i ≠ j) (u : Direction D E) :
    signedFlip i (signedFlip j u) = -signedFlip j (signedFlip i u) := by
  ext x
  simp only [signedFlip_apply, PiLp.neg_apply, prefixSign_flip, smul_smul, flip_comm i j x]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt, not_lt_of_gt hlt, mul_comm]
  · simp [hgt, not_lt_of_gt hgt, mul_comm]

/-- The images of every direction under distinct signed flips are perpendicular. -/
theorem signedFlip_orthogonal {i j : Fin D} (h : i ≠ j) (u : Direction D E) :
    inner ℝ (signedFlip i u) (signedFlip j u) = 0 := by
  have hneg : inner ℝ (signedFlip i u) (signedFlip j u) =
      -inner ℝ (signedFlip i u) (signedFlip j u) := by
    calc
      _ = inner ℝ u (signedFlip i (signedFlip j u)) := signedFlip_symmetric i _ _
      _ = -inner ℝ u (signedFlip j (signedFlip i u)) := by
        rw [signedFlip_anticommute h, inner_neg_right]
      _ = -inner ℝ (signedFlip j u) (signedFlip i u) := by rw [signedFlip_symmetric]
      _ = _ := congrArg Neg.neg (real_inner_comm _ _)
  linarith

/-- A single unit direction supplies all `D` orthonormal directions for the crossing. -/
theorem signedFlip_orthonormal (u : Direction D E) (hu : ‖u‖ = 1) :
    Orthonormal ℝ (fun i : Fin D => signedFlip i u) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, signedFlip_symmetric, signedFlip_involutive i u, real_inner_self_eq_norm_sq, hu]
    norm_num
  · simpa [h] using signedFlip_orthogonal h u

end Epoch

end

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochSignedGroup.lean
section

/-!
# The finite group permuting direction bins

A signed coordinate permutation chooses an underlying permutation of factor
addresses and a sign in each factor. These transformations form a finite
group of continuous isometries on the product tangent space, containing
the specific operators `A_j` of the paper.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped Classical

variable {I : Type*} [Fintype I]

private def signed (b : Bool) (z : ℂ) : ℂ := if b then -z else z

private theorem signed_xor (b c : Bool) (z : ℂ) :
    signed b (signed c z) = signed (b ^^ c) z := by cases b <;> cases c <;> simp [signed]

private theorem signed_twice (b : Bool) (z : ℂ) : signed b (signed b z) = z := by
  cases b <;> simp [signed]

/-- Apply a signed permutation to all tangent components. -/
def factorPerm (e : Equiv.Perm I) (s : I → Bool) : Equiv.Perm (PiLp 2 fun _ : I => ℂ) where
  toFun v := WithLp.toLp 2 fun i => signed (s i) (v (e i))
  invFun v := WithLp.toLp 2 fun i => signed (s (e.symm i)) (v (e.symm i))
  left_inv v := by ext1 i; change signed _ (signed _ _) = _; simp [signed_twice]
  right_inv v := by ext1 i; change signed _ (signed _ _) = _; simp [signed_twice]

/-- Permuting factors and negating selected components preserves the product distance. -/
theorem factorPerm_isometry (e : Equiv.Perm I) (s : I → Bool) :
    Isometry (factorPerm e s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  congr 1
  trans ∑ i, dist (x (e i)) (y (e i)) ^ 2
  · apply Finset.sum_congr rfl
    intro i _
    change dist (signed (s i) _) (signed (s i) _) ^ 2 = _
    cases hs : s i <;> simp [signed]
  · exact Equiv.sum_comp e (fun i => dist (x i) (y i)^2)

/-- The subgroup of all signed factor permutations acting on actual tangent
vectors. Identical permutations of the tangent space are identified. -/
def signedFactorGroup (I : Type*) : Subgroup (Equiv.Perm (PiLp 2 fun _ : I => ℂ)) where
  carrier := {f | ∃ e : Equiv.Perm I, ∃ s : I → Bool, f = factorPerm e s}
  one_mem' := ⟨Equiv.refl I, fun _ => false, by ext v i; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨e,s,rfl⟩ ⟨f,t,rfl⟩
    refine ⟨e.trans f, fun i => s i ^^ t (e i), ?_⟩
    ext v i
    exact congrArg (fun z : ℂ => z) (signed_xor (s i) (t (e i)) (v (f (e i))))
  inv_mem' := by
    rintro _ ⟨e,s,rfl⟩
    exact ⟨e.symm, fun i => s (e.symm i), Equiv.ext (fun _ => rfl)⟩

/-- The factor group is a finite image of the permutations and Boolean sign lists. -/
instance : Finite (signedFactorGroup I) := by
  let make (es : Equiv.Perm I × (I → Bool)) : signedFactorGroup I :=
    ⟨factorPerm es.1 es.2, ⟨es.1, es.2, rfl⟩⟩
  apply Finite.of_surjective make
  intro g
  obtain ⟨e,s,hs⟩ := g.property
  exact ⟨(e,s), Subtype.ext hs.symm⟩

/-- Every element of the finite factor group acts isometrically. -/
theorem signedFactorGroup_isometry (g : signedFactorGroup I) :
    Isometry (fun x : PiLp 2 (fun _ : I => ℂ) => g • x) := by
  obtain ⟨e,s,hs⟩ := g.property
  change Isometry g.val
  rw [hs]
  exact factorPerm_isometry _ _

instance : ContinuousConstSMul (signedFactorGroup I) (PiLp 2 fun _ : I => ℂ) :=
  ⟨fun g => (signedFactorGroup_isometry g).continuous⟩

/-- Each orthogonalizing operator `A_j` is an element of this finite group. -/
theorem exists_signedFactor_smul {D : ℕ} (j : Fin D) :
    ∃ g : signedFactorGroup (Cube D), ∀ x : Direction D ℂ, g • x = signedFlip j x := by
  classical
  let flipj : Equiv.Perm (Cube D) := {
    toFun := flip j
    invFun := flip j
    left_inv := fun x => by ext k; by_cases h : k = j <;> simp [flip, h]
    right_inv := fun x => by ext k; by_cases h : k = j <;> simp [flip, h] }
  let sign (i : Cube D) := decide (prefixSign j i = -1)
  refine ⟨⟨factorPerm flipj sign, ⟨flipj, sign, rfl⟩⟩, ?_⟩
  intro x
  ext1 i
  change signed (sign i) (x (flip j i)) = prefixSign j i • x (flip j i)
  have hsq : (prefixSign j i)^2 = 1 := by
    simpa only [pow_two] using prefixSign_sq j i
  have hor : prefixSign j i = -1 ∨ prefixSign j i = 1 := by
    have hz : (prefixSign j i - 1) * (prefixSign j i + 1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hz with h | h <;> [right; left] <;> linarith
  rcases hor with h | h <;> norm_num [sign, h, signed]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCubeEnumeration.lean
section

/-!
# Finite enumeration for product deck samples

The finite-sample theorems for an abstract factor index use classical
decidable equality to enumerate products and permutations. The scope below
selects the same enumeration when specializing those theorems to the actual
Boolean cube. The size of the cube depends on the variable dimension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Cube

/-- Use the equality test of the abstract finite-factor motion theorems when
constructing their product and permutation types over the Boolean cube. -/
@[reducible] noncomputable scoped instance (priority := 2000) classicalDecEq (D : ℕ) : DecidableEq (Cube D) :=
  fun a b => Classical.propDecidable (a = b)

end Epoch.Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivision.lean
section

/-!
# Subdividing ordinary wires and pinning padding in Proposition 7.2

Each hop of a chosen route has its own internal cable index. An equality table at each
intermediate position compares the words on the two adjacent hops. The new zero-padded
cables have unary zero pins at both endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Ordered interior positions on every chosen route, including routes with no interior site. -/
structure WireRoutes (N : Network D P bits) where
  /-- Number of inserted equality sites on each internal edge. -/
  interior : N.Edge → ℕ
  /-- Location of each equality site in the specified unit ball. -/
  place : (e : N.Edge) → Fin (interior e) → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}

variable (N : Network D P bits) (routes : WireRoutes N)

/-- Distinct hops of the same original wire have distinct shared indices. -/
def subdivide : Network D P bits where
  Site := N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e))
  Edge := (e : N.Edge) × Fin (routes.interior e + 1)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src j := Fin.cases (.inl (N.src j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  dst j := Fin.lastCases (.inl (N.dst j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  width j := N.width j.1
  attach p := .inl (N.attach p)
  position := Sum.elim N.position (fun j ↦ (routes.place j.1 j.2).val)
  in_ball := by rintro (v | j); exact N.in_ball v; exact (routes.place j.1 j.2).property

/-- Extend an ordinary wire assignment by copying its word to every hop. -/
def hopLift (a : N.Assignment) : (N.subdivide routes).Assignment := fun j ↦ a j.1

/-- The first hop recovers the original wire's word. -/
def firstHop (z : (N.subdivide routes).Assignment) : N.Assignment := fun e ↦ z ⟨e, 0⟩

/-- Adjacent hop words agree at every inserted equality site. -/
def HopsAgree (z : (N.subdivide routes).Assignment) : Prop :=
  ∀ j : (e : N.Edge) × Fin (routes.interior e), z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩

/-- The local comparisons determine every hop from the first one. -/
theorem hopsAgree_iff (z : (N.subdivide routes).Assignment) :
    N.HopsAgree routes z ↔ z = N.hopLift routes (N.firstHop routes z) := by
  constructor
  · intro hz
    funext j
    rcases j with ⟨e, i⟩
    change z ⟨e, i⟩ = z ⟨e, 0⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hz ⟨e, i⟩).symm.trans ih
  · intro hz j
    have h₁ := congrFun hz ⟨j.1, j.2.castSucc⟩
    have h₂ := congrFun hz ⟨j.1, j.2.succ⟩
    exact h₁.trans h₂.symm

/-- There is exactly one hop assignment above every original wire assignment. -/
theorem unique_hop_extension (a : N.Assignment) :
    ∃! z, N.HopsAgree routes z ∧ N.firstHop routes z = a := by
  refine ⟨N.hopLift routes a, ⟨fun _ ↦ rfl, rfl⟩, ?_⟩
  intro z hz
  exact ((N.hopsAgree_iff routes z).mp hz.1).trans (congrArg (N.hopLift routes) hz.2)

/-- Old sites read from their incident endpoint hop. Each inserted site is a binary equality
factor on consecutive hop words. A loop can read its source hop. -/
noncomputable def subdivideTables {K : Type*} [Zero K] [One K] (table : N.Tables K) :
    (N.subdivide routes).Tables K := by
  classical
  intro v a x
  cases v with
  | inl v =>
    apply table v
    · intro e
      if h : N.src e.val = v then
        exact a ⟨⟨e.val, 0⟩, Or.inl (congrArg Sum.inl h)⟩
      else
        have hd := e.property.resolve_left h
        exact a ⟨⟨e.val, Fin.last _⟩, Or.inr (by simp [subdivide, hd])⟩
    · exact fun p ↦ x ⟨p.val, congrArg Sum.inl p.property⟩
  | inr j =>
    exact if a ⟨⟨j.1, j.2.castSucc⟩, Or.inr (by simp [subdivide])⟩ =
      a ⟨⟨j.1, j.2.succ⟩, Or.inl (by simp [subdivide])⟩ then 1 else 0

variable {K : Type*} [CommSemiring K]

private theorem lifted_read (table : N.Tables K) (a : N.Assignment) (x : Ports bits) (v : N.Site) :
    (N.subdivide routes).read (N.subdivideTables routes table) (N.hopLift routes a) x (.inl v) =
      N.read table a x v := by
  change table v _ _ = table v _ _
  congr 1
  funext e
  by_cases he : N.src e.val = v <;> simp [he, hopLift]

private theorem hop_product (table : N.Tables K) (z : (N.subdivide routes).Assignment) (x : Ports bits) :
    (∏ v, (N.subdivide routes).read (N.subdivideTables routes table) z x v) =
      if N.HopsAgree routes z then ∏ v, N.read table (N.firstHop routes z) x v else 0 := by
  change (∏ v : N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e)), _) = _
  erw [Fintype.prod_sum_type]
  change _ * (∏ j : (e : N.Edge) × Fin (routes.interior e),
    if z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩ then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  by_cases hz : N.HopsAgree routes z
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_left hz, mul_one]
    apply Finset.prod_congr rfl
    intro v _
    conv_lhs => rw [(N.hopsAgree_iff routes z).mp hz]
    exact lifted_read N routes table _ x v
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_right hz, mul_zero]

/-- The routed network computes exactly the original tensor on every external port assignment,
over any commutative semiring, including a polynomial ring in the private entries. -/
theorem value_subdivide (table : N.Tables K) (x : Ports bits) :
    (N.subdivide routes).value (N.subdivideTables routes table) x = N.value table x := by
  classical
  unfold value
  simp_rw [hop_product]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (N.HopsAgree routes) = Finset.univ.image (N.hopLift routes) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨N.firstHop routes z, ((N.hopsAgree_iff routes z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact fun _ ↦ rfl
  have inj : Function.Injective (N.hopLift routes) :=
    fun _ _ he ↦ congrArg (N.firstHop routes) he
  rw [himg, Finset.sum_image inj.injOn]
  rfl

/-- Add the unused portions of directed cables. Every added word has two unary endpoint
factors at the requested locations, which may coincide with any other site positions. -/
def padCables {Q : Type} [Fintype Q] (extra : Q → ℕ)
    (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}) : Network D P bits where
  Site := N.Site ⊕ (Q × Bool)
  Edge := N.Edge ⊕ Q
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (.inl ∘ N.src) (fun q ↦ .inr (q, false))
  dst := Sum.elim (.inl ∘ N.dst) (fun q ↦ .inr (q, true))
  width := Sum.elim N.width extra
  attach p := .inl (N.attach p)
  position := Sum.elim N.position (fun p ↦ (place p.1 p.2).val)
  in_ball := by rintro (v | p); exact N.in_ball v; exact (place p.1 p.2).property

variable {Q : Type} [Fintype Q] (extra : Q → ℕ)
  (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1})

/-- The original tables use their original words. A pad at either endpoint contributes one
precisely when the whole extra word is zero. -/
noncomputable def padTables (table : N.Tables K) : (N.padCables extra place).Tables K := by
  classical
  intro v a x
  cases v with
  | inl v =>
    exact table v (fun e ↦ a ⟨.inl e.val, e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩)
      (fun p ↦ x ⟨p.val, congrArg Sum.inl p.property⟩)
  | inr p =>
    have incident : (N.padCables extra place).src (.inr p.1) = .inr p ∨
        (N.padCables extra place).dst (.inr p.1) = .inr p := by
      rcases p with ⟨p, b⟩; cases b; exact Or.inl rfl; exact Or.inr rfl
    exact if a ⟨.inr p.1, incident⟩ = fun _ ↦ false then 1 else 0

private def padAssignments : (N.padCables extra place).Assignment ≃ N.Assignment × Ports extra :=
  Equiv.sumPiEquivProdPi _

private theorem pad_product (table : N.Tables K) (a : N.Assignment) (pad : Ports extra)
    (x : Ports bits) : (∏ v, (N.padCables extra place).read (N.padTables extra place table)
      ((padAssignments N extra place).symm (a, pad)) x v) =
    if pad = (fun _ _ ↦ false) then ∏ v, N.read table a x v else 0 := by
  change (∏ v : N.Site ⊕ (Q × Bool), _) = _
  erw [Fintype.prod_sum_type]
  change (∏ v, N.read table a x v) * (∏ p : Q × Bool,
    if pad p.1 = fun _ ↦ false then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  have hc : (∀ p : Q × Bool, pad p.1 = fun _ ↦ false) ↔ pad = fun _ _ ↦ false :=
    ⟨fun h ↦ funext fun q ↦ h (q, false), fun h p ↦ congrFun h p.1⟩
  by_cases h : pad = fun _ _ ↦ false
  · simp only [ite_eq_left (hc.mpr h), ite_eq_left h, mul_one]
  · simp only [ite_eq_right (h ∘ hc.mp), ite_eq_right h, mul_zero]

/-- Both zero pins force exactly one possible word on each padding cable. Summing those
words preserves the network value even in positive characteristic. -/
theorem value_padCables (table : N.Tables K) (x : Ports bits) :
    (N.padCables extra place).value (N.padTables extra place table) x = N.value table x := by
  classical
  unfold value
  rw [← (padAssignments N extra place).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [pad_product]
  simp

/-- The complete layout with separate hop words, adjacent equality tests and zero padding
computes the original contraction on the same external input. -/
theorem value_routed_padded (table : N.Tables K) (x : Ports bits) :
    ((N.subdivide routes).padCables extra place).value
      ((N.subdivide routes).padTables extra place (N.subdivideTables routes table)) x =
      N.value table x :=
  (value_padCables ..).trans (N.value_subdivide routes table x)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveDimension.lean
section

/-!
# A horizontal component through an isolated special-fiber point

At the isolated point of (9.1), the local height exceeds the number of
deformation equations. A minimal prime of the equations below that point
is horizontal, and the point has height exactly one on this component.
This is the local Krull dimension argument in the proof of Proposition 9.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- The component through an isolated special-fiber point has a nonvanishing
parameter and local dimension one, provided the ambient local dimension is
larger than the number of equations. -/
theorem exists_horizontal_component {R : Type*} [CommRing R] [IsNoetherianRing R]
    (eqns : Finset R) (t : R) (m : Ideal R)
    (isolated : m ∈ (Ideal.span (eqns : Set R) ⊔ Ideal.span {t}).minimalPrimes)
    (dimension : (eqns.card : ℕ∞) < m.height) :
    ∃ P ∈ (Ideal.span (eqns : Set R)).minimalPrimes, P < m ∧ t ∉ P ∧
      (m.map (Ideal.Quotient.mk P)).height = 1 := by
  let I := Ideal.span (eqns : Set R)
  have : m.IsPrime := isolated.isPrime
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le (I := I)
    (le_sup_left.trans isolated.le)
  have : P.IsPrime := hP.isPrime
  have hlt : P < m := lt_of_le_of_ne hPm (fun e => by
    have bound := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
    exact dimension.not_ge (e ▸ bound))
  have htP : t ∉ P := fun ht => hlt.not_ge (isolated.2
    ⟨hP.isPrime, sup_le hP.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))⟩ hPm)
  have hiso : m ∈ (P ⊔ Ideal.span {t}).minimalPrimes := by
    refine ⟨⟨isolated.isPrime, sup_le hPm (le_sup_right.trans isolated.le)⟩, ?_⟩
    intro Q hQ hQm
    exact isolated.2 ⟨hQ.1, (sup_le_sup_right hP.le _).trans hQ.2⟩ hQm
  have hne : m.map (Ideal.Quotient.mk P) ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hlt.not_ge
  refine ⟨P, hP, hlt, htP, le_antisymm (Ideal.map_height_le_one_of_mem_minimalPrimes hiso) ?_⟩
  exact Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hne)

/-- A nonzero parameter vanishing at a point of an integral component gives a
dominant map from the component to the affine line over the ground field. -/
theorem parameter_dominant {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (t : A) (ht : t ≠ 0) (point : Ideal A) (proper : point ≠ ⊤) (at_zero : t ∈ point) :
    Function.Injective (Polynomial.aeval (R := K) t) :=
  transcendental_iff_injective.mp fun h =>
    proper (point.eq_top_of_isUnit_mem at_zero (h.isIntegral.isUnit ht))

end Branch

end BorderVNP
end Computability
end OAI

end

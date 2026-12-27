-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.EvaluatorRadixDivision
import OAI.Computability.VPVNP.RAMTapeWordSimple
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.LinearNormalizationTower
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Tactic.DeriveFintype
import OAI.Computability.VPVNP.RAMTapeCeilLogCost
import Mathlib.Algebra.BigOperators.Group.List.Basic
import OAI.Computability.BorderVNP.RoutingMessages
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Init

-- OAI/Computability/BorderVNP/TeamBurstProbeStepWords.lean
section

/-! # Fixed-width address and tick increments for a team's burst probe -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP BurstRAM RAMTape

variable {K : Type} [DecidableEq K] {w : ℕ}

/-- The successor of a RAM word, including wraparound at the top address. -/
def next (a : Word w) : Word w := Fin.ofNat (2^w) (a.val+1)

private def scan : Routine Bool (Bool ⊕ (Bool × Bool)) where
  entry := .inl true
  code
    | .inl carry => .pop false fun b => b.map fun d => .inr (d ^^ carry, d && carry)
    | .inr (bit, carry) => .push true bit (some (.inl carry))

private def bank (word tmp : List Bool) : Stacks Bool
  | false => word
  | true => tmp

private theorem scan_runs (carry : Bool) (xs tmp : List Bool) :
    StackRuns scan.standalone (2*xs.length+1) (some (.inl carry)) (bank xs tmp) none
      (bank [] ((UnaryWord.incScan carry xs).1.reverse ++ tmp)) := by
  have update (a b v : List Bool) (i : Bool) : Function.update (bank a b) i v =
      (if i then bank a v else bank v b) := by funext j; cases i <;> cases j <;> rfl
  induction xs generalizing carry tmp with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [bank, update, List.head?_nil, List.tail_nil, Option.map_none,
      Bool.false_eq_true, ↓reduceIte, UnaryWord.incScan, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simpa only [bank, update, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.head?_cons,
      Option.map_some, UnaryWord.incScan, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b && carry) ((b ^^ carry)::tmp)

private def small : FiniteRoutine Bool :=
  (FiniteRoutine.ofRoutine scan).followedBy (EvaluatorRadixDivision.reverseOnto true false)

private theorem small_runs (xs : List Bool) :
    small.Runs (4*xs.length+2) (bank xs []) (bank (UnaryWord.incScan true xs).1 []) := by
  let y := (UnaryWord.incScan true xs).1
  have first : (FiniteRoutine.ofRoutine scan).Runs (2*xs.length+1) (bank xs []) (bank [] y.reverse) := by
    change StackRuns scan.standalone _ (some (.inl true)) _ none _
    simpa only [List.append_nil] using scan_runs true xs []
  have last := EvaluatorRadixDivision.reverseOnto_runs (src := true) (dst := false) (by decide)
    (bank [] y.reverse) (bank y []) rfl (by simp [bank]) (fun k h h' => by cases k <;> contradiction)
  have hl : y.length = xs.length := UnaryWord.incScan_length ..
  simpa only [small, bank, List.length_reverse, hl,
    show 2*xs.length+1+(2*xs.length+1) = 4*xs.length+2 by omega] using first.followedBy last

private def counters (word tmp : K) : Bool → K
  | false => word
  | true => tmp

/-- Scan a word with one carry bit and reverse the result back onto its original stack. -/
def increment (word tmp : K) : FiniteRoutine K := small.onPorts (counters word tmp)

/-- The fixed-width increment uses four stack operations per bit, independent of overflow. -/
theorem increment_runs (word tmp : K) (hne : word ≠ tmp) (s : Stacks K) (a : Word w)
    (hx : s word = wordBits a) (ht : s tmp = []) :
    (increment word tmp).Runs (4*w+2) s (Function.update s word (wordBits (next a))) := by
  let y := (UnaryWord.incScan true (wordBits a)).1
  have hl : y.length = w := (UnaryWord.incScan_length ..).trans (length_wordBits _)
  have hv : TapeWord.value y < 2^w := hl ▸ TapeWord.value_lt y
  have hy : y = wordBits (next a) := by
    apply TapeWord.eq_of_length_value (hl.trans (length_wordBits _).symm)
    rw [← Nat.mod_eq_of_lt hv, TapeWord.value_wordBits, next, Fin.val_ofNat]
    have h := congrArg (· % (2^w)) (UnaryWord.incScan_value true (wordBits a))
    simpa only [length_wordBits, Nat.add_mul_mod_self_left, TapeWord.value_wordBits, Bool.toNat_true] using h
  have hr := small_runs (wordBits a)
  rw [length_wordBits, show (UnaryWord.incScan true (wordBits a)).1 = wordBits (next a) from hy] at hr
  have inj : Function.Injective (counters word tmp) := by
    intro i j he; cases i <;> cases j <;> simp_all [counters]
  apply small.runs_onPorts_framed inj hr
  · intro i; cases i <;> assumption
  · intro i; cases i <;> simp [counters, bank, hne.symm, ht]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk false)) ..

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamPrivateCleanup.lean
section

/-! # Reclaiming the private stacks at a team validator return

The finite control visits the private ports once in a fixed order. Each nonempty pop
discards one bit, each empty pop advances to the next port, and the last instruction
returns to the caller. The caller may choose the return label using a sign held in control.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCleanup

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {k : ℕ} {K L R : Type}

/-- The number of pops and the final return, including one empty pop at every private port. -/
def steps [Fintype K] (s : Stacks K) : ℕ := (∑ i, (s i).length) + Fintype.card K + 1

private theorem cleanup_exact [DecidableEq K] (ks : List K) (hd : ks.Nodup) (s : Stacks K) :
    (cleanup ks).Runs ((ks.map fun i => (s i).length).sum + ks.length + 1) s (erased ks s) := by
  induction ks generalizing s with
  | nil =>
    have h : erased [] s = s := by funext j; simp [erased]
    rw [h]
    exact Routine.runs_ret s
  | cons i ks ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hd
    have lengths : (ks.map fun j => ((Function.update s i []) j).length) =
        (ks.map fun j => (s j).length) := by
      apply List.map_congr_left
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_of_ne hji]
    have bank : erased ks (Function.update s i []) = erased (i :: ks) s := by
      funext j
      by_cases hji : j = i <;> by_cases hj : j ∈ ks <;> simp [erased, hji, hj]
    have tail := ih hd (Function.update s i [])
    rw [lengths, bank] at tail
    simpa only [cleanup, List.map_cons, List.sum_cons, List.length_cons, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using (clear_runs i s).followedBy tail

/-- Visit the private stacks in numerical order and return with all of them empty. -/
def routine (k : ℕ) : FiniteRoutine (Fin k) := cleanup (List.finRange k)

/-- Every private bit is popped exactly once, including on a completely empty bank. -/
theorem runs (s : Stacks (Fin k)) : (routine k).Runs (steps s) s (fun _ => []) := by
  have h := cleanup_exact (List.finRange k) (List.nodup_finRange k) s
  have hb : erased (List.finRange k) s = fun _ => [] := by funext i; simp [erased]
  simpa only [routine, steps, Fintype.card_fin, ← List.sum_toFinset _ (List.nodup_finRange k),
    List.toFinset_finRange, List.length_finRange, hb] using h

/-- The installed routine empties its private bank and preserves every other port. -/
theorem runs_onPorts [DecidableEq L] (ports : Fin k → L) (hp : Function.Injective ports)
    (base : Stacks L) :
    ((routine k).onPorts ports).Runs (steps (base ∘ ports)) base
      (installStacks ports base (fun _ => [])) := by
  have h := (routine k).runs_onPorts hp base (runs (base ∘ ports))
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

/-- Choose a fixed order for any finite set of private port names. -/
noncomputable def all (K : Type) [Fintype K] : FiniteRoutine K :=
  cleanup (List.ofFn (Fintype.equivFin K).symm)

/-- Cleanup of a finite named bank has the same exact cost as cleanup in numerical order. -/
theorem all_runs [Fintype K] [DecidableEq K] (s : Stacks K) :
    (all K).Runs (steps s) s (fun _ => []) := by
  let e := (Fintype.equivFin K).symm
  have h := cleanup_exact (List.ofFn e) (List.nodup_ofFn.mpr e.injective) s
  have hm (i : K) : i ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective i)
  have hb : erased (List.ofFn e) s = fun _ => [] := by funext i; simp [erased, hm]
  have hs := e.sum_comp (fun i => (s i).length)
  simpa only [all, e, steps, List.map_ofFn, List.sum_ofFn, Function.comp_apply, hs,
    List.length_ofFn, hb] using h

/-- An installed cleanup resumes at the caller's designated label in exactly its local time.
Using one label map per saved sign retains that sign through every pop and the return. -/
theorem all_linked [Fintype K] [DecidableEq K] [DecidableEq L] (target : StackCode L R)
    (ports : K → L) (hp : Function.Injective ports) (label : (all K).State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = ((all K).body.code q).rename ports (fun x => x.elim resume label)) :
    StackRuns target (steps (base ∘ ports)) (label (all K).body.entry) base resume
      (installStacks ports base (fun _ => [])) := by
  have h := (all_runs (base ∘ ports)).lift ports hp (fun x => x.elim resume label) base (by
    rintro (_ | q) hr
    · contradiction
    · exact rows q)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end TeamPrivateCleanup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTapeHandoffFrame.lean
section

/-!
# Canonical successor messages in the team computation

A live processor transmits its program counter, register file and cumulative
tick count. An accepting halt clears the instruction fields and retains the
time. No private path sign is present in the message. A physical comparison
accepts exactly the binary encoding of the locally determined outgoing frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP.RAMTape VPVNP.BurstRAM

/-- Canonical live and halted forms of the successor link. -/
inductive Frame (w k : ℕ) where
  | live (pc : Word w) (registers : Fin k → Word w) (ticks : Word w)
  | accepted (ticks : Word w)

variable {w k : ℕ}

/-- The elapsed logical ticks are visible in either form. -/
def Frame.elapsed : Frame w k → Word w
  | .live _ _ t | .accepted t => t

/-- Unique accepted-halt representation at this logical time. -/
def Frame.halt (f : Frame w k) : Frame w k := .accepted f.elapsed

/-- The status bit is true exactly for the propagated accepted halt. -/
def Frame.halted : Frame w k → Bool
  | .live .. => false
  | .accepted _ => true

/-- Fixed-width payload in the order program counter, registers, cumulative ticks.
At a halt the program counter and registers are zero and the cumulative clock is retained. -/
def Frame.words : Frame w k → List (Word w)
  | .live pc regs tick => pc :: List.ofFn regs ++ [tick]
  | .accepted tick => (0 : Word w) :: List.replicate k 0 ++ [tick]

/-- The actual shared binary link payload, least-significant bit first within a word. -/
def Frame.bits (f : Frame w k) : List Bool := f.halted :: f.words.flatMap wordBits

private theorem wordData_length (xs : List (Word w)) : (xs.flatMap wordBits).length = xs.length*w := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, length_wordBits, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Each predecessor/successor link has exactly one tag bit and `k+2` complete words. -/
theorem Frame.bits_length (f : Frame w k) : f.bits.length = 1+(k+2)*w := by
  rw [Frame.bits, List.length_cons, wordData_length]
  cases f <;> simp only [Frame.words, List.length_cons, List.length_append, List.length_ofFn, List.length_nil, List.length_replicate] <;> ring

private theorem eq_of_flatMap_words {xs ys : List (Word w)} (hlen : xs.length = ys.length)
    (h : xs.flatMap wordBits = ys.flatMap wordBits) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have he := List.append_inj h (show (wordBits x).length = (wordBits y).length by simp)
      rw [(List.ofFn_injective.comp (VPVNP.RAMSerialization.wordBits w).injective) he.1,
        ih (Nat.succ.inj hlen) he.2]

/-- Two checked ends of a physical link agree in status, PC, every register and time.
This includes zero-width words and an empty register file. -/
theorem Frame.bits_injective : Function.Injective (@Frame.bits w k) := by
  intro f g he
  have ht := (List.cons.inj he).1
  have hw := eq_of_flatMap_words (show f.words.length = g.words.length by cases f <;> cases g <;> simp [Frame.words])
    (List.cons.inj he).2
  cases f with
  | accepted t =>
    cases g with
    | live => contradiction
    | accepted u => simpa [Frame.words] using hw
  | live pc regs t =>
    cases g with
    | accepted => contradiction
    | live pc' regs' u =>
      have ⟨hp, he'⟩ := List.cons.inj hw
      have eqs := List.append_inj he' (by simp)
      obtain rfl := hp
      obtain rfl : regs = regs' := List.ofFn_injective eqs.1
      obtain rfl : t = u := List.cons.inj eqs.2 |>.1
      rfl

/-- The unique startup frame. No predecessor is needed at processor zero. -/
def initial (pc : Word w) (regs : Fin k → Word w) : Frame w k := .live pc regs 0

/-- Scan a locally prescribed outgoing frame and the guessed shared bits. Both
streams must end together and all compared bit positions must agree. -/
inductive CompareState where
  | left (agree : Bool) | right (bit : Option Bool) (agree : Bool) | done (agree : Bool)
  deriving Fintype

private def afterPair (eq : Bool) : Option Bool → Option Bool → CompareState
  | none, b => .done (eq && b.isNone)
  | some _, none => .done false
  | some a, some b => .left (eq && (a == b))

/-- The left stream is on the false port and the physical link stream on the true port. -/
def compareCode : StackCode Bool CompareState
  | .left eq => .pop false (fun b => .right b eq)
  | .right bit eq => .pop true (afterPair eq bit)
  | .done eq => .halt eq

/-- The two physical bit stacks compared by the outgoing validator. -/
def streams (xs ys : List Bool) : Stacks Bool := fun b => if b then ys else xs

private theorem update_left (xs ys us : List Bool) :
    Function.update (streams xs ys) false us = streams us ys := by
  funext b; cases b <;> simp [streams]

private theorem update_right (xs ys vs : List Bool) :
    Function.update (streams xs ys) true vs = streams xs vs := by
  funext b; cases b <;> simp [streams]

private theorem pair_run (xs ys : List Bool) (eq : Bool) :
    StackRuns compareCode 2 (.left eq) (streams xs ys) (afterPair eq xs.head? ys.head?) (streams xs.tail ys.tail) := by
  refine .cons (.pop (k := false) (f := fun b => .right b eq) rfl) ?_
  change StackRuns compareCode 1 (.right xs.head? eq) (Function.update (streams xs ys) false xs.tail) _ _
  rw [update_left]
  refine .cons (.pop (k := true) (f := afterPair eq xs.head?) rfl) ?_
  change StackRuns compareCode 0 _ (Function.update (streams xs.tail ys) true ys.tail) _ _
  rw [update_right]
  exact .nil ..

/-- The comparison halts within two instructions per common bit and two end tests,
including malformed input with unequal lengths. -/
theorem compare_run (xs ys : List Bool) (eq : Bool) :
    ∃ st : Stacks Bool, StackRuns compareCode (2 * min xs.length ys.length + 2)
      (.left eq) (streams xs ys) (.done (eq && decide (xs = ys))) st := by
  induction xs generalizing ys eq with
  | nil =>
    refine ⟨streams [] ys.tail, ?_⟩
    cases ys with
    | nil => simpa [afterPair] using pair_run [] [] eq
    | cons y ys => simpa [afterPair] using pair_run [] (y :: ys) eq
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨streams xs [], by simpa [afterPair] using pair_run (x :: xs) [] eq⟩
    | cons y ys =>
      obtain ⟨st, hr⟩ := ih ys (eq && (x == y))
      refine ⟨st, ?_⟩
      rw [List.length_cons, List.length_cons, show min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 by omega,
        show 2*(min xs.length ys.length + 1)+2 = 2+(2*min xs.length ys.length + 2) by omega]
      have h := (pair_run (x :: xs) (y :: ys) eq).trans hr
      cases x <;> cases y <;> simpa [List.cons.injEq, Bool.and_assoc] using h

/-- A raw outgoing message passes the concrete bit comparison exactly when it is the
prescribed frame, including the canonical zero fields in an accepted halt. -/
theorem outgoing_checked (f : Frame w k) (raw : List Bool) :
    ∃ st : Stacks Bool, StackRuns compareCode (2 * min (1+(k+2)*w) raw.length + 2)
      (.left true) (streams f.bits raw) (.done (decide (f.bits = raw))) st := by
  simpa only [Frame.bits_length, Bool.true_and] using compare_run f.bits raw true

/-- A shared successor link has at most one locally admissible typed frame. -/
theorem unique_frame_on_link (raw : List Bool) (f : Frame w k) (h : f.bits = raw) :
    ∃! g : Frame w k, g.bits = raw := ⟨f, h, fun _ hg => Frame.bits_injective (hg.trans h.symm)⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamBlocks.lean
section

/-!
# Scheduling the instructions of a team in Lemma 7.1

A processor consumes the longest initial segment fitting its own block. An instruction costs
one tick plus the length of its burst, with zero additional cost for an ordinary instruction.
The payload can include the instruction's private choices and its signed output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Team

open VPVNP.RAMBuckets (cost cost_append cost_eq_zero_iff)

variable {α : Type*}

/-- Take the longest prefix whose total charge fits the available ticks. -/
def splitBlock (burst : α → ℕ) : ℕ → List α → List α × List α
  | _, [] => ([], [])
  | h, a :: xs => if 1 + burst a ≤ h then
      let rest := splitBlock burst (h - (1 + burst a)) xs
      (a :: rest.1, rest.2)
    else ([], a :: xs)

/-- A processor executes its prefix in full, handing off only when the next call would overflow. -/
def MaximalBlock (burst : α → ℕ) (h : ℕ) (front tail : List α) : Prop :=
  cost burst front ≤ h ∧ ∀ a xs, tail = a :: xs → h < cost burst front + (1 + burst a)

/-- Splitting a block preserves the path and meets both local handoff tests. -/
theorem splitBlock_spec (burst : α → ℕ) (h : ℕ) (xs : List α) :
    let p := splitBlock burst h xs
    p.1 ++ p.2 = xs ∧ MaximalBlock burst h p.1 p.2 := by
  induction xs generalizing h with
  | nil => exact ⟨rfl, Nat.zero_le _, by simp [splitBlock]⟩
  | cons a xs ih =>
    by_cases fits : 1 + burst a ≤ h
    · simp only [splitBlock, fits, ↓reduceIte, List.cons_append]
      obtain ⟨hf, hc, ht⟩ := ih (h - (1 + burst a))
      refine ⟨congrArg (List.cons a) hf, ?_, ?_⟩
      · simp only [cost]; omega
      · intro b ys hy
        have := ht b ys hy
        simp only [cost]; omega
    · simp only [splitBlock, fits, ↓reduceIte, List.nil_append]
      refine ⟨trivial, Nat.zero_le _, ?_⟩
      intro b ys e
      cases e
      simpa only [cost, Nat.zero_add] using Nat.lt_of_not_ge fits

/-- The local handoff tests force the split, including at a halt or an exact boundary. -/
theorem MaximalBlock.eq_splitBlock {burst : α → ℕ} {h : ℕ} {front tail : List α}
    (valid : MaximalBlock burst h front tail) :
    splitBlock burst h (front ++ tail) = (front, tail) := by
  induction front generalizing h with
  | nil =>
    cases tail with
    | nil => rfl
    | cons a xs =>
      have stop := valid.2 a xs rfl
      simp only [cost, Nat.zero_add] at stop
      simp [splitBlock, Nat.not_le.mpr stop]
  | cons a front ih =>
    obtain ⟨bound, stop⟩ := valid
    simp only [cost] at bound stop
    have fits : 1 + burst a ≤ h := by omega
    have tailValid : MaximalBlock burst (h - (1 + burst a)) front tail := by
      refine ⟨by omega, ?_⟩
      intro b ys eq
      have := stop b ys eq
      omega
    simp [splitBlock, fits, ih tailValid]

/-- A nonhalting handoff leaves at most the maximum burst length unused. -/
theorem MaximalBlock.idle_le {burst : α → ℕ} {h maxBurst : ℕ} {front tail : List α}
    (valid : MaximalBlock burst h front tail) (hne : tail ≠ [])
    (bounded : ∀ a ∈ tail, burst a ≤ maxBurst) : h - cost burst front ≤ maxBurst := by
  cases tail with
  | nil => contradiction
  | cons a xs =>
    have hs := valid.2 a xs rfl
    have hb := bounded a (List.mem_cons_self ..)
    omega

/-- Partition a path among consecutive processors, filling empty blocks after a halt. -/
def teamBlocks (burst : α → ℕ) (h : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | r + 1, xs => let p := splitBlock burst h xs
                 p.1 :: teamBlocks burst h r p.2

/-- The local stop rule holds at every processor boundary. -/
def ValidBlocks (burst : α → ℕ) (h : ℕ) : List (List α) → Prop
  | [] => True
  | front :: rest => MaximalBlock burst h front rest.flatten ∧ ValidBlocks burst h rest

@[simp] theorem teamBlocks_length (burst : α → ℕ) (h r : ℕ) (xs : List α) :
    (teamBlocks burst h r xs).length = r := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => simp [teamBlocks, ih]

/-- Every path below the effective tick capacity fits, with all private choices preserved. -/
theorem teamBlocks_spec (burst : α → ℕ) (h maxBurst r : ℕ) (xs : List α)
    (bounded : ∀ a ∈ xs, burst a ≤ maxBurst) (cap : cost burst xs ≤ r * (h - maxBurst)) :
    (teamBlocks burst h r xs).flatten = xs ∧ ValidBlocks burst h (teamBlocks burst h r xs) := by
  induction r generalizing xs with
  | zero =>
    have he := (cost_eq_zero_iff burst xs).mp (by simpa using cap)
    subst xs; exact ⟨rfl, trivial⟩
  | succ r ih =>
    let p := splitBlock burst h xs
    obtain ⟨hflat, hblock⟩ : p.1 ++ p.2 = xs ∧ MaximalBlock burst h p.1 p.2 := splitBlock_spec ..
    have htail (a) (ha : a ∈ p.2) : burst a ≤ maxBurst :=
      bounded a (hflat ▸ List.mem_append_right _ ha)
    have restCap : cost burst p.2 ≤ r * (h - maxBurst) := by
      by_cases empty : p.2 = []
      · simp [empty, cost]
      · have idle := hblock.idle_le empty htail
        have total : cost burst p.1 + cost burst p.2 = cost burst xs := by rw [← cost_append, hflat]
        rw [Nat.succ_mul] at cap
        omega
    obtain ⟨flat, valid⟩ := ih p.2 htail restCap
    change p.1 ++ (teamBlocks burst h r p.2).flatten = xs ∧
      MaximalBlock burst h p.1 (teamBlocks burst h r p.2).flatten ∧ _
    rw [flat]; exact ⟨hflat, hblock, valid⟩

/-- The boundary tests uniquely recover the partition from its full path. -/
theorem ValidBlocks.eq_teamBlocks {burst : α → ℕ} {h : ℕ} {blocks : List (List α)}
    (valid : ValidBlocks burst h blocks) : teamBlocks burst h blocks.length blocks.flatten = blocks := by
  induction blocks with
  | nil => rfl
  | cons front rest ih =>
    obtain ⟨hb, hr⟩ := valid
    simp [teamBlocks, hb.eq_splitBlock, ih hr]

/-- Existence and uniqueness of the team schedule at the tick bound of Lemma 7.1. -/
theorem existsUnique_teamBlocks (burst : α → ℕ) (h maxBurst r : ℕ) (xs : List α)
    (bounded : ∀ a ∈ xs, burst a ≤ maxBurst) (cap : cost burst xs ≤ r * (h - maxBurst)) :
    ∃! blocks : List (List α), blocks.length = r ∧ blocks.flatten = xs ∧ ValidBlocks burst h blocks := by
  refine ⟨teamBlocks burst h r xs, ⟨teamBlocks_length .., teamBlocks_spec burst h maxBurst r xs bounded cap⟩, ?_⟩
  rintro bs ⟨hlen, hflat, valid⟩
  simpa [hlen, hflat] using valid.eq_teamBlocks.symm

/-- Multiplying local path weights in execution order preserves the global path weight. -/
theorem prod_block_weights {M : Type*} [Monoid M] (weight : α → M)
    {blocks : List (List α)} {xs : List α} (flat : blocks.flatten = xs) :
    (blocks.map (fun block => (block.map weight).prod)).prod = (xs.map weight).prod := by
  subst xs
  induction blocks with
  | nil => rfl
  | cons front rest ih => simp [ih]

end Team

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingSchedule.lean
section

/-!
# Public offsets for the physical round-robin links

The public work in §8.3 must compute the layout from cable lengths without
iterating through all padded wires. A length and a relay's rank determine a
list length by one division. The offset of an individual bit is the sum of
those lengths for earlier partners plus its own quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Number of positions of the form `q * period + start` in `[0, width)`. -/
def strideCount (period start width : ℕ) : ℕ :=
  if width ≤ start then 0 else (width - 1 - start) / period + 1

private theorem lt_strideCount_iff {period start width q : ℕ} (hp : 0 < period) :
    q < strideCount period start width ↔ q * period + start < width := by
  unfold strideCount
  split
  · omega
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
    omega

/-- Increasing index of the intermediate team among the permitted relays. -/
def relayRank {u w v : Fin R} (h : u ≠ w) (hv : v ∈ pool u w) : Fin (R - 2) :=
  ((pool u w).orderIsoOfFin (pool_card h)).symm ⟨v, hv⟩

private theorem relay_eq_iff_rank (hR : 2 < R) {u w v : Fin R} (h : u ≠ w)
    (hv : v ∈ pool u w) (j : ℕ) :
    relay hR h j = v ↔ j % (R - 2) = (relayRank h hv).val := by
  let f := (pool u w).orderIsoOfFin (pool_card h)
  let i : Fin (R - 2) := ⟨j % (R-2), Nat.mod_lt _ (by omega)⟩
  change (f i).val = v ↔ i.val = (f.symm ⟨v,hv⟩).val
  rw [← Fin.ext_iff, OrderIso.eq_symm_apply, Subtype.ext_iff]

/-- Public count of positions, computed from the width, independent of how many
actual bits the list contains. -/
def scheduledLength (u w v : Fin R) (width : ℕ) : ℕ :=
  if h : u ≠ w then
    if hv : v ∈ pool u w then strideCount (R - 2) (relayRank h hv).val width else 0
  else 0

/-- Length of a pair's list and the exact rank of each bit on its assigned
physical leg, both obtained by quotient arithmetic. -/
def ordinalEquiv (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    ↥(pairBits hR u w v width) ≃ Fin (scheduledLength u w v width) := by
  by_cases h : u ≠ w
  · by_cases hv : v ∈ pool u w
    · let t := relayRank h hv
      have hp : 0 < R - 2 := by omega
      have mem (j : ℕ) : j ∈ pairBits hR u w v width ↔ j < width ∧ j % (R-2) = t.val := by
        rw [pairBits, dite_eq_left h, mem_filter, mem_range, relay_eq_iff_rank hR h hv]
      have len : scheduledLength u w v width = strideCount (R-2) t.val width := by
        rw [scheduledLength, dite_eq_left h, dite_eq_left hv]
      refine ⟨fun j ↦ ⟨j.val / (R-2), ?_⟩, fun q ↦ ⟨q.val * (R-2) + t.val, ?_⟩, ?_, ?_⟩
      · obtain ⟨hw, ht⟩ := (mem j.val).1 j.2
        rw [len, lt_strideCount_iff hp, ← ht, Nat.div_add_mod']
        exact hw
      · apply (mem _).2
        refine ⟨(lt_strideCount_iff hp).1 (len ▸ q.isLt), ?_⟩
        simp [Nat.mod_eq_of_lt t.isLt]
      · intro j
        apply Subtype.ext
        change j.val / (R-2) * (R-2) + t.val = j.val
        rw [← ((mem j.val).1 j.2).2, Nat.div_add_mod']
      · intro q
        apply Fin.ext
        change (q.val * (R-2) + t.val) / (R-2) = q.val
        rw [Nat.mul_comm q.val, Nat.mul_add_div hp, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
    · have hempty : pairBits hR u w v width = ∅ := by
        rw [pairBits, dite_eq_left h, filter_eq_empty_iff]
        intro j _ he
        exact hv (he ▸ (pool u w).orderEmbOfFin_mem _ _)
      rw [hempty, scheduledLength, dite_eq_left h, dite_eq_right hv]
      exact Equiv.equivOfIsEmpty _ _
  · rw [pairBits, dite_eq_right h, scheduledLength, dite_eq_right h]
    exact Equiv.equivOfIsEmpty _ _

/-- The scheduled ordinal of a transmitted bit is its quotient by the relay period. -/
theorem ordinalEquiv_val (hR : 2 < R) (u w v : Fin R) (width : ℕ)
    (j : ↥(pairBits hR u w v width)) :
    (ordinalEquiv hR u w v width j).val = j.val / (R - 2) := by
  by_cases h : u ≠ w
  · have he : j.val ∈ pairBits hR u w v width := j.property
    have result (j' : ℕ) (mem : j' ∈ pairBits hR u w v width) : v ∈ pool u w := by
      rw [pairBits, dite_eq_left h] at mem
      exact (mem_filter.mp mem).2 ▸ (pool u w).orderEmbOfFin_mem _ _
    have hm := result j.val he
    simp [ordinalEquiv, h, hm]
  · have he : j.val ∈ pairBits hR u w v width := j.property
    simp [pairBits, h] at he

/-- The width-only public count equals the cardinality of the actual routed bits. -/
theorem scheduledLength_eq (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    scheduledLength u w v width = pairLoad hR u w v width := by
  simpa [pairLoad] using (Fintype.card_congr (ordinalEquiv hR u w v width)).symm

/-- A whole physical leg is indexed by partner prefix sums. The table of list
lengths has just one entry per team. -/
def legEquiv (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    Hop hR width u v ≃ Fin (legLoad hR width u v) :=
  ((Equiv.sigmaCongrRight fun w ↦ ordinalEquiv hR u w v (demand width u w)).trans
    finSigmaFinEquiv).trans (finCongr (Finset.sum_congr rfl fun w _ ↦ scheduledLength_eq hR u w v _))

/-- The team's address calculation scans partner lengths, then adds the bit's
local ordinal. It can compute these lengths without visiting any individual wires. -/
theorem legEquiv_address (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R)
    (p : Hop hR width u v) :
    (legEquiv hR width u v p).val =
      (∑ i : Fin p.1.val,
        let w := Fin.castLE p.1.isLt.le i
        scheduledLength u w v (demand width u w)) +
      p.2.val / (R - 2) := by
  rw [← ordinalEquiv_val hR u p.1 v (demand width u p.1) p.2]
  exact finSigmaFinEquiv_apply (n := fun w ↦ scheduledLength u w v (demand width u w))
    ⟨p.1, ordinalEquiv hR u p.1 v _ p.2⟩

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingOffsets.lean
section

/-!
# Constant-cost queries of the public routing schedule

A relay number is obtained by skipping the two ordered endpoints. Its rank is
obtained by undoing those skips. These formulas use comparisons and unit
increments in place of a search through the relay pool. Prefix sums can be
tabulated in public work; accessing an individual routed bit then needs one
table lookup, one quotient and one addition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Insert one missing team number in an increasing enumeration. -/
def skip (missing i : ℕ) : ℕ := if i < missing then i else i + 1

/-- Inverse ordinal on all teams other than the missing one. -/
def unskip (missing i : ℕ) : ℕ := if i ≤ missing then i else i - 1

private theorem unskip_skip (m i : ℕ) : unskip m (skip m i) = i := by
  unfold skip unskip
  split_ifs <;> omega

private theorem skip_strictMono (m : ℕ) : StrictMono (skip m) := by
  intro a b hab
  unfold skip
  split_ifs <;> omega

/-- Evaluate a relay ordinal without constructing the pool as a list. -/
def skipEnds (u w : Fin R) (i : Fin (R - 2)) : Fin R :=
  ⟨skip (max u w).val (skip (min u w).val i.val), by
    have hi := i.isLt
    unfold skip
    split_ifs <;> omega⟩

private theorem skipEnds_eq {u w : Fin R} (h : u ≠ w) :
    skipEnds u w = (pool u w).orderEmbOfFin (pool_card h) := by
  apply orderEmbOfFin_unique
  · intro i
    have avoid {a b : ℕ} (hab : a < b) (j : ℕ) :
        skip b (skip a j) ≠ a ∧ skip b (skip a j) ≠ b := by
      unfold skip
      split_ifs <;> omega
    have tofin (v : Fin R) : skipEnds u w i ≠ v ↔ (skipEnds u w i).val ≠ v.val :=
      not_congr Fin.ext_iff
    simp only [pool, mem_erase, mem_univ, and_true]
    rw [tofin w, tofin u]
    change skip _ (skip _ _) ≠ w.val ∧ skip _ (skip _ _) ≠ u.val
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact (avoid hlt i.val).symm
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact avoid hgt i.val
  · intro i j hij
    exact skip_strictMono _ (skip_strictMono _ hij)

/-- Only one modulo and two comparisons with the endpoints are needed to
choose the intermediate team of a particular wire bit. -/
theorem relay_formula (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    (relay hR h j).val = skip (max u w).val (skip (min u w).val (j % (R-2))) := by
  unfold relay
  rw [← skipEnds_eq h]
  rfl

/-- The opposite direction for the public schedule uses two comparisons and
at most two subtractions to find the ordinal of a particular relay. -/
theorem relayRank_formula {u w v : Fin R} (h : u ≠ w) (hv : v ∈ pool u w) :
    (relayRank h hv).val = unskip (min u w).val (unskip (max u w).val v.val) := by
  have hx : (pool u w).orderEmbOfFin (pool_card h) (relayRank h hv) = v := by
    change (((pool u w).orderIsoOfFin (pool_card h)) (((pool u w).orderIsoOfFin (pool_card h)).symm
      ⟨v, hv⟩)).val = v
    rw [OrderIso.apply_symm_apply]
  rw [← skipEnds_eq h] at hx
  have he := congrArg Fin.val hx
  change skip _ (skip _ (relayRank h hv).val) = v.val at he
  rw [← he, unskip_skip, unskip_skip]

/-- The public interval length uses a constant number of word operations,
regardless of the number of wires in this pair. -/
theorem scheduledLength_formula (u w v : Fin R) (width : ℕ) :
    scheduledLength u w v width =
      if u ≠ w ∧ v ≠ u ∧ v ≠ w then
        strideCount (R - 2) (unskip (min u w).val (unskip (max u w).val v.val)) width
      else 0 := by
  by_cases h : u ≠ w
  · by_cases hv : v ∈ pool u w
    · have ends : v ≠ u ∧ v ≠ w := by simpa [pool, and_comm] using hv
      rw [scheduledLength, dite_eq_left h, dite_eq_left hv, relayRank_formula h hv,
        ite_eq_left ⟨h, ends⟩]
    · have ends : ¬ (u ≠ w ∧ v ≠ u ∧ v ≠ w) := fun x ↦ hv (by simpa [pool, and_comm] using x.2)
      rw [scheduledLength, dite_eq_left h, dite_eq_right hv, ite_eq_right ends]
  · simp [scheduledLength, h]

/-- The tabulated base of the demand interval for `w` in one direction of a
physical block. There is one table entry per ordered triple of teams. -/
def baseOffset (width : Fin R → Fin R → ℕ) (u v w : Fin R) : ℕ :=
  ∑ i : Fin w.val, let y := Fin.castLE w.isLt.le i
    scheduledLength u y v (demand width u y)

/-- The table is computed successively in partner order. One new length and
one addition produce each next entry; previous entries are reused. -/
theorem baseOffset_next (width : Fin R → Fin R → ℕ) (u v : Fin R) (j : ℕ) (hj : j+1 < R) :
    let w : Fin R := ⟨j, by omega⟩
    baseOffset width u v ⟨j + 1, hj⟩ =
      baseOffset width u v w + scheduledLength u w v (demand width u w) := by
  dsimp only [baseOffset]
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Once the base table is stored, an individual wire does not scan other
wires or other teams to obtain its position. -/
theorem lookup_address (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R)
    (p : Hop hR width u v) :
    (legEquiv hR width u v p).val = baseOffset width u v p.1 + p.2.val / (R - 2) :=
  legEquiv_address hR width u v p

/-- A public table with all directions and partners has exactly cubic size. -/
theorem baseTable_size (R : ℕ) : Fintype.card (Fin R × Fin R × Fin R) = R ^ 3 := by
  simp [pow_succ, mul_assoc]

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueBox.lean
section

/-!
# Finite support of the Cartier tests

Section 10.2 of *An explicit VNP family requires superpolynomial border circuit size over every
field* uses the exponent box with nonnegative polynomial coordinates and one signed Laurent
coordinate. This file proves the support assertion for the actual product in (10.3) and for
the compression of an arbitrary test in the proof that the residue vector is nonzero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

open scoped BigOperators Pointwise

variable {σ ι E : Type*} [CommSemiring E]

/-- Laurent exponent vectors, with `none` denoting the coordinate of `t`. -/
abbrev Exponent (σ : Type*) := Option σ → ℤ

/-- Finite Laurent polynomials in the coordinates of the curve chart. -/
abbrev Laurent (σ E : Type*) [CommSemiring E] := AddMonoidAlgebra E (Exponent σ)

/-- The support box of §10.2, with signed exponents allowed only in the last variable. -/
def InBox (H : ℕ) (e : Exponent σ) : Prop :=
  (- (H : ℤ) ≤ e none ∧ e none ≤ H) ∧ ∀ i, 0 ≤ e (some i) ∧ e (some i) ≤ H

/-- The radius of the box of tests, for degree bound `L` and sum of equation degrees `S`. -/
def radius (L S : ℕ) : ℕ := 4 * (L + S + 2)

/-- Including the exponent vectors of ordinary polynomials among signed vectors. -/
def polynomialExponents (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- The polynomial chart equations embedded in the Laurent algebra. -/
noncomputable def toLaurent : MvPolynomial (Option σ) E →+* Laurent σ E :=
  AddMonoidAlgebra.mapDomainRingHom E (polynomialExponents _)

/-- Each coordinate of an embedded polynomial monomial is between zero and the total degree. -/
theorem polynomial_coordinate_bounds (g : MvPolynomial (Option σ) E)
    {e : Exponent σ} (he : e ∈ (toLaurent g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ g.totalDegree := by
  classical
  change e ∈ (g.coeff.mapDomain (polynomialExponents _)).support at he
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  change 0 ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ g.totalDegree
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (g.degreeOf_le_totalDegree i)⟩

/-- The polynomial factor multiplying each test before Cartier extraction. -/
noncomputable def equationProduct [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) : Laurent σ E :=
  toLaurent (∏ i, g i ^ (q - 1))

/-- The interval of possible shifts of a test exponent, including possible cancellations. -/
theorem equationProduct_coordinate_bounds [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) {e : Exponent σ}
    (he : e ∈ (equationProduct q g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ ((q - 1) * ∑ j, (g j).totalDegree : ℕ) := by
  obtain ⟨hl, hu⟩ := polynomial_coordinate_bounds _ he i
  refine ⟨hl, hu.trans ?_⟩
  exact_mod_cast calc
    (∏ j, g j ^ (q - 1)).totalDegree ≤ ∑ j, (g j ^ (q - 1)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j, (q - 1) * (g j).totalDegree := Finset.sum_le_sum fun j _ =>
      MvPolynomial.totalDegree_pow _ _
    _ = _ := (Finset.mul_sum ..).symm

/-- The exponent inspected to compute the coefficient at `d` in the Cartier extraction. -/
def sourceIndex (q : ℕ) (d : Exponent σ) : Exponent σ :=
  fun i => q * d i + (q : ℤ) - 1

private theorem sourceIndex_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (sourceIndex (σ := σ) q) := by
  intro x y h
  funext i
  have hi := congrFun h i
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  apply mul_left_cancel₀ hq'
  change (q : ℤ) * x i + q - 1 = (q : ℤ) * y i + q - 1 at hi
  omega

/-- The coefficient operator of (10.2). The coefficient map is inverse Frobenius,
or the identity when `q` is a power of the coefficient field's cardinality. -/
noncomputable def extract (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E) :
    Laurent σ E := .ofCoeff
  ((f.coeff.comapDomain (sourceIndex q) (sourceIndex_injective hq).injOn).mapRange root root.map_zero)

/-- Coefficient rule for the Laurent-polynomial extraction. -/
theorem extract_coeff (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E)
    (d : Exponent σ) : (extract q hq root f).coeff d = root (f.coeff (sourceIndex q d)) := rfl

private theorem mem_source_of_mem_extract {q : ℕ} {hq : 0 < q} {root : E →+* E}
    {f : Laurent σ E} {d : Exponent σ} (hd : d ∈ (extract q hq root f).coeff.support) :
    sourceIndex q d ∈ f.coeff.support := by
  rw [Finsupp.mem_support_iff] at hd ⊢
  intro hz
  exact hd ((extract_coeff ..).trans (by rw [hz, map_zero]))

/-- Each exponent before extraction is the sum of an exponent of the test and a
nonnegative shift whose coordinates are bounded by `(q − 1) S`. -/
theorem before_extraction_bounds [Fintype ι] (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (f : Laurent σ E) {j : Exponent σ} (hj : j ∈ (f * equationProduct q g).coeff.support) :
    ∃ e ∈ f.coeff.support, ∀ i, e i ≤ j i ∧
      j i ≤ e i + ((q - 1) * ∑ k, (g k).totalDegree : ℕ) := by
  classical
  obtain ⟨e, he, a, ha, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hj)
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨hl, hu⟩ := equationProduct_coordinate_bounds q g ha i
  change e i ≤ e i + a i ∧ e i + a i ≤ _
  omega

private theorem extracted_nonnegative {q d : ℤ} (hq : 0 < q) (hl : 0 ≤ q * d + q - 1) :
    0 ≤ d := by
  by_contra! h
  have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hq.le
  linarith

private theorem extracted_lower {q H d : ℤ} (hq : 1 ≤ q) (hH : 0 ≤ H)
    (hl : -H ≤ q * d + q - 1) : -H ≤ d := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show d ≤ -H - 1 by omega) (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hH]

private theorem extracted_upper {q S L d : ℤ} (hq : 2 ≤ q) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hu : q * d + q - 1 ≤ 4 * (L + S + 2) + (q - 1) * S) :
    d + L ≤ 4 * (L + S + 2) := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show 4 * (L + S + 2) - L + 1 ≤ d by omega)
    (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3 * L + 3 * S + 10 by omega)]

/-- The Laurent polynomial in a row of a residue pin matrix, as written in (10.3). -/
noncomputable def rowPolynomial [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) : Laurent σ E :=
  AddMonoidAlgebra.single μ a *
    extract q hq root (AddMonoidAlgebra.single e b * equationProduct q g)

/-- The coefficient of (10.3) before expressing it in the prime-field basis. -/
theorem rowPolynomial_coeff [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ k : Exponent σ) : (rowPolynomial q hq g root a b e μ).coeff k =
      a * root ((AddMonoidAlgebra.single e b * equationProduct q g).coeff
        (sourceIndex q (k - μ))) := by
  rw [rowPolynomial, AddMonoidAlgebra.coeff_single_mul_apply, extract_coeff]
  simp only [sub_eq_add_neg, add_comm k]

/-- The support of (10.3) stays in the same box. The shift `μ` has zero Laurent coordinate
and coordinate bounds `0 ≤ μᵢ ≤ L`, as follows in particular from its total degree bound. -/
theorem row_supported [Fintype ι] {q L : ℕ} (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) (he : InBox (radius L (∑ k, (g k).totalDegree)) e)
    (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    {k : Exponent σ} (hk : k ∈ (rowPolynomial q (by omega) g root a b e μ).coeff.support) :
    InBox (radius L (∑ j, (g j).totalDegree)) k := by
  classical
  let S := ∑ j, (g j).totalDegree
  let H := radius L S
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset _ _ _ hk)
  have hs := mem_source_of_mem_extract hd
  obtain ⟨u, hu, hb⟩ := before_extraction_bounds q g _ hs
  have hue : u = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst u
  have hh (i : Option σ) := hb i
  have hwidth : (((q - 1) * S : ℕ) : ℤ) = ((q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have upper (i : Option σ) (hi : e i ≤ H) : d i + L ≤ H := by
    apply le_trans (extracted_upper hq' (Int.natCast_nonneg S) (Int.natCast_nonneg L) ?_) hH.ge
    have h := (hh i).2
    change (q : ℤ) * d i + q - 1 ≤ e i + (((q - 1) * S : ℕ) : ℤ) at h
    rw [hwidth] at h
    linarith
  constructor
  · change - (H : ℤ) ≤ μ none + d none ∧ μ none + d none ≤ H
    rw [hμt, zero_add]
    refine ⟨extracted_lower (by omega) (Int.natCast_nonneg H) (he.1.1.trans (hh none).1), ?_⟩
    have := upper none he.1.2
    omega
  · intro i
    have hpos := extracted_nonnegative (by omega : (0 : ℤ) < q) ((he.2 i).1.trans (hh _).1)
    have htop := upper _ (he.2 i).2
    have := hμ i
    change 0 ≤ μ (some i) + d (some i) ∧ μ (some i) + d (some i) ≤ H
    omega

/-- For any test in `E[X,t,t⁻¹]`, taking `Q` larger than the absolute values of its
exponents brings the extracted test into the fixed box, independently of the test's degree. -/
theorem large_extraction_supported [Fintype ι] {Q : ℕ} (hQ : 0 < Q) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i))
    (hlarge : ∀ e ∈ f.coeff.support, ∀ i, (e i).natAbs < Q)
    {d : Exponent σ} (hd : d ∈ (extract Q hQ root (f * equationProduct Q g)).coeff.support) :
    InBox (radius L (∑ k, (g k).totalDegree)) d := by
  let S := ∑ k, (g k).totalDegree
  let H := radius L S
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hS : (0 : ℤ) ≤ S := Int.natCast_nonneg S
  have hwidth : (((Q - 1) * S : ℕ) : ℤ) = ((Q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨e, he, hspan⟩ := before_extraction_bounds Q g f (mem_source_of_mem_extract hd)
  have hsmall (i : Option σ) : - (Q : ℤ) < e i ∧ e i < Q := by
    have h := hlarge e he i
    omega
  have upper (i : Option σ) : d i ≤ S := by
    have hu := (hspan i).2
    change (Q : ℤ) * d i + Q - 1 ≤ e i + (((Q - 1) * S : ℕ) : ℤ) at hu
    rw [hwidth] at hu
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_left (show (S : ℤ) + 1 ≤ d i by omega) hQ'.le
    nlinarith [(hsmall i).2]
  constructor
  · have hl := (hspan none).1
    change e none ≤ (Q : ℤ) * d none + Q - 1 at hl
    have hlow : -1 ≤ d none := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_left (show d none ≤ -2 by omega) hQ'.le
      linarith [(hsmall none).1]
    have hu := upper none
    change - (H : ℤ) ≤ d none ∧ d none ≤ H
    omega
  · intro i
    have hpos := extracted_nonnegative hQ' ((hpoly e he i).trans (hspan _).1)
    have hu := upper (some i)
    change 0 ≤ d (some i) ∧ d (some i) ≤ H
    omega

/-- A positive power of any integer `p ≥ 2` suffices to compress a prescribed finite test
into the box. This auxiliary power may depend on the test. -/
theorem exists_large_extraction [Fintype ι] [Fintype σ] {p : ℕ} (hp : 2 ≤ p) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i)) :
    ∃ u > 0, ∀ root : E →+* E, ∀ d ∈
      (extract (p ^ u) (pow_pos (by omega) _) root (f * equationProduct (p ^ u) g)).coeff.support,
      InBox (radius L (∑ k, (g k).totalDegree)) d := by
  classical
  let T := ∑ e ∈ f.coeff.support, ∑ i, (e i).natAbs
  refine ⟨T + 1, by omega, fun root d hd => ?_⟩
  apply large_extraction_supported _ L g root f hpoly _ hd
  intro e he i
  have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (e j).natAbs) (Finset.mem_univ i)
  have he' := Finset.single_le_sum (fun e' _ => Nat.zero_le (∑ j, (e' j).natAbs)) he
  have h : (e i).natAbs ≤ T := hi.trans he'
  exact (h.trans (Nat.le_succ T)).trans_lt (Nat.lt_pow_self (by omega))

/-- In an interval shorter than the multiplicative group order, no distinct Laurent exponents
are congruent. The interval may start at a negative exponent. -/
theorem eq_of_modEq_of_mem_interval {lo W N a b : ℤ} (hW : W < N)
    (ha : lo ≤ a ∧ a ≤ lo + W) (hb : lo ≤ b ∧ b ≤ lo + W) (hab : a ≡ b [ZMOD N]) :
    a = b := by
  have h := (hab.sub_right lo).eq
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

end ResidueBox

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueBoxIndex.lean
section

/-! # Finite indexing of the Laurent monomial tests in §10.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

variable {σ : Type*}

/-- Index the signed parameter exponent by shifting it up by `H`, and retain the
nonnegative polynomial exponents as bounded natural numbers. -/
def boxEquiv (H : ℕ) :
    {e : Exponent σ // InBox H e} ≃ Fin (2 * H + 1) × (σ → Fin (H + 1)) where
  toFun x :=
    (⟨(x.1 none + H).toNat, by have := x.2.1.2; omega⟩,
     fun i => ⟨(x.1 (some i)).toNat, by have := (x.2.2 i).2; omega⟩)
  invFun y := ⟨fun i => match i with
    | none => (y.1.val : ℤ) - H
    | some k => (y.2 k).val, by
      constructor
      · have := y.1.isLt
        change - (H : ℤ) ≤ (y.1.val : ℤ) - H ∧ (y.1.val : ℤ) - H ≤ H
        omega
      · intro i
        have := (y.2 i).isLt
        change 0 ≤ ((y.2 i).val : ℤ) ∧ ((y.2 i).val : ℤ) ≤ H
        omega⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      change ((x.1 none + H).toNat : ℤ) - H = x.1 none
      have := x.2.1.1
      omega
    | some k =>
      change ((x.1 (some k)).toNat : ℤ) = x.1 (some k)
      exact Int.toNat_of_nonneg (x.2.2 k).1
  right_inv y := by
    apply Prod.ext
    · apply Fin.ext
      change (((y.1.val : ℤ) - H + H).toNat) = y.1.val
      simp
    · funext i
      apply Fin.ext
      exact Int.toNat_natCast _

/-- Finiteness of the actual subtype of box monomials used as row and column indices. -/
noncomputable instance boxFintype [Fintype σ] (H : ℕ) :
    Fintype {e : Exponent σ // InBox H e} := by
  classical
  exact Fintype.ofEquiv _ (boxEquiv H).symm

/-- The number of Laurent monomial tests in the residue pin vector. -/
theorem box_card [Fintype σ] (H : ℕ) :
    Fintype.card {e : Exponent σ // InBox H e} =
      (2 * H + 1) * (H + 1) ^ Fintype.card σ := by
  classical
  rw [Fintype.card_congr (boxEquiv H), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end ResidueBox

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResiduePinsBasis.lean
section

/-!
# Coordinates of the finite test space

Each test coordinate consists of a ground-field basis element and an actual Laurent
monomial in the box of §10.2. A coefficient of (10.3) in this basis is one entry of
the matrix in (10.1). The matrix depends linearly on the scalar of the input monomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E k : Type*} [Field E] [Field k] [Algebra k E] [Fintype σ] [Fintype ι] [Fintype β]

/-- The basis labels in (10.1), consisting of a constant basis label and a box exponent. -/
abbrev Index (β σ : Type*) (H : ℕ) := β × {e : Exponent σ // InBox H e}

/-- The test with a given basis scalar and monomial exponent. -/
noncomputable def test (B : Basis β k E) {H : ℕ} (i : Index β σ H) : Laurent σ E :=
  AddMonoidAlgebra.single i.2.val (B i.1)

/-- A supported Laurent polynomial is the sum of its single monomials over the finite box. -/
theorem sum_box_single (H : ℕ) (f : Laurent σ E)
    (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    ∑ i : {e : Exponent σ // InBox H e}, AddMonoidAlgebra.single i.val (f.coeff i.val) = f := by
  classical
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext e
  simp only [AddMonoidAlgebra.coeffEquiv_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single]
  by_cases he : InBox H e
  · rw [Finset.sum_eq_single ⟨e, he⟩]
    · simp
    · intro j _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm))
    · simp
  · have hz : f.coeff e = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hs e h))
    rw [hz]
    apply Finset.sum_eq_zero
    intro j _
    exact Finsupp.single_eq_of_ne (fun h => he (h.symm ▸ j.property))

/-- The box-indexed pin vector of a linear functional. -/
noncomputable def pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k) : Index β σ H → k :=
  fun i => ℓ (test B i)

/-- The dual pairing of the prime-field coordinates with the pin vector recovers the
functional on any Laurent polynomial supported in the box. -/
theorem coordinates_pair (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    (∑ i : Index β σ H, B.repr (f.coeff i.2.val) i.1 * pin B H ℓ i) = ℓ f := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ e : {e : Exponent σ // InBox H e}, ℓ (AddMonoidAlgebra.single e.val (f.coeff e.val)) := by
      apply Finset.sum_congr rfl
      intro e _
      let L := ℓ.comp (AddMonoidAlgebra.lsingle (R := k) e.val)
      have h := congrArg L (B.sum_repr (f.coeff e.val))
      simpa only [map_sum, map_smul, smul_eq_mul, L, LinearMap.comp_apply,
        AddMonoidAlgebra.lsingle_apply, pin, test] using h
    _ = _ := by rw [← map_sum, sum_box_single H f hs]

/-- Prime-field-linear dependence of the entire matrix on the monomial scalar.
Each row is the coefficient vector of (10.3). -/
noncomputable def weights (B : Basis β k E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (μ : Exponent σ) :
    E →ₗ[k] Matrix (Index β σ H) (Index β σ H) k where
  toFun a i j := B.repr ((rowPolynomial q hq g root a (B i.1) i.2.val μ).coeff j.2.val) j.1
  map_add' a b := by
    ext i j
    simp only [rowPolynomial_coeff, add_mul, map_add, Finsupp.add_apply]
    rfl
  map_smul' r a := by
    ext i j
    simp only [rowPolynomial_coeff, smul_mul_assoc, map_smul, Finsupp.smul_apply]
    rfl

/-- Multiplication by the concrete coefficient matrix evaluates each transformed basis test. -/
theorem weights_mul_pin (B : Basis β k E) (L q : ℕ) (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a : E)
    (μ : Exponent σ) (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (ℓ : Laurent σ E →ₗ[k] k) :
    let H := radius L (∑ t, (g t).totalDegree)
    weights B H q (by omega) g root μ a *ᵥ pin B H ℓ =
      fun i => ℓ (rowPolynomial q (by omega) g root a (B i.1) i.2.val μ) := by
  funext i
  apply coordinates_pair
  exact fun _ he => row_supported hq g root a (B i.1) i.2.val μ i.2.property hμt hμ he

/-- One nonzero test supported in the box suffices for nonvanishing of the concrete pin. -/
theorem exists_nonzero_pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) (hne : ℓ f ≠ 0) :
    ∃ i, pin B H ℓ i ≠ 0 := by
  by_contra! h
  apply hne
  rw [← coordinates_pair B H ℓ f hs]
  simp [h]

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPins.lean
section

/-!
# Binary pin fields and padded residue indices

A pin stores one finite-field basis coordinate followed by the Laurent
exponents, all in fixed-width binary fields. Adding the box radius encodes
signed exponents. Extra binary words are rejected by coordinate range tests,
so a program never indexes an array by the entire matrix index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueBox VPVNP.RAMSerialization VPVNP.BurstRAM
open scoped Classical

/-- One binary field encoding each allowed index exactly once. -/
structure PinCodec (I : Type*) (d : ℕ) where
  /-- Canonical pin bits for the index. -/
  encode : I → Fin d → Bool
  /-- Range-check all fields and recover the index, or reject the word. -/
  decode : (Fin d → Bool) → Option I
  /-- Successful words have exactly one canonical representation. -/
  decode_eq_some : ∀ b i, decode b = some i ↔ b = encode i

variable {h β H w : ℕ}

/-- The basis address, shifted time exponent and shifted parameter exponents, in field order. -/
def pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    Fin (h+2) → Word w :=
  let x (k : Option (Fin h)) : Word w :=
    ⟨(i.2.val k + H).toNat, by
      have bound : i.2.val k ≤ H := by cases k with
        | none => exact i.2.property.1.2
        | some j => exact (i.2.property.2 j).2
      omega⟩
  Fin.cons (i.1.castLE hβ) (Fin.cons (x none) fun j => x (some j))

/-- Admissible binary fields for a pin, with nonnegative parameter exponents. -/
def within (β H : ℕ) (a : Fin (h+2) → Word w) : Prop :=
  (a 0).val < β ∧ (a 1).val ≤ 2*H ∧
    ∀ j : Fin h, H ≤ (a j.succ.succ).val ∧ (a j.succ.succ).val ≤ 2*H

private def wordsIndex (a : Fin (h+2) → Word w) (ha : within β H a) : Index (Fin β) (Fin h) H :=
  (⟨(a 0).val, ha.1⟩, ⟨fun k => match k with
    | none => ((a 1).val : ℤ) - H
    | some j => ((a j.succ.succ).val : ℤ) - H, by
      refine ⟨⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
      · change - (H : ℤ) ≤ ((a 1).val : ℤ) - H
        omega
      · change ((a 1).val : ℤ) - H ≤ H
        have := ha.2.1; omega
      · change 0 ≤ ((a j.succ.succ).val : ℤ) - H
        have := (ha.2.2 j).1; omega
      · change ((a j.succ.succ).val : ℤ) - H ≤ H
        have := (ha.2.2 j).2; omega⟩)

private theorem pinWords_valid (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    within β H (pinWords hβ hH i) := by
  refine ⟨by simp [pinWords], ?_, fun j => ?_⟩
  · change (i.2.val none + H).toNat ≤ 2*H
    have := i.2.property.1.2; omega
  · change H ≤ (i.2.val (some j) + H).toNat ∧ (i.2.val (some j) + H).toNat ≤ 2*H
    have := i.2.property.2 j; omega

private theorem wordsIndex_pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (i : Index (Fin β) (Fin h) H) : wordsIndex (pinWords hβ hH i) (pinWords_valid ..) = i := by
  apply Prod.ext
  · apply Fin.ext; rfl
  · apply Subtype.ext; funext k
    cases k with
    | none =>
      change (((i.2.val none + H).toNat : ℕ) : ℤ) - H = i.2.val none
      have := i.2.property.1.1; omega
    | some j =>
      change (((i.2.val (some j) + H).toNat : ℕ) : ℤ) - H = i.2.val (some j)
      have := (i.2.property.2 j).1; omega

private theorem pinWords_wordsIndex (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (a : Fin (h+2) → Word w) (ha : within β H a) : pinWords hβ hH (wordsIndex a ha) = a := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · apply Fin.ext; rfl
  · apply Fin.ext; change (((a 1).val : ℤ) - H + H).toNat = (a 1).val; simp
  · apply Fin.ext
    change (((a i.succ.succ).val : ℤ) - H + H).toNat = (a i.succ.succ).val
    simp

/-- Explicit coding used by the live and substituted pins of a numbered
residue chart. Only individual `w`-bit words are decoded. -/
noncomputable def boxPinCodec (h : ℕ) (hβ : β ≤ 2^w) (hH : 2*H < 2^w) :
    PinCodec (Index (Fin β) (Fin h) H) ((h+2)*w) where
  encode i := arrayBits _ _ (pinWords hβ hH i)
  decode b :=
    let a := (arrayBits _ _).symm b
    if ha : within β H a then some (wordsIndex a ha) else none
  decode_eq_some b i := by
    let a := (arrayBits _ _).symm b
    change (if ha : within β H a then some (wordsIndex a ha) else none) = some i ↔ _
    constructor
    · split_ifs with ha
      · intro he
        obtain rfl := Option.some.inj he
        rw [pinWords_wordsIndex]
        exact ((arrayBits _ _).apply_symm_apply _).symm
      · simp
    · rintro rfl
      have he : a = pinWords hβ hH i := (arrayBits _ _).symm_apply_apply _
      have ha : within β H a := he ▸ pinWords_valid hβ hH i
      rw [dite_eq_left ha]
      congr 1
      simpa only [he] using wordsIndex_pinWords hβ hH i

/-- The box codec accepts exactly when its decoded words pass the component range checks. -/
theorem boxPinCodec_decode_isSome_iff (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (b : Fin ((h+2)*w) → Bool) :
    ((boxPinCodec h hβ hH).decode b).isSome = true ↔ within β H ((arrayBits (h+2) w).symm b) := by
  simp only [boxPinCodec]
  split_ifs <;> simp_all

/-- A chosen bit of a chosen pin field is an actual little-endian array bit. -/
theorem boxPinCodec_encode_word_get (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (i : Index (Fin β) (Fin h) H) (f : Fin (h+2)) (j : Fin w) :
    (boxPinCodec h hβ hH).encode i (finProdFinEquiv (f,j)) =
      VPVNP.RAMSerialization.wordBits w (pinWords hβ hH i f) j := arrayBits_at ..

/-- Extending a contribution by zero on all rejected binary indices preserves
its finite sum. This includes all extra rows of the padded matrix. -/
theorem PinCodec.sum_decode {I A : Type*} [Fintype I] [AddCommMonoid A] {d : ℕ}
    (codec : PinCodec I d) (f : I → A) :
    ∑ b, (codec.decode b).elim 0 f = ∑ i, f i := by
  have henc (i) := (codec.decode_eq_some (codec.encode i) i).mpr rfl
  let inc : I ↪ (Fin d → Bool) := ⟨codec.encode, fun i j he =>
    Option.some.inj ((henc i).symm.trans (he ▸ henc j))⟩
  calc
    _ = ∑ b ∈ Finset.univ.map inc, (codec.decode b).elim 0 f := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro b _ hb
      cases h : codec.decode b with
      | none => rfl
      | some i =>
        exact (hb (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ((codec.decode_eq_some _ _).mp h).symm⟩)).elim
    _ = _ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (codec.decode (codec.encode i)).elim 0 f = _
      rw [henc]
      rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRemainingRequest.lean
section

/-! # Dependent continuation after a verified prefix

An issued execution takes a boot followed by its dependent time receipt.
Naming the type after these arguments allows an application to retain the
remaining native requests without expanding their dependent telescope.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe ua ub uc

/-- Remaining requests after supplying the actual boot and its charged time. -/
def remainingRequest {A : Sort ua} {B : A → Sort ub} {C : (a : A) → B a → Sort uc}
    (_request : (a : A) → (b : B a) → C a b) (a : A) (b : B a) : Sort uc := C a b

/-- Supply a verified input and its receipt, keeping the remaining
dependent requests grouped in the result type. -/
def supplyReceipt {A : Sort ua} {B : A → Sort ub} {C : (a : A) → B a → Sort uc}
    (request : (a : A) → (b : B a) → C a b) (a : A) (b : B a) :
    remainingRequest request a b := request a b

end Diagonal

end BorderVNP
end Computability
end OAI

end

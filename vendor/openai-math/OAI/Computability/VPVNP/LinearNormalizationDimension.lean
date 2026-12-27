-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMValidatorPost
import OAI.Computability.VPVNP.RAMTapeBoundaryEnds
import Mathlib.Tactic.Linarith
import OAI.Computability.VPVNP.ProjectionDegree
import OAI.Computability.VPVNP.StructuredStackCount
import OAI.Computability.VPVNP.RAMTapeISASemantics
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import OAI.Computability.VPVNP.GradedComponents
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import OAI.Computability.VPVNP.RAMSortPulse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

-- OAI/Computability/VPVNP/RAMTapeBoundary.lean
section

/-!
# Finite stack execution of the local predecessor and last-record checks

The sorted input is a contiguous sequence of five-word slots. Each interior
endpoint contributes its raw five-word last-record field. The machine tests
a clamped field for zero on missing edges. Width and slot count come from
unary stacks. Every field loop takes the same number of instructions on
arbitrary data, including after a failure has been latched.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary

variable {w : ℕ}

private abbrev tally (n : ℕ) := List.replicate n true

private theorem scanRows (hp hs : Bool) (previous sent : RawSlot w) (xs : List (RawSlot w)) (ok : Bool) :
    let result := rows previous xs ok
    StackRuns (code hp hs) (xs.length * (45*w+17)) (.next ok)
      (store (blockBytes xs) (recordBytes previous) (recordBytes sent) (tally w) [] [] (tally xs.length))
      (.next result.2) (store [] (recordBytes result.1) (recordBytes sent) (tally w) [] [] []) := by
  induction xs generalizing previous ok with
  | nil =>
    simp only [rows, List.length_nil, Nat.zero_mul]
    exact .nil ..
  | cons current xs ih =>
    let n := tally xs.length
    let ok' := ok && checked (foldRecord previous current)
    have hr := record_run hp hs .row ok previous current [] (blockBytes xs) (recordBytes sent) [] n
    simp only [recordView, List.append_nil, ite_true] at hr
    have ht := restoreSlot_runs hp hs .row ok' (blockBytes xs) [] (recordBytes sent) (tally w) []
      (recordBytes current).reverse n
    simp only [ite_true, List.reverse_reverse, List.append_nil, List.length_reverse, length_recordBytes] at ht
    have hnext : StackRuns (code hp hs) 1 (.next ok)
        (store (blockBytes (current :: xs)) (recordBytes previous) (recordBytes sent)
          (tally w) [] [] (true :: n))
        (.field .row 0 ok (.tick initial))
        (store (recordBytes current ++ blockBytes xs) (recordBytes previous)
          (recordBytes sent) (tally w) [] [] n) := by
      refine .cons (.pop rfl) ?_
      simp only [store, update_store, List.head?_cons, List.tail_cons, Option.elim_some]
      exact .nil ..
    have h := ((hnext.trans hr).trans ht).trans (ih current ok')
    change StackRuns _ ((xs.length+1)*(45*w+17)) _ _ _ _
    rw [show (xs.length+1)*(45*w+17) =
      1 + 5*(7*w+3) + (2*(5*w)+1) + xs.length*(45*w+17) by rw [Nat.add_mul, Nat.one_mul]; omega]
    exact h

private theorem finish (hp hs : Bool) (last sent : RawSlot w) (ok : Bool) :
    StackRuns (code hp hs) (if hs then 45*w+17 else 5*w+2) (.next ok)
      (store [] (recordBytes last) (recordBytes sent) (tally w) [] [] [])
      (.done (ok && if hs then equalChecked (foldRecord last sent) else (recordBytes sent).all (!·)))
      (store [] (recordBytes (if hs then sent else last)) [] (tally w) [] [] []) := by
  cases hs with
  | false =>
    have h := checkSent_runs hp false ok [] (recordBytes last) (recordBytes sent) (tally w) [] [] []
    simp only [length_recordBytes] at h
    refine .cons (.pop rfl) ?_
    simpa only [store, update_store, List.head?_nil, List.tail_nil, Option.elim_none,
      Bool.false_eq_true, ite_false] using h
  | true =>
    let ok' := ok && equalChecked (foldRecord last sent)
    have hr := record_run hp true .edge ok last sent [] [] [] [] []
    simp only [recordView, List.append_nil, reduceCtorEq, ite_false] at hr
    have ht := restoreSlot_runs hp true .edge ok' [] [] [] (tally w) [] (recordBytes sent).reverse []
    simp only [reduceCtorEq, ite_false, List.reverse_reverse, List.append_nil, List.length_reverse,
      length_recordBytes] at ht
    have h := hr.trans ht
    simp only [ite_true]
    rw [show 45*w+17 = (5*(7*w+3)+(2*(5*w)+1))+1 by omega]
    refine .cons (.pop rfl) ?_
    simpa only [store, update_store, List.head?_nil, List.tail_nil, Option.elim_none, ite_true] using h

private theorem start (hp hs : Bool) (previous sent : RawSlot w) (block slots : List Bool) :
    let s := store block (recordBytes previous) (recordBytes sent) (tally w) [] [] slots
    StackRuns (code hp hs) (1 + if hp then 0 else 20*w+2) .start s
      (.next (hp || (recordBytes previous).all (!·))) s := by
  cases hp with
  | true => exact .cons (.goto rfl) (.nil ..)
  | false =>
    have h₁ := checkPrev_runs false hs true block (recordBytes previous) (recordBytes sent) (tally w) [] [] slots
    simp only [length_recordBytes, Bool.true_and, List.append_nil] at h₁
    have h₂ := restoreSlot_runs false hs .row ((recordBytes previous).all (!·)) block []
      (recordBytes sent) (tally w) [] (recordBytes previous).reverse slots
    simp only [ite_true, List.length_reverse, length_recordBytes, List.reverse_reverse, List.append_nil] at h₂
    have h := h₁.trans h₂
    simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    rw [show 1+(20*w+2) = (2*(5*w)+1+(2*(5*w)+1))+1 by omega]
    exact .cons (.goto rfl) h

/-- Exact number of elementary stack steps, independent of the record bits. -/
def work (hasPredecessor hasSuccessor : Bool) (B w : ℕ) : ℕ :=
  (1 + if hasPredecessor then 0 else 20*w+2) + B*(45*w+17) + if hasSuccessor then 45*w+17 else 5*w+2

theorem work_le (hp hs : Bool) (B w : ℕ) : work hp hs B w ≤ 96*(B+1)*(w+1) := by
  cases hp <;> cases hs <;> simp only [work, ite_true, Bool.false_eq_true, ite_false] <;>
    nlinarith only [Nat.zero_le (B*w), Nat.zero_le B, Nat.zero_le w]

/-- The concrete finite control starts with just the two endpoint fields,
the sorted block, and two unary sizes. It implements all read, outgoing,
and clamping checks. It consumes the sorted block and both scratch stacks
finish empty. -/
theorem runs (hp hs : Bool) (previous sent : RawSlot w) (xs : List (RawSlot w)) :
    let result := rows previous xs (hp || (recordBytes previous).all (!·))
    StackRuns (code hp hs) (work hp hs xs.length w) .start
      (store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
        (List.replicate xs.length true))
      (.done (decision hp hs previous sent xs))
      (store [] (recordBytes (if hs then sent else result.1)) [] (List.replicate w true) [] [] []) := by
  let ok := hp || (recordBytes previous).all (!·)
  let result := rows previous xs ok
  exact ((start hp hs previous sent (blockBytes xs) (tally xs.length)).trans
    (scanRows hp hs previous sent xs ok)).trans (finish hp hs result.1 sent result.2)

/-- The deterministic pass contributes one accepting path exactly when
the scanned fields pass. The final instruction reads the latched status. -/
theorem path_count (hp hs : Bool) (previous sent : RawSlot w) (xs : List (RawSlot w)) :
    stackPaths (code hp hs) (1 + work hp hs xs.length w) .start
      (store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
        (List.replicate xs.length true)) =
      (decision hp hs previous sent xs).toNat := by
  rw [(runs hp hs previous sent xs).paths 1]
  rfl

/-- On a site's actual parsed edge fields the terminal stack program has
one accepting path precisely when the local `checkAt` predicate holds and
the two missing endpoint fields, when present in the physical layout, are zero. -/
theorem path_count_checkAt_iff {B S : ℕ} (hw : 2 ≤ w) (hB : 0 < B)
    (messages : RAMBoundary.Sends S (BurstRAM.Word w)) (v : Fin S)
    (previous sent : RawSlot w) (block : Fin B → RawSlot w)
    (hprev : (RAMSort.parsedSlot hw previous).record = RAMBoundary.receive messages v)
    (hsent : v.val+1 < S → (RAMSort.parsedSlot hw sent).record = RAMBoundary.outgoing messages v) :
    let hp := decide (0 < v.val)
    let hs := decide (v.val+1 < S)
    stackPaths (code hp hs) (1 + work hp hs B w) .start
      (store (blockBytes (List.ofFn block)) (recordBytes previous) (recordBytes sent)
        (List.replicate w true) [] [] (List.replicate B true)) = 1 ↔
      (v.val = 0 → (recordBytes previous).all (!·) = true) ∧
      RAMBoundary.checkAt hB messages v (fun i ↦ (RAMSort.parsedSlot hw (block i)).record) ∧
      (S ≤ v.val+1 → (recordBytes sent).all (!·) = true) := by
  let hp := decide (0 < v.val)
  let hs := decide (v.val+1 < S)
  have hc := path_count hp hs previous sent (List.ofFn block)
  simp only [List.length_ofFn] at hc
  have hedges : (if hs then some (RAMSort.parsedSlot hw sent).record else none) =
      (if v.val+1 < S then some (RAMBoundary.outgoing messages v) else none) := by
    by_cases he : v.val+1 < S <;> simp [hs, he, hsent]
  dsimp only
  rw [hc, Bool.toNat_eq_one, decision_scan hw, hprev, hedges]
  simp only [Bool.and_eq_true, Bool.or_eq_true, hp, hs, decide_eq_true_eq, RAMBoundary.scan_spec hB]
  grind

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSiteTerminal.lean
section

/-!
# Terminal predecessor check on the actual sorted site tapes

The address selects the missing-edge cases. The record scan adds its verdict
to the list of flags produced by the sort. A final linear pass halts with the
conjunction of all of these flags, including after a failed comparison.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteTerminal

open BurstRAM Boundary RAMBoundary

variable {K : Type} [DecidableEq K]

private def branch (ports : Boundary.Port → K) (flags : K) (outgoing incoming : Bool) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := .start
    code
      | .done b => .push flags b none
      | q => (Boundary.code incoming outgoing q).rename ports some
  } : Routine K Boundary.Phase)

private noncomputable def after (ports : Boundary.Port → K) (s : Stacks K) (hp hs : Bool)
    {w : ℕ} (previous sent : RawSlot w) (xs : List (RawSlot w)) : Stacks K :=
  let last := (rows previous xs (hp || (recordBytes previous).all (!·))).1
  installStacks ports s (store [] (recordBytes (if hs then sent else last)) [] (List.replicate w true) [] [] [])

/-- Prepare the final sorted block, the predecessor and sent boundary records, a unary
word-width counter and one marker per slot for the boundary scan. -/
def inputs {w : ℕ} (previous sent : RawSlot w) (xs : List (RawSlot w)) : Stacks Boundary.Port :=
  store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
    (List.replicate xs.length true)

private theorem branch_runs (ports : Boundary.Port → K) (hi : Function.Injective ports) (flags : K)
    (hf : ∀ j, ports j ≠ flags) (hp hs : Bool) (s : Stacks K) {w : ℕ} (prev sent : RawSlot w)
    (xs : List (RawSlot w)) (hb : ∀ j, s (ports j) = inputs prev sent xs j) :
    (branch ports flags hs hp).Runs (Boundary.work hp hs xs.length w+1) s
      (Function.update (after ports s hp hs prev sent xs) flags
        (decision hp hs prev sent xs :: s flags)) := by
  let r := (branch ports flags hs hp).body
  have h := (Boundary.runs hp hs prev sent xs).lift ports hi some s (target := r.standalone)
    (by intro q hq; cases q <;> first | rfl | contradiction)
  have hin := installStacks_eq hi s (inputs prev sent xs) hb
  change StackRuns r.standalone _ (some .start) (installStacks ports s (inputs prev sent xs))
    (some (.done (decision hp hs prev sent xs))) (after ports s hp hs prev sent xs) at h
  rw [hin] at h
  have endFlag : after ports s hp hs prev sent xs flags = s flags := installStacks_outside _ _ hf
  have push := StackStep.push (s := after ports s hp hs prev sent xs) (code := r.standalone)
    (q := some (.done (decision hp hs prev sent xs)))
    (show r.standalone (some (.done _)) = .push flags (decision hp hs prev sent xs) none from rfl)
  rw [endFlag] at push
  exact h.trans (.cons push (.nil ..))

private def verdicts (flags : K) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := none
    code
      | none => .pop flags fun bit => some (if bit.isNone then some true else
          if bit = some true then none else some false)
      | some b => .halt b
  } : Routine K (Option Bool))

private theorem verdicts_count (flags : K) (c : ℕ → Stacks K → ℕ) (extra : ℕ)
    (xs : List Bool) (s : Stacks K) (hf : s flags = xs) :
    (verdicts flags).body.count c (extra+xs.length+2) s = (xs.all id).toNat := by
  induction xs generalizing s extra with
  | nil =>
    change (verdicts flags).body.countFrom c ((extra+1)+1) (some none) s = 1
    change (verdicts flags).body.countFrom c (extra+1) (some (if (s flags).head?.isNone then some true else
      if (s flags).head? = some true then none else some false)) _ = _
    rw [hf]; rfl
  | cons b xs ih =>
    rw [List.length_cons, show extra+(xs.length+1)+2 = (extra+xs.length+2)+1 by omega]
    change (verdicts flags).body.countFrom c ((extra+xs.length+2)+1) (some none) s = _
    change (verdicts flags).body.countFrom c (extra+xs.length+2) (some (if (s flags).head?.isNone then
      some true else if (s flags).head? = some true then none else some false))
      (Function.update s flags (s flags).tail) = _
    rw [hf]
    cases b with
    | false => rfl
    | true => exact ih extra (Function.update s flags xs) (Function.update_self ..)

private theorem verdicts_total (flags : K) (c : ℕ → Stacks K → Prop) (extra : ℕ)
    (xs : List Bool) (s : Stacks K) (hf : s flags = xs) :
    (verdicts flags).body.AllStops c (extra+xs.length+2) s := by
  induction xs generalizing s extra with
  | nil =>
    change (verdicts flags).body.AllStopsFrom c ((extra+1)+1) (some none) s
    change (verdicts flags).body.AllStopsFrom c (extra+1) (some (if (s flags).head?.isNone then some true else
      if (s flags).head? = some true then none else some false)) _
    rw [hf]; trivial
  | cons b xs ih =>
    rw [List.length_cons, show extra+(xs.length+1)+2 = (extra+xs.length+2)+1 by omega]
    change (verdicts flags).body.AllStopsFrom c ((extra+xs.length+2)+1) (some none) s
    change (verdicts flags).body.AllStopsFrom c (extra+xs.length+2) (some (if (s flags).head?.isNone then
      some true else if (s flags).head? = some true then none else some false))
      (Function.update s flags (s flags).tail)
    rw [hf]
    cases b with
    | false => trivial
    | true => exact ih extra (Function.update s flags xs) (Function.update_self ..)

/-- Use the site address to choose the endpoint checks, scan the sorted records, then halt with
the conjunction of the scan verdict and the accumulated sort flags. -/
def routine (ports : Boundary.Port → K) (addr tmp flags : K) : FiniteRoutine K :=
  (SuccessorEnds.dispatch addr tmp (branch ports flags)).followedBy (verdicts flags)

/-- Tick allowance for selecting the endpoint case, checking the sorted records and consuming
every accumulated verdict flag. -/
def steps (d w B : ℕ) (v : Word d) (flags : List Bool) : ℕ :=
  flags.length+3+(4*d+3+(Boundary.work (decide (0<v.val)) (decide (v.val+1<2^d)) B w+1))

theorem steps_le (d w B : ℕ) (v : Word d) (flags : List Bool) :
    steps d w B v flags ≤ flags.length + 4*d + 96*(B+1)*(w+1) + 7 := by
  have h := Boundary.work_le (decide (0<v.val)) (decide (v.val+1<2^d)) B w
  unfold steps
  omega

variable (ports : Boundary.Port → K) (hi : Function.Injective ports) (addr tmp flags : K)
  (hat : addr ≠ tmp) (hf : ∀ j, ports j ≠ flags) {w d : ℕ} (prev sent : RawSlot w)
  (xs : List (RawSlot w)) (v : Word d) (s : Stacks K)
  (ha : s addr = BurstRAM.wordBits v) (ht : s tmp = []) (hb : ∀ j, s (ports j) = inputs prev sent xs j)

include hi hat hf ha ht hb

theorem count (c : ℕ → Stacks K → ℕ) (extra : ℕ) :
    (routine ports addr tmp flags).body.count c (extra + steps d w xs.length v (s flags)) s =
      (decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent xs && (s flags).all id).toNat := by
  let hp := decide (0<v.val)
  let hs := decide (v.val+1<2^d)
  let b := decision hp hs prev sent xs
  let out := Function.update (after ports s hp hs prev sent xs) flags (b :: s flags)
  have h := SuccessorEnds.dispatch_runs addr tmp hat (branch ports flags) s v ha ht
    (branch_runs ports hi flags hf hp hs s prev sent xs hb)
  rw [show extra+steps d w xs.length v (s flags) =
    (extra+(b::s flags).length+2)+(4*d+3+(Boundary.work hp hs xs.length w+1)) by simp [steps,hp,hs]; omega]
  change ((SuccessorEnds.dispatch addr tmp (branch ports flags)).body.followedBy (verdicts flags).body).count c _ s = _
  rw [Routine.count_followedBy, h.count_eq]
  exact verdicts_count flags c extra (b::s flags) out (Function.update_self ..)

theorem total (c : ℕ → Stacks K → Prop) (extra : ℕ) :
    (routine ports addr tmp flags).body.AllStops c (extra + steps d w xs.length v (s flags)) s := by
  let hp := decide (0<v.val)
  let hs := decide (v.val+1<2^d)
  let b := decision hp hs prev sent xs
  let out := Function.update (after ports s hp hs prev sent xs) flags (b :: s flags)
  have h := SuccessorEnds.dispatch_runs addr tmp hat (branch ports flags) s v ha ht
    (branch_runs ports hi flags hf hp hs s prev sent xs hb)
  rw [show extra+steps d w xs.length v (s flags) =
    (extra+(b::s flags).length+2)+(4*d+3+(Boundary.work hp hs xs.length w+1)) by simp [steps,hp,hs]; omega]
  change ((SuccessorEnds.dispatch addr tmp (branch ports flags)).body.followedBy (verdicts flags).body).AllStops c _ s
  rw [Routine.allStops_followedBy, h.allStops_iff]
  exact verdicts_total flags c extra (b::s flags) out (Function.update_self ..)

end RAMTape.SiteTerminal

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortCompareBits.lean
section

/-!
# Finite bit summaries for physical record comparison

The sorter scans each five-word record from its tag through its probe
ordinal. Within a word, the most recent unequal pair of bits decides the
unsigned order. Only the low two bits and the presence of a higher set bit
matter for tag validation. The summaries therefore use a fixed finite state
space independent of the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMSort RAMBoundary TapeWord

/-- A low-order result is retained only while all remaining high bits agree. -/
def orderStep (o : Ordering) (a b : Bool) : Ordering :=
  if a = b then o else if a then .gt else .lt

private def orderWith (a b : ℕ) (tie : Ordering) : Ordering :=
  if a < b then .lt else if b < a then .gt else tie

private theorem order_fold (o : Ordering) (xs ys : List Bool) (h : xs.length = ys.length) :
    Boundary.Field.fold orderStep o xs ys = orderWith (value xs) (value ys) o := by
  induction xs generalizing ys o with
  | nil => cases ys <;> simp_all [Boundary.Field.fold, orderWith, value]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [Boundary.Field.fold, ih _ ys (Nat.succ.inj h)]
      rcases lt_trichotomy (value xs) (value ys) with hlt | he | hgt <;> cases x <;> cases y <;>
        simp [value, orderStep, orderWith] <;> grind

/-- Finite state of one word scan. The bounded tag observations also detect
an all-zero payload word without storing its numerical value. -/
structure WordState where
  /-- Finite tag-decoder state summarizing the bits scanned so far in the left word. -/
  lhs : SuccessorTags.State
  /-- Finite tag-decoder state summarizing the bits scanned so far in the right word. -/
  rhs : SuccessorTags.State
  /-- Unsigned order of the two little-endian prefixes. A later unequal pair of bits supersedes
  the earlier order. -/
  ord : Ordering
  deriving DecidableEq

instance sorterOrderingFintype : Fintype Ordering := ⟨{.lt,.eq,.gt}, fun q ↦ by cases q <;> simp⟩

instance : Fintype WordState := derive_fintype% _

/-- Start a field comparison with both tag decoders empty and the operand words provisionally
equal. -/
def WordState.start : WordState := ⟨.first,.first,.eq⟩

/-- Feed one bit from each operand to its tag decoder and update the unsigned order at this bit
position. -/
def WordState.step (s : WordState) (x y : Bool) : WordState :=
  ⟨SuccessorTags.advance s.lhs x, SuccessorTags.advance s.rhs y, orderStep s.ord x y⟩

private theorem word_fold (s : WordState) (xs ys : List Bool) (h : xs.length = ys.length) :
    Boundary.Field.fold WordState.step s xs ys =
      ⟨xs.foldl SuccessorTags.advance s.lhs, ys.foldl SuccessorTags.advance s.rhs,
        Boundary.Field.fold orderStep s.ord xs ys⟩ := by
  induction xs generalizing ys s with
  | nil => cases ys <;> simp_all [Boundary.Field.fold]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [Boundary.Field.fold, ih _ ys (Nat.succ.inj h)]
      rfl

theorem wordState_spec {w : ℕ} (a b : Word w) :
    let s := Boundary.Field.fold WordState.step WordState.start (wordBits a) (wordBits b)
    SuccessorTags.finish s.lhs = SuccessorTags.Tag.ofNat a.val ∧
      SuccessorTags.finish s.rhs = SuccessorTags.Tag.ofNat b.val ∧
      s.ord = compare a.val b.val := by
  have h : (wordBits a).length = (wordBits b).length := by simp
  simp only [word_fold _ _ _ h, WordState.start, SuccessorTags.finish_fold, order_fold _ _ _ h, value_wordBits, true_and]
  simp only [orderWith, compareOfLessAndEq, compare]
  split_ifs <;> grind

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortDecision.lean
section

/-! # Order and canonicality decisions from the five scanned word fields -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMBoundary RAMSort RAMSerialization SuccessorTags

/-- Information retained about one field after scanning both words, including each decoded tag
category and their unsigned comparison. -/
structure Observation where
  /-- Tag category assigned to the left word, distinguishing zero, one, two, three and larger
  values. -/
  left : Tag
  /-- Tag category assigned to the right word using the same finite decoder. -/
  right : Tag
  /-- Unsigned ordering of the two field words after the scan completes. -/
  ord : Ordering
  deriving DecidableEq

instance : Fintype Observation := derive_fintype% _

/-- One comparison observation for each of the five fields of the paired records. -/
abbrev RecordInfo := Fin 5 → Observation

/-- Finish both tag decoders and retain the word ordering from the completed field scan. -/
def observe (s : WordState) : Observation := ⟨finish s.lhs, finish s.rhs, s.ord⟩

/-- The five field observations computed directly from two raw records' natural word values. -/
def expected {w : ℕ} (a b : RawSlot w) : RecordInfo := fun i ↦
  ⟨Tag.ofNat (a i).val, Tag.ofNat (b i).val, compare (a i).val (b i).val⟩

theorem observe_fold {w : ℕ} (a b : RawSlot w) (i : Fin 5) :
    observe (Boundary.Field.fold WordState.step WordState.start (BurstRAM.wordBits (a i))
      (BurstRAM.wordBits (b i))) = expected a b i := by
  obtain ⟨hl,hr,ho⟩ := wordState_spec (a i) (b i)
  simp only [observe, expected, hl, hr, ho]

/-- Recognize the three occupied record tags, one through three. -/
def used : Tag → Bool
  | .one | .two | .three => true
  | _ => false

private def probe : Tag → Bool
  | .zero | .one => false
  | _ => true

private theorem tags (n : ℕ) :
    used (Tag.ofNat n) = decide (0 < n ∧ n ≤ 3) ∧
    (probe (Tag.ofNat n)).toNat = (if 1 < n then 1 else 0) ∧
    (Tag.ofNat n = .zero ↔ n = 0) := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n + 4 =>
    rw [Tag.ofNat_large (by omega)]
    simp [used, probe]

/-- Return the left-first verdict for an unequal comparison and use the supplied secondary
verdict to break equality. -/
def chooseOrder : Ordering → Bool → Bool
  | .lt, _ => true
  | .gt, _ => false
  | .eq, tie => tie

private theorem chooseOrder_compare (a b : ℕ) (tie : Bool) :
    chooseOrder (compare a b) tie = WordCompare.lexBit a b tie := by
  rcases lt_trichotomy a b with hl | he | hg
  · simp [compare, compareOfLessAndEq, WordCompare.lexBit, chooseOrder, hl, hl.ne]
  · subst b; simp [compare, compareOfLessAndEq, WordCompare.lexBit, chooseOrder]
  · simp [compare, compareOfLessAndEq, WordCompare.lexBit, chooseOrder, not_lt_of_gt hg, hg.ne']

/-- The initialized-address flag is between the address and the timestamp.
The value is consulted only after equal timestamp and kind. -/
def leDecision (f : RecordInfo) : Bool :=
  if used (f 0).right then
    if used (f 0).left then
      chooseOrder (f 1).ord (chooseOrder (compare (probe (f 0).left).toNat (probe (f 0).right).toNat)
        (chooseOrder (f 3).ord (chooseOrder (f 4).ord (chooseOrder (f 0).ord (chooseOrder (f 2).ord true)))))
    else false
  else true

/-- On an arbitrary five-word tuple the scan compares the parsed slots,
including the parser's empty value for unknown tags. -/
theorem leDecision_eq {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    leDecision (expected a b) = decide (parsedSlot hw a ≤ parsedSlot hw b) := by
  rw [← compareSlots_result, ← compareWords_eq hw a b, WordCompare.compareWords_lex]
  simp only [leDecision, expected, chooseOrder_compare, (tags _).1, (tags _).2.1, decide_eq_true_eq]
  have tail : WordCompare.lexBit (a 2).val (b 2).val true = decide (a 2 ≤ b 2) := by
    by_cases he : (a 2).val = (b 2).val
    · simp [WordCompare.lexBit, he, show a 2 ≤ b 2 from Nat.le_of_eq he]
    · by_cases hl : (a 2).val < (b 2).val
      · simp [WordCompare.lexBit, he, hl, show a 2 ≤ b 2 from hl.le]
      · simp [WordCompare.lexBit, he, hl, show ¬a 2 ≤ b 2 from fun h ↦ by
          change (a 2).val ≤ (b 2).val at h; omega]
  rw [tail]

/-- An occupied tag may carry data fields, while an empty record must have all five fields
zero. -/
def canonical (f : Fin 5 → Tag) : Bool := used (f 0) || decide (∀ j, f j = .zero)

theorem canonical_iff {w : ℕ} (hw : 2 ≤ w) (a : RawSlot w) :
    canonical (fun i ↦ Tag.ofNat (a i).val) = true ↔ ∃ r, (recordFormat hw).words r = a := by
  simp only [canonical, (tags _).1, (tags _).2.2, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · have ht : (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by omega
      rcases ht with hi | hr | hw'
      · exact ⟨some ⟨.init,a 1,a 2,a 3,a 4⟩, funext fun i ↦ by fin_cases i <;> first | rfl | exact Fin.ext hi.symm⟩
      · exact ⟨some ⟨.read,a 1,a 2,a 3,a 4⟩, funext fun i ↦ by fin_cases i <;> first | rfl | exact Fin.ext hr.symm⟩
      · exact ⟨some ⟨.write,a 1,a 2,a 3,a 4⟩, funext fun i ↦ by fin_cases i <;> first | rfl | exact Fin.ext hw'.symm⟩
    · exact ⟨none, funext fun j ↦ Fin.ext (h j).symm⟩
  · rintro ⟨_ | ⟨kind,a',v,c,j⟩, rfl⟩
    · exact Or.inr (fun _ ↦ rfl)
    · left
      cases kind with
      | init => change 0 < 1 ∧ 1 ≤ 3; decide
      | read => change 0 < 2 ∧ 2 ≤ 3; decide
      | write => change 0 < 3 ∧ 3 ≤ 3; decide

/-- Check equality of all five fields of the compared records. -/
def equalDecision (f : RecordInfo) : Bool := decide (∀ i, (f i).ord = .eq)

theorem equalDecision_eq {w : ℕ} (a b : RawSlot w) :
    equalDecision (expected a b) = decide (a = b) := by
  apply decide_eq_decide.mpr
  change (∀ i, compare (a i).val (b i).val = .eq) ↔ a = b
  simp only [compare_eq_iff_eq]
  exact ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), fun h i ↦ h ▸ rfl⟩

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/Compression.lean
section

/-!
# Iterating the wire energy estimate

Equation (7.4) of *VP and VNP differ over every field* follows from the
energy estimate for one block and the geometric decrease in the number of
positions. The bound below gives the constant multiplying the initial
position count explicitly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open scoped BigOperators

/-- With positive wire masses of total one, the energy controls total width. -/
theorem widthSum_le_sqrtEnergy {Wire : Type*} [Fintype Wire]
    (width mass : Wire → ℝ) (hpos : ∀ e, 0 < mass e) (htotal : ∑ e, mass e = 1) :
    ∑ e, width e ≤ Real.sqrt (∑ e, width e ^ 2 / mass e) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ width (fun i _ => hpos i)
  simpa only [htotal, div_one] using h

/-- Multiplication by `4^i` makes the one-block estimates telescope. The term
from block `i` then has ratio `4/κ²` to the corresponding term from block
`i-1`. Only the estimates before the specified horizon are needed. -/
theorem scaledEnergy_le (L : ℕ → ℝ) (P c κ : ℝ) (T : ℕ)
    (hstep : ∀ i < T, L (i + 1) ≤ L i / 4 + c * (P / κ ^ i) ^ 2) :
    4 ^ T * L T ≤ L 0 + 4 * c * P ^ 2 * ∑ i ∈ Finset.range T, (4 / κ ^ 2) ^ i := by
  induction T with
  | zero => simp
  | succ t ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hblock := mul_le_mul_of_nonneg_left (hstep t (Nat.lt_succ_self _))
      (by positivity : 0 ≤ (4 : ℝ) ^ (t + 1))
    have hpow : (κ ^ t) ^ 2 = (κ ^ 2) ^ t := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    refine hblock.trans (le_trans ?_ (add_le_add_left hprev _))
    rw [pow_succ, div_pow, div_pow, hpow]
    exact le_of_eq (by ring)

/-- Equation (7.4), with an error coefficient independent of the number
of blocks. Here `P / κ^i` is the position count at the start of block `i`. -/
theorem sqrtEnergy_le (L : ℕ → ℝ) {P c κ : ℝ} (T : ℕ)
    (hP : 0 ≤ P) (hc : 0 ≤ c) (hκ : 2 < κ) (hinit : 0 ≤ L 0)
    (hstep : ∀ i < T, L (i + 1) ≤ L i / 4 + c * (P / κ ^ i) ^ 2) :
    Real.sqrt (L T) ≤ (Real.sqrt (L 0) + P * Real.sqrt (4 * c / (1 - 4 / κ ^ 2))) / 2 ^ T := by
  let r := 4 / κ ^ 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := by
    apply (div_lt_iff₀ (by nlinarith : 0 < κ ^ 2)).mpr
    nlinarith [sq_nonneg (κ - 2)]
  have hsum : ∑ i ∈ Finset.range T, r ^ i ≤ 1 / (1 - r) := by
    simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := T) hr hr')
  have hscaled := scaledEnergy_le L P c κ T hstep
  have hbound : 4 ^ T * L T ≤ L 0 + P ^ 2 * (4 * c / (1 - r)) := by
    calc
      _ ≤ L 0 + 4 * c * P ^ 2 * ∑ i ∈ Finset.range T, r ^ i := hscaled
      _ ≤ L 0 + 4 * c * P ^ 2 * (1 / (1 - r)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum (by positivity)) _
      _ = _ := by ring
  have hs : 0 ≤ 4 * c / (1 - r) := div_nonneg (by positivity) (sub_nonneg.mpr hr'.le)
  change Real.sqrt (L T) ≤ (Real.sqrt (L 0) + P * Real.sqrt (4 * c / (1 - r))) / 2 ^ T
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow, ← pow_mul, Nat.mul_comm T 2, pow_mul]
  norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  calc
    _ ≤ L 0 + P ^ 2 * (4 * c / (1 - r)) := hbound
    _ ≤ _ := by
      rw [add_sq, mul_pow, Real.sq_sqrt hinit, Real.sq_sqrt hs]
      linarith [mul_nonneg (Real.sqrt_nonneg (L 0))
        (mul_nonneg hP (Real.sqrt_nonneg (4 * c / (1 - r))))]

end Compression

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CompressionBudget.lean
section

/-!
# Communication budgets for a compressed pair of groups

Sections 12 and 13 of *VP and VNP differ over every field* compare the
compressed bit count and the number of external accesses with the budget
of a live group. All bounds below are uniform in the choice of compression
terms, with thresholds depending only on the fixed constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open Filter Asymptotics

/-- Every fixed power of the binary logarithm is eventually absorbed by any
positive gap between two real power exponents, with any prescribed coefficient. -/
theorem eventually_absorb_polylog (A : ℝ) (k : ℕ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k ≤ ε * (n : ℝ) ^ b := by
  let D := ⌈(b - a)⁻¹⌉₊ + 1
  let M := ⌈A / ε⌉₊
  have hD : 0 < (D : ℝ) := by dsimp [D]; positivity
  have hgap : (D : ℝ)⁻¹ ≤ b - a := by
    have hceil := Nat.le_ceil ((b - a)⁻¹)
    have hle : (b - a)⁻¹ ≤ (D : ℝ) := by dsimp [D]; push_cast; linarith
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr (sub_pos.mpr hab))).mpr hle
  filter_upwards [BurstRAM.eventually_polylog_le (M ^ D) (k * D), eventually_ge_atTop 1] with n hn hn1
  have hbase : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  have hpoly : ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) ^ D ≤ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast hn
  have hsmall : (M : ℝ) * (n.log2 + 1 : ℝ) ^ k ≤ (n : ℝ) ^ (b - a) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hbase hgap)
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hnpos.le hD).mpr
    simpa only [Real.rpow_natCast] using hpoly
  have hA : A ≤ ε * M := by
    have hm := Nat.le_ceil (A / ε)
    rwa [div_le_iff₀ hε, mul_comm] at hm
  calc
    _ ≤ (ε * M) * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ a * ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) := by ring
    _ ≤ ε * (n : ℝ) ^ a * (n : ℝ) ^ (b - a) := by gcongr
    _ = ε * (n : ℝ) ^ b := by rw [mul_assoc, ← Real.rpow_add hnpos]; ring_nf

/-- The live address exponent can be fixed after the polynomial preparation
exponent. The multiplicative constant and the polylogarithmic power may
still depend on the chosen address exponent. -/
theorem preparation_isLittleO_processors (A : ℕ → ℝ) (k : ℕ → ℕ) {e B : ℕ} (he : e < B) :
    (fun n : ℕ => A B * (n : ℝ) ^ e * (n.log2 + 1 : ℝ) ^ k B) =o[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (B * Nat.clog 2 n)) := by
  apply IsLittleO.of_bound
  intro ε hε
  have hsmall := eventually_absorb_polylog |A B| (k B) (show (e : ℝ) < B by exact_mod_cast he) hε
  filter_upwards [hsmall] with n h
  have hn : (n : ℝ) ^ B ≤ (2 : ℝ) ^ (B * Nat.clog 2 n) := by
    rw [Nat.mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) B
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_nonneg (by positivity : 0 ≤ (n.log2 + 1 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact (by simpa only [Real.rpow_natCast] using h : _ ≤ ε * (n : ℝ) ^ B).trans
    (mul_le_mul_of_nonneg_left hn hε.le)

/-- Equation (12.1) for every energy sequence satisfying the one-block recurrence.
`P` and `W` are the initial position count and width, and `R` is the live site count.
The eventual threshold is independent of these counts and the term choices. -/
theorem eventually_finalWidth_le {θ d c κ A B : ℝ} (hθ : 0 < θ) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hκ : 2 < κ) (hA : 0 ≤ A) (s t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R P W : ℕ) (L : ℕ → ℝ),
      (P : ℝ) ≤ A * R * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s →
      (W : ℝ) ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t →
      0 ≤ L 0 → Real.sqrt (L 0) ≤ d * P * W →
      (∀ i < blockCount θ n, L (i + 1) ≤ L i / 4 + c * ((P : ℝ) / κ ^ i) ^ 2) →
      Real.sqrt (L (blockCount θ n)) ≤ (R : ℝ) * (n : ℝ) ^ (1 - θ / 2) := by
  let D := Real.sqrt (4 * c / (1 - 4 / κ ^ 2))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hterm₁ := eventually_absorb_polylog (2 * d * A * B) (s + t)
    (show 1 - θ < 1 - θ / 2 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hterm₂ := eventually_absorb_polylog (2 * A * D) s
    (show 3 / 4 - θ < 1 - θ / 2 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hterm₁, hterm₂, eventually_ge_atTop 1] with n h₁ h₂ hn
  intro R P W L hP hW hinit hstart hstep
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (Real.sqrt (L 0) + P * D) / 2 ^ blockCount θ n :=
      sqrtEnergy_le L _ (by positivity) hc hκ hinit hstep
    _ ≤ (d * P * W + P * D) * (2 * (n : ℝ) ^ (-θ)) := by
      rw [div_eq_mul_one_div]; gcongr; exact inv_two_pow_blockCount θ hn
    _ ≤ (d * (A * R * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s) *
          (B * (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t) +
          (A * R * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s) * D) *
          (2 * (n : ℝ) ^ (-θ)) := by gcongr
    _ = (R : ℝ) * ((2 * d * A * B) * (n : ℝ) ^ (1 - θ) * (n.log2 + 1 : ℝ) ^ (s + t) +
          (2 * A * D) * (n : ℝ) ^ (3 / 4 - θ) * (n.log2 + 1 : ℝ) ^ s) := by
      rw [show (1 - θ) = (3 / 4 + 1 / 4) + (-θ) by ring, Real.rpow_add hnpos, Real.rpow_add hnpos,
        sub_eq_add_neg, Real.rpow_add hnpos, pow_add]
      ring
    _ ≤ (R : ℝ) * ((1/2) * (n : ℝ) ^ (1-θ/2) + (1/2) * (n : ℝ) ^ (1-θ/2)) := by gcongr
    _ = _ := by ring

/-- Proposition 13.1's external calls and probes use a vanishing fraction of
`R K`. The hypotheses separate the initial geometry, final bit count and the
per-path operation estimate from this asymptotic comparison. -/
theorem simulationCost_isLittleO {R P F work : ℕ → ℕ} {θ δ A C : ℝ} {s t : ℕ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 100) (hδ : δ < θ / 10) (hC : 0 ≤ C)
    (hP : ∀ᶠ n in atTop, (P n : ℝ) ≤ A * R n * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s)
    (hF : ∀ᶠ n in atTop, (F n : ℝ) ≤ R n * (n : ℝ) ^ (1 - θ / 2))
    (hwork : ∀ᶠ n in atTop, (work n : ℝ) ≤ C *
      (P n * (n : ℝ) ^ (1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ t + F n)) :
    (fun n => (work n : ℝ)) =o[atTop] (fun n => (R n : ℝ) * liveBucket δ n) := by
  apply IsLittleO.of_bound
  intro ε hε
  have hs := eventually_absorb_polylog (C * A) (s + t)
    (show 3 / 4 + 1 / 100 < 1 - δ by linarith) (half_pos hε)
  have hf := eventually_absorb_polylog C 0
    (show 1 - θ / 2 < 1 - δ by linarith) (half_pos hε)
  filter_upwards [hP, hF, hwork, hs, hf, eventually_ge_atTop 1] with n hpos hbits hcost hsmall hfinal hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [pow_zero, mul_one] at hfinal
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc
    _ ≤ _ := hcost
    _ ≤ C * (A * R n * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s *
          (n : ℝ) ^ (1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ t + R n * (n : ℝ) ^ (1 - θ / 2)) := by gcongr
    _ = R n * ((C * A) * (n : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ (s + t) +
          C * (n : ℝ) ^ (1 - θ / 2)) := by rw [Real.rpow_add hnpos, pow_add]; ring
    _ ≤ R n * ((ε / 2) * (n : ℝ) ^ (1 - δ) + (ε / 2) * (n : ℝ) ^ (1 - δ)) := by gcongr
    _ = ε * ((R n : ℝ) * (n : ℝ) ^ (1 - δ)) := by ring
    _ ≤ _ := by gcongr; exact (liveBucket_bounds (by linarith : δ ≤ 1) hn).1

/-- Combine the wire-energy and operation estimates for an entire family of paths.
The final bit count is the sum of the actual final arc widths. Only the per-block
recurrence, initial envelopes, and accounting inequality for the simulated path
are required as input. -/
theorem pairSimulation_budget {Wire : ℕ → Type*} [∀ n, Fintype (Wire n)]
    (width : ∀ n, Wire n → ℕ) (mass : ∀ n, Wire n → ℝ)
    (hmass : ∀ᶠ n in atTop, ∀ e, 0 < mass n e) (hnorm : ∀ᶠ n in atTop, ∑ e, mass n e = 1)
    {R P W work : ℕ → ℕ} {L : ℕ → ℕ → ℝ} {θ δ d c κ A B C : ℝ} {s t k : ℕ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 100) (hδ : δ < θ / 10)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hκ : 2 < κ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hP : ∀ᶠ n in atTop, (P n : ℝ) ≤ A * R n * (n : ℝ) ^ (3/4 : ℝ) * (n.log2 + 1 : ℝ) ^ s)
    (hW : ∀ᶠ n in atTop, (W n : ℝ) ≤ B * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t)
    (hinit : ∀ᶠ n in atTop, 0 ≤ L n 0 ∧ Real.sqrt (L n 0) ≤ d * P n * W n)
    (hstep : ∀ᶠ n in atTop, ∀ i < blockCount θ n,
      L n (i + 1) ≤ L n i / 4 + c * ((P n : ℝ) / κ ^ i) ^ 2)
    (hfinal : ∀ᶠ n in atTop, ∑ e, (width n e : ℝ) ^ 2 / mass n e ≤ L n (blockCount θ n))
    (hwork : ∀ᶠ n in atTop, (work n : ℝ) ≤ C *
      (P n * (n : ℝ) ^ (1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ k + ↑(∑ e, width n e))) :
    (∀ᶠ n in atTop, (∑ e, (width n e : ℝ)) ≤ R n * (n : ℝ) ^ (1 - θ / 2)) ∧
    (fun n => (work n : ℝ)) =o[atTop] (fun n => (R n : ℝ) * liveBucket δ n) := by
  have hF : ∀ᶠ n in atTop, (∑ e, (width n e : ℝ)) ≤ R n * (n : ℝ) ^ (1 - θ / 2) := by
    filter_upwards [hP, hW, hinit, hstep, hfinal, hmass, hnorm,
      eventually_finalWidth_le (B := B) hθ hd hc hκ hA s t] with n hp hw hi hs hf hm hunit hbound
    exact (widthSum_le_sqrtEnergy (fun e => (width n e : ℝ)) (mass n) hm hunit).trans
      ((Real.sqrt_le_sqrt hf).trans (hbound (R n) (P n) (W n) (L n) hp hw hi.1 hi.2 hs))
  exact ⟨hF, simulationCost_isLittleO (F := fun n => ∑ e, width n e) hθ hθ' hδ hC hP
    (by simpa using hF) hwork⟩

/-- In a regular network with `P d` arcs of equal mass, bounding each width by `W`
bounds the initial square-root energy by `P d W`, also for an empty network. -/
theorem regularWire_sqrtEnergy_le {Wire : Type*} [Fintype Wire] (width : Wire → ℕ)
    {P d W : ℕ} (hcard : Fintype.card Wire = P * d) (hW : ∀ e, width e ≤ W) :
    Real.sqrt (∑ e, (width e : ℝ) ^ 2 / (1 / ((P : ℝ) * d))) ≤ (P : ℝ) * d * W := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _e : Wire, (W : ℝ) ^ 2 / (1 / ((P : ℝ) * d)) :=
      Finset.sum_le_sum fun e _ => by gcongr; exact_mod_cast hW e
    _ = _ := by simp [hcard, div_eq_mul_inv]; ring

/-- Field lengths and local monomial degrees satisfy the section 12 exponents
whenever the block growth bound is `C₂^T (W+1)`, with any fixed multiplier. -/
theorem eventually_fieldGrowth_le {θ C₂ A B : ℝ} (hθ : 0 ≤ θ) (hC : 1 ≤ C₂)
    (hexp : θ * Real.logb 2 C₂ ≤ 1 / 100) (hA : 0 ≤ A) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ,
      (W : ℝ) ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t →
      A * C₂ ^ blockCount θ n * (W + 1 : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) ∧
      A * C₂ ^ blockCount θ n * (W + 1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
  have hmain := eventually_absorb_polylog (A * (B + 1)) t
    (show (1/100 + 1/4 : ℝ) < 3/10 by norm_num) zero_lt_one
  filter_upwards [hmain, eventually_ge_atTop 1] with n hmain hn
  intro W hW
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hg : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1 (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n.log2]))
  have hw : (W + 1 : ℝ) ≤ (B + 1) * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t := by
    calc _ ≤ B * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t +
              (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t := add_le_add hW hg
         _ = _ := by ring
  have hlen : A * C₂ ^ blockCount θ n * (W + 1 : ℝ) ≤ (n : ℝ) ^ (3/10 : ℝ) := calc
    _ ≤ A * (n : ℝ) ^ (1/100 : ℝ) * ((B + 1) * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t) := by
      gcongr; exact history_pow_blockCount_le hC hθ hn hexp
    _ = A * (B + 1) * (n : ℝ) ^ (1/100 + 1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t := by
      rw [Real.rpow_add (zero_lt_one.trans_le hn1)]; ring
    _ ≤ _ := by simpa only [one_mul] using hmain
  exact ⟨hlen, hlen.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))⟩

/-- Fetching the incident bits and history descriptors at one final vertex fits
in a live bucket. The fixed number of counter updates may be included in `A`. -/
theorem eventually_burst_le {δ : ℝ} (hδ : δ ≤ 1 / 2) (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      A * ((n : ℝ) ^ (3/10 : ℝ) + (n : ℝ) ^ (1/100 : ℝ) * (n.log2 + 1 : ℝ) ^ k) ≤
        (n : ℝ) ^ (1/2 : ℝ) ∧ (n : ℝ) ^ (1/2 : ℝ) ≤ liveBucket δ n := by
  have h₁ := eventually_absorb_polylog A 0 (show (3/10 : ℝ) < 1/2 by norm_num)
    (show (0 : ℝ) < 1/2 by norm_num)
  have h₂ := eventually_absorb_polylog A k (show (1/100 : ℝ) < 1/2 by norm_num)
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with n ha hb hn
  simp only [pow_zero, mul_one] at ha
  constructor
  · linarith only [ha, hb]
  · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)).trans
      (liveBucket_bounds (by linarith) hn).1

/-- With `R ≥ n^5` the total increment from at most `P n^0.01` map occurrences
of degree at most `n^0.4` fits strictly below `R²`, the limit of a `2r`-bit counter. -/
theorem eventually_counter_lt (A : ℝ) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ R P : ℕ, n ^ 5 ≤ R →
      (P : ℝ) ≤ A * R * (n : ℝ) ^ (3/4 : ℝ) * (n.log2 + 1 : ℝ) ^ s →
      (P : ℝ) * (n : ℝ) ^ (1/100 : ℝ) * (n : ℝ) ^ (2/5 : ℝ) < (R : ℝ) ^ 2 := by
  have hsmall := eventually_absorb_polylog A s
    (show (3/4 + 1/100 + 2/5 : ℝ) < 4 by norm_num) zero_lt_one
  filter_upwards [hsmall, eventually_ge_atTop 2] with n hsmall hn
  intro R P hR hP
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hR' : (n : ℝ)^5 ≤ R := by exact_mod_cast hR
  have hnpos : 0 < (n : ℝ) := zero_lt_one.trans hn1
  have hpos : 0 < (R : ℝ) := (pow_pos hnpos 5).trans_le hR'
  calc
    _ ≤ (A * R * (n : ℝ) ^ (3/4 : ℝ) * (n.log2 + 1 : ℝ) ^ s) *
        (n : ℝ) ^ (1/100 : ℝ) * (n : ℝ) ^ (2/5 : ℝ) := by gcongr
    _ = (R : ℝ) * (A * (n : ℝ) ^ (3/4 + 1/100 + 2/5 : ℝ) * (n.log2 + 1 : ℝ) ^ s) := by
      rw [Real.rpow_add hnpos, Real.rpow_add hnpos]; ring
    _ ≤ (R : ℝ) * (n : ℝ) ^ (4 : ℕ) := by gcongr; simpa using hsmall
    _ < (R : ℝ) * (n : ℝ) ^ (5 : ℕ) :=
      mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hn1 (by decide)) hpos
    _ ≤ _ := by rw [pow_two]; gcongr

end Compression

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CircuitGrammarSpan.lean
section

/-!
# Eliminating same-degree dependencies in a circuit

For degrees at least two, every homogeneous piece of a gate lies in the linear span
of products of two positive-degree pieces of circuit nodes. Constants, additions,
subtractions and degree-zero factors can thus be absorbed into the scalar labels
of the graded grammar in Section 8.1 of *VP and VNP differ over every field*.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R V H : Type*} [CommRing R] {n : ℕ}

private theorem positive_component_C (a : R) {k : ℕ} (hk : k ≠ 0) :
    homogeneousComponent k (C a : MvPolynomial V R) = 0 := by
  simp [homogeneousComponent_of_mem (isHomogeneous_C V a), hk]

/-- The start state, all variable inputs and one state per binary gate. -/
abbrev Circuit.GrammarSlots (V : Type*) (n : ℕ) := Option (V ⊕ Fin n)

/-- Read the polynomial at a grammar slot, returning the circuit output at the start slot, `X
v` at a variable slot, or the computed gate polynomial at a gate slot. -/
noncomputable def Circuit.slotPolynomial (c : Circuit R V n) :
    Circuit.GrammarSlots V n → MvPolynomial V R
  | none => c.polynomial
  | some (.inl v) => X v
  | some (.inr j) => c.program.run C X j

private theorem Ref.read_mem_or_constant {p : Program R V n} (r : Ref R V n)
    (v : H → MvPolynomial V R) (hX : ∀ a, X a ∈ Set.range v)
    (hp : ∀ j, p.run C X j ∈ Set.range v) :
    r.read C X (p.run C X) ∈ Set.range v ∨ ∃ a, r.read C X (p.run C X) = C a := by
  cases r with
  | const a => exact Or.inr ⟨a, rfl⟩
  | var x => exact Or.inl (hX x)
  | gate j => exact Or.inl (hp j)

private theorem Ref.component_mem {p : Program R V n} (r : Ref R V n)
    (M : Submodule R (MvPolynomial V R)) {d : ℕ} (hd : 1 < d)
    (hp : ∀ j, homogeneousComponent d (p.run C X j) ∈ M) :
    homogeneousComponent d (r.read C X (p.run C X)) ∈ M := by
  cases r with
  | const a => simp [Ref.read, positive_component_C a (by omega : d ≠ 0)]
  | var x =>
    rw [Ref.read, homogeneousComponent_of_mem (isHomogeneous_X R x)]
    split
    · omega
    · exact M.zero_mem
  | gate j => exact hp j

private theorem component_product_mem {d : ℕ} (p q : MvPolynomial V R)
    (M : Submodule R (MvPolynomial V R)) (v : H → MvPolynomial V R)
    (hp : homogeneousComponent d p ∈ M) (hq : homogeneousComponent d q ∈ M)
    (hpv : p ∈ Set.range v ∨ ∃ a, p = C a) (hqv : q ∈ Set.range v ∨ ∃ a, q = C a)
    (hprod : ∀ i j a b, 0 < a → 0 < b → a + b = d →
      homogeneousComponent a (v i) * homogeneousComponent b (v j) ∈ M) :
    homogeneousComponent d (p * q) ∈ M := by
  rw [homogeneousComponent_mul]
  apply M.sum_mem
  rintro ⟨a, b⟩ hab
  have hab' : a + b = d := Finset.mem_antidiagonal.mp hab
  by_cases ha : a = 0
  · subst a
    simp only [zero_add] at hab'
    subst b
    simpa only [homogeneousComponent_zero, smul_eq_C_mul] using M.smul_mem (p.coeff 0) hq
  by_cases hb : b = 0
  · subst b
    simp only [add_zero] at hab'
    subst a
    simpa only [homogeneousComponent_zero, smul_eq_C_mul, mul_comm] using M.smul_mem (q.coeff 0) hp
  rcases hpv with ⟨i, rfl⟩ | ⟨x, rfl⟩
  · rcases hqv with ⟨j, rfl⟩ | ⟨y, rfl⟩
    · exact hprod i j a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab'
    · simp [positive_component_C y hb]
  · simp [positive_component_C x ha]

private theorem Program.components_mem (p : Program R V n) (M : Submodule R (MvPolynomial V R))
    (v : H → MvPolynomial V R) {d : ℕ} (hd : 1 < d) (hX : ∀ a, X a ∈ Set.range v)
    (hprod : ∀ i j a b, 0 < a → 0 < b → a + b = d →
      homogeneousComponent a (v i) * homogeneousComponent b (v j) ∈ M)
    (hp : ∀ j, p.run C X j ∈ Set.range v) :
    ∀ j, homogeneousComponent d (p.run C X j) ∈ M := by
  induction p with
  | nil => exact fun j ↦ j.elim0
  | snoc p op a b ih =>
    have hprev : ∀ j, p.run C X j ∈ Set.range v := fun j ↦
      by simpa only [Program.run, Fin.lastCases_castSucc] using hp j.castSucc
    have ha := a.component_mem M hd (ih hprev)
    have hb := b.component_mem M hd (ih hprev)
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Program.run, Fin.lastCases_last]
      cases op with
      | add => simpa only [BinOp.apply, map_add] using M.add_mem ha hb
      | sub => simpa only [BinOp.apply, map_sub] using M.sub_mem ha hb
      | mul =>
        exact component_product_mem _ _ M v ha hb (a.read_mem_or_constant v hX hprev)
          (b.read_mem_or_constant v hX hprev) hprod
    · simpa only [Program.run, Fin.lastCases_castSucc] using ih hprev i

/-- Every graded state of degree above one is in the span of lower-degree productions,
using the specified slots for this very circuit, including its output slot. -/
theorem Circuit.slot_component_mem (c : Circuit R V n) {d : ℕ} (hd : 1 < d)
    (M : Submodule R (MvPolynomial V R))
    (hprod : ∀ i j a b, 0 < a → 0 < b → a + b = d →
      homogeneousComponent a (c.slotPolynomial i) * homogeneousComponent b (c.slotPolynomial j)
        ∈ M) :
    ∀ h, homogeneousComponent d (c.slotPolynomial h) ∈ M := by
  have hX : ∀ a, X a ∈ Set.range c.slotPolynomial := fun a ↦ ⟨some (.inl a), rfl⟩
  have hp : ∀ j, c.program.run C X j ∈ Set.range c.slotPolynomial :=
    fun j ↦ ⟨some (.inr j), rfl⟩
  have hgate := c.program.components_mem M c.slotPolynomial hd hX hprod hp
  rintro (_ | (a | j))
  · exact c.output.component_mem M hd hgate
  · exact (Ref.var a : Ref R V n).component_mem M hd hgate
  · exact hgate j

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CircuitGrammar.lean
section

/-!
# Graded parse labels for exact circuits

An exact circuit determines one assignment of the labels of the grammar of Section 8.1
of *VP and VNP differ over every field*. This assignment works simultaneously for all
homogeneous pieces up to the prescribed cutoff and for all gate, variable and output
states. It allows arbitrary field constants and does not require homogeneous intermediate
gate computations.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {R V H : Type*} [CommRing R] [Fintype V] [Fintype H] {n D : ℕ}

omit [Fintype V] in
private theorem Circuit.exists_production_labels (c : Circuit R V n)
    (state : H → Circuit.GrammarSlots V n) (surj : Function.Surjective state)
    (d : Fin D) (h : H) (hd : d.val ≠ 0) :
    ∃ w : Fin d.val → H → H → R, homogeneousComponent (d.val + 1) (c.slotPolynomial (state h)) =
      ∑ b, ∑ i, ∑ j, C (w b i j) *
        homogeneousComponent ((leftDegree d b).val + 1) (c.slotPolynomial (state i)) *
        homogeneousComponent ((rightDegree d b).val + 1) (c.slotPolynomial (state j)) := by
  classical
  let prod (s : Fin d.val × H × H) : MvPolynomial V R :=
    homogeneousComponent ((leftDegree d s.1).val + 1) (c.slotPolynomial (state s.2.1)) *
    homogeneousComponent ((rightDegree d s.1).val + 1) (c.slotPolynomial (state s.2.2))
  have hmem : homogeneousComponent (d.val + 1) (c.slotPolynomial (state h)) ∈
      Submodule.span R (Set.range prod) := by
    apply c.slot_component_mem (by omega)
    intro i j a b ha hb hab
    obtain ⟨i', rfl⟩ := surj i
    obtain ⟨j', rfl⟩ := surj j
    let split : Fin d.val := ⟨a - 1, by omega⟩
    have hl : (leftDegree d split).val + 1 = a := by change a - 1 + 1 = a; omega
    have hr : (rightDegree d split).val + 1 = b := by
      have htotal := split_degrees d split
      omega
    rw [← hl, ← hr]
    exact Submodule.subset_span (Set.mem_range_self (split, i', j') : prod _ ∈ _)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hmem
  refine ⟨fun b i j ↦ w (b, i, j), ?_⟩
  simpa only [Fintype.sum_prod_type, prod, smul_eq_C_mul, mul_assoc] using hw.symm

/-- A single assignment of the scalar labels represents the given circuit at every
state and every degree up to `D`. The state list can contain extra copies of any slot. -/
theorem Circuit.exists_parseGrammar_on (c : Circuit R V n) (D : ℕ)
    (state : H → Circuit.GrammarSlots V n) (surj : Function.Surjective state) :
    ∃ G : ParseGrammar R V H D, ∀ d h,
      G.eval d h = homogeneousComponent (d.val + 1) (c.slotPolynomial (state h)) := by
  classical
  let binary (d : Fin D) (h : H) : Fin d.val → H → H → R :=
    if hd : d.val ≠ 0 then (c.exists_production_labels state surj d h hd).choose
    else fun _ _ _ ↦ 0
  let G : ParseGrammar R V H D :=
    ⟨fun h v ↦ (c.slotPolynomial (state h)).coeff (Finsupp.single v 1), binary⟩
  refine ⟨G, G.eval_eq_of_recurrence _ ?_ ?_⟩
  · intro d h hd
    simpa only [hd, zero_add] using homogeneousComponent_one_eq_sum (c.slotPolynomial (state h))
  · intro d h hd
    simpa only [G, binary, dite_eq_left hd] using
      (c.exists_production_labels state surj d h hd).choose_spec

/-- The start state computes the requested piece of the exact output polynomial. -/
theorem Circuit.exists_parseGrammar (c : Circuit R V n) (D : ℕ) :
    ∃ G : ParseGrammar R V (Circuit.GrammarSlots V n) D, ∀ d,
      G.eval d none = homogeneousComponent (d.val + 1) c.polynomial := by
  obtain ⟨G, hG⟩ := c.exists_parseGrammar_on D id Function.surjective_id
  exact ⟨G, fun d ↦ hG d none⟩

/-- The state count is one plus the number of variables and binary gates. -/
theorem Circuit.card_grammarSlots (V : Type*) [Fintype V] (n : ℕ) :
    Fintype.card (Circuit.GrammarSlots V n) = Fintype.card V + n + 1 := by
  simp [GrammarSlots]

/-- The prescribed rectangular table can be padded to any sufficiently large width.
The start slot is number zero (number one in the paper). -/
theorem Circuit.exists_parseGrammar_fin (c : Circuit R V n) (D S : ℕ)
    (hS : Fintype.card V + n + 1 ≤ S) :
    ∃ G : ParseGrammar R V (Fin S) D, ∀ d,
      G.eval d ⟨0, by omega⟩ = homogeneousComponent (d.val + 1) c.polynomial := by
  classical
  obtain ⟨e⟩ : Nonempty (Circuit.GrammarSlots V n ↪ Fin S) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [card_grammarSlots, Fintype.card_fin])
  let start : Fin S := ⟨0, by omega⟩
  let switch := Equiv.swap (e none) start
  let state : Fin S → Circuit.GrammarSlots V n := Function.invFun e ∘ switch
  have hs : Function.Surjective state :=
    (Function.leftInverse_invFun e.injective).surjective.comp switch.surjective
  obtain ⟨G, hG⟩ := c.exists_parseGrammar_on D state hs
  have hstart : state start = none := by
    simp only [state, switch, Function.comp_apply, Equiv.swap_apply_right]
    exact Function.leftInverse_invFun e.injective none
  exact ⟨G, fun d ↦ by simpa only [hstart, slotPolynomial] using hG d start⟩

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/BooleanTranscript.lean
section

/-!
# Boolean gate transcripts

Section 1.1 of *VP and VNP differ over every field* represents a deterministic
Boolean verifier by summing a product of local consistency tests over all gate
values. Each gate in the verifier may reuse any previously computed gate. On
Boolean inputs the product singles out its unique transcript over every field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BooleanTranscript

variable {σ R S : Type*} {n : ℕ}

/-- Encode a Boolean value by the corresponding ring element. -/
def bit [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

/-- Equality test on two Boolean-valued elements of a ring. -/
def equalBit [CommRing R] (a b : R) : R := a * b + (1 - a) * (1 - b)

theorem equalBit_bits [CommRing R] (a b : Bool) :
    equalBit (bit a : R) (bit b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [equalBit, bit]

/-- AND and NOT with topologically ordered references, a complete Boolean gate basis. -/
inductive Gate (σ : Type*) (n : ℕ) where
  | and (a b : Ref Bool σ n)
  | not (a : Ref Bool σ n)

/-- Compute the Boolean result of an AND or NOT gate from its referenced inputs and earlier
wires. -/
def Gate.eval (input : σ → Bool) (wires : Fin n → Bool) : Gate σ n → Bool
  | .and a b => a.read id input wires && b.read id input wires
  | .not a => !(a.read id input wires)

/-- Interpret AND as multiplication and NOT as subtraction from one in the coefficient ring. -/
def Gate.arith [CommRing R] (input : σ → R) (wires : Fin n → R) : Gate σ n → R
  | .and a b => a.read bit input wires * b.read bit input wires
  | .not a => 1 - a.read bit input wires

private theorem read_bits [CommRing R] (input : σ → Bool) (w : Fin n → Bool) (r : Ref Bool σ n) :
    r.read (bit (R := R)) (bit ∘ input) (bit ∘ w) = bit (r.read id input w) := by
  cases r <;> rfl

theorem Gate.arith_bits [CommRing R] (input : σ → Bool) (w : Fin n → Bool) (g : Gate σ n) :
    g.arith (bit ∘ input) (bit ∘ w) = (bit (g.eval input w) : R) := by
  cases g with
  | and a b =>
    simp only [Gate.arith, Gate.eval, read_bits]
    cases a.read id input w <;> cases b.read id input w <;> simp [bit]
  | not a =>
    simp only [Gate.arith, Gate.eval, read_bits]
    cases a.read id input w <;> simp [bit]

/-- A Boolean program built by adjoining one gate at a time. Each new gate can refer to all
preceding gates. -/
inductive Program (σ : Type*) : ℕ → Type _ where
  | nil : Program σ 0
  | snoc {n : ℕ} (p : Program σ n) (g : Gate σ n) : Program σ (n + 1)

/-- The Boolean value at each gate after running the program on the given inputs. -/
def Program.run (input : σ → Bool) : {n : ℕ} → Program σ n → Fin n → Bool
  | _, .nil => Fin.elim0
  | _, .snoc p g => Fin.snoc (p.run input) (g.eval input (p.run input))

/-- Product of all gate tests, evaluated on a proposed transcript. -/
def Program.check [CommRing R] (input : σ → R) : {n : ℕ} → Program σ n → (Fin n → R) → R
  | _, .nil, _ => 1
  | k + 1, .snoc p g, w =>
    p.check input (Fin.init w) * equalBit (g.arith input (Fin.init w)) (w (Fin.last k))

/-- The gate tests have value one at the true transcript and zero at every other
Boolean transcript. This is an identity over any commutative ring. -/
theorem Program.check_bits [CommRing R] (input : σ → Bool) (p : Program σ n) (w : Fin n → Bool) :
    p.check (bit ∘ input) (bit ∘ w) = if w = p.run input then (1 : R) else 0 := by
  induction p with
  | nil => simp [Program.check, Subsingleton.elim w (Program.nil.run input)]
  | @snoc k p g ih =>
    obtain ⟨⟨b, v⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).surjective w
    change (p.snoc g).check (bit ∘ input) (bit ∘ Fin.snoc v b) =
      if Fin.snoc v b = (p.snoc g).run input then (1 : R) else 0
    simp only [Program.check, Program.run, ← Fin.comp_init, Fin.init_snoc,
      Function.comp_apply, Fin.snoc_last, ih, Gate.arith_bits, equalBit_bits, Fin.snoc_inj]
    by_cases h : v = p.run input
    · subst v
      simp [eq_comm]
    · simp [h]

/-- A Boolean program together with the reference whose bit is returned to the verifier. -/
structure Circuit (σ : Type*) (n : ℕ) where
  /-- The ordered gates whose computed bits form the transcript. -/
  program : Program σ n
  /-- The input, Boolean constant, or gate bit chosen as the circuit's result. -/
  output : Ref Bool σ n

/-- Evaluate the program on the Boolean input and read its designated output bit. -/
def Circuit.eval (c : Circuit σ n) (input : σ → Bool) : Bool :=
  c.output.read id input (c.program.run input)

/-- The transcript tests multiplied by the acceptance indicator. -/
def Circuit.weight [CommRing R] (c : Circuit σ n) (input : σ → R) (w : Fin n → R) : R :=
  c.program.check input w * c.output.read bit input w

/-- Summing over gate assignments recovers the Boolean verifier's answer. -/
theorem Circuit.sum_weight_bits [CommRing R] (c : Circuit σ n) (input : σ → Bool) :
    ∑ w : Fin n → Bool, c.weight (bit ∘ input) (bit ∘ w) = (bit (c.eval input) : R) := by
  simp [Circuit.weight, Program.check_bits, ite_mul, read_bits, Circuit.eval]

private theorem read_hom [CommRing R] [CommRing S] (f : R →+* S) (input : σ → R)
    (w : Fin n → R) (r : Ref Bool σ n) :
    f (r.read bit input w) = r.read bit (f ∘ input) (f ∘ w) := by
  cases r with
  | const b => cases b <;> simp [Ref.read, bit]
  | var | gate => rfl

private theorem Gate.arith_hom [CommRing R] [CommRing S] (f : R →+* S) (input : σ → R)
    (w : Fin n → R) (g : Gate σ n) :
    f (g.arith input w) = g.arith (f ∘ input) (f ∘ w) := by
  cases g <;> simp [Gate.arith, read_hom]

theorem Program.check_hom [CommRing R] [CommRing S] (f : R →+* S) (input : σ → R)
    (p : Program σ n) (w : Fin n → R) :
    f (p.check input w) = p.check (f ∘ input) (f ∘ w) := by
  induction p with
  | nil => simp [Program.check]
  | snoc p g ih => simp [Program.check, equalBit, ih, Gate.arith_hom, Fin.comp_init]

theorem Circuit.weight_hom [CommRing R] [CommRing S] (f : R →+* S) (c : Circuit σ n)
    (input : σ → R) (w : Fin n → R) :
    f (c.weight input w) = c.weight (f ∘ input) (f ∘ w) := by
  simp [Circuit.weight, Program.check_hom, read_hom]

end BooleanTranscript

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GrammarSize.lean
section

/-! # Size bounds for the ordered circuit grammar

A tree at layer `d` has `d` binary productions and `d + 1` terminals. There
are Catalan many ordered shapes, two state choices at each binary production,
and one variable choice at each terminal. The labels are shared among all parses.
-/

namespace OAI
namespace Computability
namespace VPVNP

open ParseGrammar

variable (V H : Type*) [Fintype V] [Fintype H]

/-- Number of ordered parses with fixed root state. -/
theorem card_orderedParse (d : ℕ) : Fintype.card (OrderedParse V H d) =
    catalan d * Fintype.card H ^ (2 * d) * Fintype.card V ^ (d + 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simpa using Fintype.card_congr (OrderedParse.leafEquiv (V := V) (H := H))
    | succ d =>
      rw [Fintype.card_congr (OrderedParse.nodeEquiv (V := V) (H := H) d),
        Fintype.card_sigma, catalan_succ, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      have hsplit : b.val ≤ d := Nat.le_of_lt_succ b.isLt
      simp only [Fintype.card_prod, ih b.val b.isLt, ih (d - b.val) (by omega)]
      have hs : 2 * (d + 1) = 2 * b.val + 2 * (d - b.val) + 1 + 1 := by omega
      have hv : d + 1 + 1 = (b.val + 1) + (d - b.val + 1) := by omega
      simp only [hs, hv, pow_add, pow_one]
      ring

/-- The shape count at layer `d` is at most `4 ^ d`. -/
theorem catalan_le_four_pow (d : ℕ) : catalan d ≤ 4 ^ d := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow d)

/-- A bound on the number of parses prior to imposing a coefficient query. -/
theorem card_orderedParse_le (d : ℕ) : Fintype.card (OrderedParse V H d) ≤
    4 ^ d * Fintype.card H ^ (2 * d) * Fintype.card V ^ (d + 1) := by
  rw [card_orderedParse]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (catalan_le_four_pow d))

/-- The grammar has polynomially many scalar labels in the variable count, the
state count and the degree cutoff. -/
theorem card_grammarLabel_le (n : ℕ) : Fintype.card (GrammarLabel V H n) ≤
    Fintype.card H * Fintype.card V + n ^ 2 * Fintype.card H ^ 3 := by
  rw [card_grammarLabel]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  calc
    (∑ d : Fin n, d.val) ≤ ∑ _ : Fin n, n := Finset.sum_le_sum fun d _ => d.isLt.le
    _ = n ^ 2 := by simp [pow_two]

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GrammarCoefficientBounds.lean
section

/-!
# Bounds for the coefficients of the label equations

The coefficient of a label monomial in the integer query `Bₓ` counts ordered
parses with that exact histogram whose terminals match the input word. The number
of such trees bounds every coefficient uniformly over subsequent choices of scalars.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar
open scoped Classical

variable {H : Type*} [Fintype H] {n m : ℕ}

/-- The integer label coefficient counts matching trees, once per ordered parse. -/
theorem coeff_labelQuery_eq_card (d : Fin n) (h : H) (x : Fin m → Bool)
    (e : GrammarLabel (Fin m × Bool) H n →₀ ℕ) :
    (labelQuery d h x).coeff e =
      ((Finset.univ.filter fun p : OrderedParse (Fin m × Bool) H d.val ↦
        (p.leaves : Multiset (Fin m × Bool)) = (List.ofFn (fun i ↦ (i, x i)) : Multiset _) ∧
          histogram d h p = e).card : ℤ) := by
  classical
  rw [labelQuery, pairedExponent,
    coeff_eval_query_multiset (universalGrammar (Fin m × Bool) H n) d h (fun i ↦ (i, x i)),
    coeff_sum, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [universalGrammar_weight_eq_histogram]
  split_ifs <;> simp_all [coeff_monomial]

/-- Every queried coefficient is nonnegative and at most the total count of ordered
parses. In particular its bit length is bounded independently of field constants. -/
theorem coeff_labelQuery_bounds (d : Fin n) (h : H) (x : Fin m → Bool)
    (e : GrammarLabel (Fin m × Bool) H n →₀ ℕ) :
    0 ≤ (labelQuery d h x).coeff e ∧
      (labelQuery d h x).coeff e ≤
        (4 ^ d.val * Fintype.card H ^ (2 * d.val) * Fintype.card (Fin m × Bool) ^ (d.val + 1) : ℕ) := by
  rw [coeff_labelQuery_eq_card]
  constructor
  · positivity
  · exact_mod_cast (Finset.card_filter_le _ _).trans
      (Finset.card_univ.le.trans (card_orderedParse_le (Fin m × Bool) H d.val))

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LinearNormalizationDimension.lean
section

/-!
# Number of variables in an integral polynomial normalization

In a polynomial ring over a field, an injective integral normalization has
as many coordinates as the ambient polynomial ring has variables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

/-- Integrality of an algebra homomorphism makes each target element integral
over its image subalgebra. -/
theorem isIntegral_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : f.IsIntegral)
    (p : B) : IsIntegral f.range p :=
  RingHom.IsIntegralElem.of_comp
    (f := f.rangeRestrict.toRingHom) (g := algebraMap f.range B) (hf p)

/-- Integrality over the image characterizes an integral homomorphism. -/
theorem isIntegral_iff_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
    f.IsIntegral ↔ ∀ p : B, IsIntegral f.range p := by
  refine ⟨isIntegral_range f, fun h ↦ ?_⟩
  exact RingHom.IsIntegral.trans f.rangeRestrict.toRingHom (algebraMap f.range B)
    (RingHom.isIntegral_of_surjective _ f.rangeRestrict_surjective) h

/-- The image of the source variables is a transcendence basis of the target,
so the two polynomial rings have the same number of variables. -/
theorem numVars_eq_of_integral_injective {K : Type*} [Field K] {s m : ℕ}
    (f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K)
    (hf : Function.Injective f) (hi : f.IsIntegral) : s = m := by
  let P := MvPolynomial (Fin s) K
  let Q := MvPolynomial (Fin m) K
  let : Algebra P Q := f.toRingHom.toAlgebra
  let : IsScalarTower K P Q := .of_algebraMap_eq fun k ↦ (f.commutes k).symm
  let : FaithfulSMul P Q := (faithfulSMul_iff_algebraMap_injective P Q).mpr hf
  let : Algebra.IsIntegral P Q := ⟨hi⟩
  have h := (IsTranscendenceBasis.mvPolynomial (Fin s) K).algebraMap_comp (A := Q)
  simpa using h.cardinalMk_eq (IsTranscendenceBasis.mvPolynomial (Fin m) K)

end LinearNormalization

end VPVNP
end Computability
end OAI

end

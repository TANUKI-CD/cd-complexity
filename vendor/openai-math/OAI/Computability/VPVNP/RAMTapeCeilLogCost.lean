-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.MinMax
import Mathlib.Data.Nat.Log

-- OAI/Computability/VPVNP/RAMBuckets.lean
section

/-!
# Partitioning RAM calls by cumulative cost

In Lemma 10.1 of *VP and VNP differ over every field*, the site of a call is
determined by its starting cost. A call costs one plus its number of external
probes. The construction below preserves the full sequence of calls, so calls
with identical costs but different nondeterministic choices remain distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBuckets

variable {Call : Type*}

/-- Cost of a contiguous sequence of calls. -/
def cost (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => (1 + probes a) + cost probes xs

@[simp] theorem cost_append (probes : Call → ℕ) (xs ys : List Call) :
    cost probes (xs ++ ys) = cost probes xs + cost probes ys := by
  induction xs with
  | nil => simp [cost]
  | cons a xs ih => simp [cost, ih, Nat.add_assoc]

@[simp] theorem cost_eq_zero_iff (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = 0 ↔ xs = [] := by
  cases xs <;> simp [cost]

/-- All calls start before the boundary, including a last call that may finish
on or beyond the boundary. -/
def StartsBefore (probes : Call → ℕ) (boundary : ℕ) : ℕ → List Call → Prop
  | _, [] => True
  | start, a :: xs =>
    start < boundary ∧ StartsBefore probes boundary (start + (1 + probes a)) xs

/-- Split immediately before the first call that starts on or beyond the boundary. -/
def split (probes : Call → ℕ) (boundary : ℕ) : ℕ → List Call → List Call × List Call
  | _, [] => ([], [])
  | start, a :: xs =>
    if start < boundary then
      let rest := split probes boundary (start + (1 + probes a)) xs
      (a :: rest.1, rest.2)
    else ([], a :: xs)

/-- The site takes an initial segment. It can stop with work left only after
reaching its boundary. -/
structure IsSplit (probes : Call → ℕ) (boundary start : ℕ) (xs front rest : List Call) : Prop where
  append_eq : front ++ rest = xs
  before : StartsBefore probes boundary start front
  stopped : rest ≠ [] → boundary ≤ start + cost probes front

theorem split_spec (probes : Call → ℕ) (boundary start : ℕ) (xs : List Call) :
    IsSplit probes boundary start xs (split probes boundary start xs).1
      (split probes boundary start xs).2 := by
  induction xs generalizing start with
  | nil => exact ⟨rfl, trivial, by simp [split]⟩
  | cons a xs ih =>
    by_cases h : start < boundary
    · simp only [split, h, ↓reduceIte]
      have hr := ih (start + (1 + probes a))
      exact ⟨by simp [hr.append_eq], ⟨h, hr.before⟩,
        fun hn => by simpa [cost, Nat.add_assoc] using hr.stopped hn⟩
    · simp only [split, h, ↓reduceIte]
      exact ⟨rfl, trivial, fun _ => by simpa [cost] using Nat.le_of_not_gt h⟩

theorem IsSplit.eq_split {probes : Call → ℕ} {boundary start : ℕ} {xs front rest : List Call}
    (h : IsSplit probes boundary start xs front rest) :
    split probes boundary start xs = (front, rest) := by
  rcases h with ⟨rfl, hbefore, hstop⟩
  induction front generalizing start with
  | nil =>
    cases rest with
    | nil => rfl
    | cons a rest =>
      have hc := hstop (by simp)
      simp only [cost, Nat.add_zero] at hc
      simp [split, Nat.not_lt.mpr hc]
  | cons a front ih =>
    obtain ⟨hlt, htail⟩ := hbefore
    simp [split, hlt, ih htail (by simpa [cost, Nat.add_assoc] using hstop)]

/-- Starting with site `v`, run the successive start-cost cutoffs. Sites after a
halt receive empty lists. -/
def partition (probes : Call → ℕ) (H : ℕ) : ℕ → ℕ → ℕ → List Call → List (List Call)
  | _, 0, _, _ => []
  | v, sites + 1, start, xs =>
    let parts := split probes ((v + 1) * H) start xs
    parts.1 :: partition probes H (v + 1) sites (start + cost probes parts.1) parts.2

/-- The local cost checks on the successor chain. -/
def Valid (probes : Call → ℕ) (H : ℕ) : ℕ → ℕ → List (List Call) → Prop
  | _, _, [] => True
  | v, start, front :: blocks =>
    (front ≠ [] → v * H ≤ start) ∧
    StartsBefore probes ((v + 1) * H) start front ∧
    (blocks.flatten ≠ [] → (v + 1) * H ≤ start + cost probes front) ∧
    Valid probes H (v + 1) (start + cost probes front) blocks

@[simp] theorem length_partition (probes : Call → ℕ) (H v sites start : ℕ) (xs : List Call) :
    (partition probes H v sites start xs).length = sites := by
  induction sites generalizing v start xs with
  | zero => rfl
  | succ k ih => simp [partition, ih]

theorem partition_spec {probes : Call → ℕ} {H v sites start : ℕ} {xs : List Call}
    (hlower : xs ≠ [] → v * H ≤ start)
    (hcap : start + cost probes xs ≤ (v + sites) * H) :
    (partition probes H v sites start xs).flatten = xs ∧
      Valid probes H v start (partition probes H v sites start xs) := by
  induction sites generalizing v start xs with
  | zero =>
    have hempty : xs = [] := by
      by_contra hn
      have h := hlower hn
      have hp := (cost_eq_zero_iff probes xs).not.mpr hn
      simp only [Nat.add_zero] at hcap
      omega
    exact ⟨hempty.symm, trivial⟩
  | succ k ih =>
    let p := split probes ((v + 1) * H) start xs
    have hs : IsSplit probes ((v + 1) * H) start xs p.1 p.2 := split_spec ..
    have htotal : cost probes p.1 + cost probes p.2 = cost probes xs := by
      rw [← cost_append, hs.append_eq]
    obtain ⟨hflat, hvalid⟩ := ih (v := v + 1) (xs := p.2) hs.stopped (by
      rw [Nat.add_assoc, htotal]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcap)
    refine ⟨?_, ?_⟩
    · change p.1 ++ (partition probes H (v + 1) k _ p.2).flatten = xs
      rw [hflat, hs.append_eq]
    · refine ⟨fun h => hlower ?_, hs.before, ?_, hvalid⟩
      · rw [← hs.append_eq]
        exact fun he => h (List.append_eq_nil_iff.mp he).1
      · change (partition probes H (v + 1) k _ p.2).flatten ≠ [] → _
        rw [hflat]
        exact hs.stopped

theorem Valid.eq_partition {probes : Call → ℕ} {H v start : ℕ} {blocks : List (List Call)}
    (h : Valid probes H v start blocks) :
    partition probes H v blocks.length start blocks.flatten = blocks := by
  induction blocks generalizing v start with
  | nil => rfl
  | cons front blocks ih =>
    obtain ⟨_, hbefore, hstop, htail⟩ := h
    have hs : IsSplit probes ((v + 1) * H) start (front ++ blocks.flatten) front blocks.flatten :=
      ⟨rfl, hbefore, hstop⟩
    simp [partition, hs.eq_split, ih htail]

/-- There is exactly one contiguous grouping into the given number of sites
that recovers the original path and passes the local start/stop cost checks. -/
theorem existsUnique_partition (probes : Call → ℕ) (S H : ℕ) (xs : List Call)
    (hcap : cost probes xs ≤ S * H) :
    ∃! blocks : List (List Call), blocks.length = S ∧ blocks.flatten = xs ∧
      Valid probes H 0 0 blocks := by
  have hs := partition_spec (v := 0) (start := 0) (sites := S) (xs := xs)
    (fun _ => by simp) (by simpa using hcap)
  refine ⟨partition probes H 0 S 0 xs, ⟨length_partition .., hs⟩, ?_⟩
  rintro blocks ⟨hlen, hxs, hv⟩
  simpa [hlen, hxs] using hv.eq_partition.symm

/-- Inspect the start cost of a specified call after a prefix of its block. -/
theorem StartsBefore.start_lt {probes : Call → ℕ} {boundary start : ℕ}
    {front rest : List Call} {a : Call}
    (h : StartsBefore probes boundary start (front ++ a :: rest)) :
    start + cost probes front < boundary := by
  induction front generalizing start with
  | nil => simpa [cost] using h.1
  | cons b front ih =>
    simpa [cost, Nat.add_assoc] using ih h.2

/-- Every call in a valid site block has exactly the site number prescribed by
the floor of its starting cost divided by the bucket size. -/
theorem call_site {probes : Call → ℕ} {H v start : ℕ} {front rest : List Call} {a : Call}
    (hH : 0 < H) (hlower : v * H ≤ start)
    (hb : StartsBefore probes ((v + 1) * H) start (front ++ a :: rest)) :
    (start + cost probes front) / H = v := by
  have hlo : v ≤ (start + cost probes front) / H :=
    (Nat.le_div_iff_mul_le hH).mpr (Nat.le_trans hlower (Nat.le_add_right ..))
  have hhi : (start + cost probes front) / H < v + 1 :=
    (Nat.div_lt_iff_lt_mul hH).mpr hb.start_lt
  omega

/-- A permitted call can only stay in its bucket or advance one bucket. -/
theorem next_bucket {H start charge : ℕ} (hH : 0 < H) (hc : charge ≤ H) :
    (start + charge) / H = start / H ∨ (start + charge) / H = start / H + 1 := by
  have hl : start / H ≤ (start + charge) / H := Nat.div_le_div_right (Nat.le_add_right ..)
  have hb : start < (start / H + 1) * H :=
    (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self _)
  have hu : (start + charge) / H < (start / H + 1 + 1) := by
    apply (Nat.div_lt_iff_lt_mul hH).mpr
    rw [Nat.succ_mul]
    omega
  omega

theorem StartsBefore.finish_lt {probes : Call → ℕ} {boundary H start : ℕ} {xs : List Call}
    (hb : StartsBefore probes boundary start xs) (hne : xs ≠ [])
    (hc : ∀ a ∈ xs, 1 + probes a ≤ H) :
    start + cost probes xs < boundary + H := by
  induction xs generalizing start with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨hs, ht⟩ := hb
    have ha := hc a (by simp)
    by_cases he : xs = []
    · subst xs
      simp only [cost, Nat.add_zero]
      omega
    · simpa [cost, Nat.add_assoc] using ih ht he (fun b hm => hc b (by simp [hm]))

/-- The last call starts before the upper boundary and costs at most `H`. -/
theorem site_cost_lt {probes : Call → ℕ} {H v start : ℕ} {xs : List Call}
    (hH : 0 < H) (hlower : xs ≠ [] → v * H ≤ start)
    (hb : StartsBefore probes ((v + 1) * H) start xs)
    (hc : ∀ a ∈ xs, 1 + probes a ≤ H) :
    cost probes xs < 2 * H := by
  by_cases he : xs = []
  · simp [he, cost, hH]
  have hf := hb.finish_lt he hc
  have hl := hlower he
  rw [Nat.succ_mul] at hf
  omega

/-- One record is emitted per probe, independently of its kind and value. -/
def probeCount (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => probes a + probeCount probes xs

theorem cost_eq_length_add_probes (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = xs.length + probeCount probes xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cost, ih, List.length_cons, probeCount]; omega

/-- The one initialization record and all probe records fit in the site's block. -/
theorem records_fit {probes : Call → ℕ} {H : ℕ} {xs : List Call}
    (hcost : cost probes xs < 2 * H) :
    1 + probeCount probes xs ≤ 4 * H := by
  rw [cost_eq_length_add_probes] at hcost
  omega

theorem Valid.block_bounds {probes : Call → ℕ} {H v start : ℕ} {blocks : List (List Call)}
    (hH : 0 < H) (hv : Valid probes H v start blocks)
    (hc : ∀ a ∈ blocks.flatten, 1 + probes a ≤ H) :
    ∀ xs ∈ blocks, cost probes xs < 2 * H ∧ 1 + probeCount probes xs ≤ 4 * H := by
  induction blocks generalizing v start with
  | nil => simp
  | cons xs blocks ih =>
    obtain ⟨hl, hb, _, ht⟩ := hv
    intro ys hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have h := site_cost_lt hH hl hb (fun a ha => hc a (by simp [ha]))
      exact ⟨h, records_fit h⟩
    · exact ih ht (fun a ha => hc a (by simp [ha])) ys hm

/-- With both of the paper's caps, the canonical site grouping satisfies the
local cost and record capacity bounds simultaneously. -/
theorem partition_block_bounds {probes : Call → ℕ} {S H : ℕ} {xs : List Call}
    (hH : 0 < H) (hcap : cost probes xs ≤ S * H) (hc : ∀ a ∈ xs, 1 + probes a ≤ H) :
    ∀ ys ∈ partition probes H 0 S 0 xs,
      cost probes ys < 2 * H ∧ 1 + probeCount probes ys ≤ 4 * H := by
  obtain ⟨hflat, hv⟩ := partition_spec (v := 0) (start := 0) (sites := S)
    (xs := xs) (fun _ => by simp) (by simpa using hcap)
  exact hv.block_bounds hH (by rw [hflat]; exact hc)

/-- If the final call consumes the entire cap, its start still belongs to
the last site. This applies equally to an accepting final call. -/
theorem last_site_at_cap {S H start probes : ℕ}
    (hcall : 1 + probes ≤ H) (hcap : start + (1 + probes) = (S + 1) * H) :
    start / H = S := by
  have hH : 0 < H := by omega
  have hl : S ≤ start / H := (Nat.le_div_iff_mul_le hH).mpr (by
    rw [Nat.succ_mul] at hcap
    omega)
  have hu : start / H < S + 1 := (Nat.div_lt_iff_lt_mul hH).mpr (by omega)
  omega

/-- At the last available unit, starting a call is possible exactly when
there are no subsequent probes in it. -/
theorem final_unit_iff {cap start probes : ℕ} (h : start + 1 = cap) :
    start + (1 + probes) ≤ cap ↔ probes = 0 := by omega

/-- A running continuation at the cap cannot start even a probe-free call. -/
theorem next_call_exceeds_cap (cap probes : ℕ) : cap < cap + (1 + probes) := by omega

end RAMBuckets

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMExecution.lean
section

/-!
# Bounded executions of burst RAM calls

The genuine interpreter follows a supplied sequence of binary choices and
answers external reads from memory. A processor in Lemma 10.1 instead guesses
each answer. The two executions agree exactly when all reads in its local
transcript have their prescribed values. Binary choices are retained even when
their two continuations coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

/-- A width-`w` RAM word, represented by a natural number strictly below `2^w`. -/
abbrev Word (w : ℕ) := Fin (2 ^ w)
/-- External RAM storing a width-`w` word at each natural-number address. -/
abbrev Memory (w : ℕ) := ℕ → Word w

/-- A small step in a call. `finish none` accepts and `finish (some s)`
returns the persistent state for the next call. -/
inductive CallAction (w : ℕ) (C : Type*)
  | localStep (next : C)
  | branch (next : Bool → C)
  | read (address : Word w) (next : Word w → C)
  | write (address value : Word w) (next : C)
  | finish (result : Option (Word w))
  | reject

/-- A burst-RAM call program with a private configuration type, an initializer from the
persistent word and a one-step instruction function. -/
structure Program (w : ℕ) (C : Type*) where
  /-- Private state is recreated from the persistent word on every call. -/
  start : Word w → C
  /-- Select the next call action from the current private configuration. -/
  step : C → CallAction w C

/-- A recorded private tick, binary branch choice, external read or external write. Both kinds
of probe carry the address and word value. -/
inductive Event (w : ℕ)
  | tick
  | choice (bit : Bool)
  | read (address value : Word w)
  | write (address value : Word w)
  deriving DecidableEq

/-- A single call's ordered event trace and its optional persistent word for the next call. -/
structure Report (w : ℕ) where
  /-- Chronological sequence of private ticks, branch choices and external probes during the
  call. -/
  events : List (Event w)
  /-- Persistent word returned to start another call, or `none` when the machine accepts and
  stops. -/
  result : Option (Word w)
  deriving DecidableEq

variable {w : ℕ} {C : Type*}

/-- Add an earlier event to the front of a call report. -/
def Report.prepend (e : Event w) (r : Report w) : Report w := ⟨e :: r.events, r.result⟩

/-- Set the addressed external word to the supplied value and preserve all other addresses. -/
def writeMemory (m : Memory w) (a v : Word w) : Memory w :=
  fun i => if i = a.val then v else m i

/-- Apply one event to external memory, storing the supplied value on a write and preserving
memory for every other event. -/
def update (m : Memory w) : Event w → Memory w
  | .write a v => writeMemory m a v
  | _ => m

/-- External memory after applying the writes in a chronological list of events. -/
def after (m : Memory w) (events : List (Event w)) : Memory w := events.foldl update m

/-- Every reported read equals the external word at its address after all preceding writes in
the trace. -/
def Correct (m : Memory w) (events : List (Event w)) : Prop :=
  match events with
  | [] => True
  | .read a v :: es => v = m a.val ∧ Correct m es
  | e :: es => Correct (update m e) es

/-- Extract the binary branch outcomes in order from a call's event trace. -/
def choiceBits : List (Event w) → List Bool
  | [] => []
  | .choice b :: es => b :: choiceBits es
  | _ :: es => choiceBits es

/-- Native execution. Unused choice bits, a rejecting halt, and exhausted
instruction fuel all reject. The exact-use convention gives a unique encoding
of each branch path. -/
def execute (P : Program w C) : ℕ → C → Memory w → List Bool → Option (Report w)
  | 0, _, _, _ => none
  | f + 1, c, m, bits =>
    match P.step c with
    | .localStep c' => (execute P f c' m bits).map (Report.prepend .tick)
    | .branch next =>
      match bits with
      | [] => none
      | b :: bs => (execute P f (next b) m bs).map (Report.prepend (.choice b))
    | .read a next =>
      (execute P f (next (m a.val)) m bits).map (Report.prepend (.read a (m a.val)))
    | .write a v c' =>
      (execute P f c' (writeMemory m a v) bits).map (Report.prepend (.write a v))
    | .finish r => if bits = [] then some ⟨[], r⟩ else none
    | .reject => none

/-- Local call execution. Each external read guesses an arbitrary word. -/
inductive Guessed (P : Program w C) : ℕ → C → List (Event w) → Option (Word w) → Prop
  | done {f c r} (h : P.step c = .finish r) : Guessed P (f + 1) c [] r
  | step {f c c' es r} (h : P.step c = .localStep c') (tail : Guessed P f c' es r) :
      Guessed P (f + 1) c (.tick :: es) r
  | branch {f c next b es r} (h : P.step c = .branch next) (tail : Guessed P f (next b) es r) :
      Guessed P (f + 1) c (.choice b :: es) r
  | read {f c a next v es r} (h : P.step c = .read a next) (tail : Guessed P f (next v) es r) :
      Guessed P (f + 1) c (.read a v :: es) r
  | write {f c a v c' es r} (h : P.step c = .write a v c') (tail : Guessed P f c' es r) :
      Guessed P (f + 1) c (.write a v :: es) r

theorem Guessed.to_execute {P : Program w C} {f c es r} (h : Guessed P f c es r)
    {m : Memory w} (hm : Correct m es) :
    execute P f c m (choiceBits es) = some ⟨es, r⟩ := by
  induction h generalizing m with
  | done h => simp [execute, h, choiceBits]
  | step h _ ih =>
    simp only [execute, h, choiceBits, Option.map_eq_some_iff]
    exact ⟨_, ih hm, rfl⟩
  | branch h _ ih =>
    simp only [execute, h, choiceBits, Option.map_eq_some_iff]
    exact ⟨_, ih hm, rfl⟩
  | read h _ ih =>
    obtain ⟨rfl, hc⟩ := hm
    simp [execute, h, choiceBits, ih hc, Report.prepend]
  | write h _ ih =>
    simp only [execute, h, choiceBits, Option.map_eq_some_iff]
    exact ⟨_, ih hm, rfl⟩

theorem execute_spec {P : Program w C} {f c m bits} {r : Report w}
    (h : execute P f c m bits = some r) :
    Guessed P f c r.events r.result ∧ Correct m r.events ∧ choiceBits r.events = bits := by
  induction f generalizing c m bits r with
  | zero => simp [execute] at h
  | succ f ih =>
    cases hs : P.step c with
    | reject => simp [execute, hs] at h
    | finish result =>
      by_cases hb : bits = []
      · subst bits
        simp [execute, hs] at h
        subst r
        exact ⟨.done hs, trivial, rfl⟩
      · simp [execute, hs, hb] at h
    | localStep next =>
      simp only [execute, hs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hg, hm, hb⟩ := ih ht
      exact ⟨.step hs hg, hm, hb⟩
    | branch next =>
      cases bits with
      | nil => simp [execute, hs] at h
      | cons b bits =>
        simp only [execute, hs, Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        obtain ⟨hg, hm, hb⟩ := ih ht
        exact ⟨.branch hs hg, hm, congrArg (b :: ·) hb⟩
    | read a next =>
      simp only [execute, hs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hg, hm, hb⟩ := ih ht
      exact ⟨.read hs hg, ⟨rfl, hm⟩, hb⟩
    | write a v next =>
      simp only [execute, hs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hg, hm, hb⟩ := ih ht
      exact ⟨.write hs hg, hm, hb⟩

/-- Correct read guesses leave one transcript per path of binary choices. -/
theorem execute_iff {P : Program w C} {f c m bits} {r : Report w} :
    execute P f c m bits = some r ↔
      Guessed P f c r.events r.result ∧ Correct m r.events ∧ choiceBits r.events = bits := by
  refine ⟨execute_spec, ?_⟩
  rintro ⟨hg, hm, rfl⟩
  exact hg.to_execute hm

theorem Guessed.length_lt {P : Program w C} {f c es r} (h : Guessed P f c es r) :
    es.length < f := by
  induction h <;> simp_all

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMProgram.lean
section

/-!
# Elementary programs for the burst RAM

A fixed finite instruction table and finite public constants specify the private
word computation of a call in Lemma 10.1. Register operands and instruction
destinations are bounded indices into the fixed machine. Private and external
addresses are full words. Private memory and registers start at zero on each
call, while the persistent input is separately available to its instructions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

open VPVNP.BurstRAM

/-- Arithmetic uses reduction modulo the word modulus. Division and remainder
use Lean's natural-number conventions on a zero divisor. Shifts by at least
the word width have value zero. -/
inductive BinaryOp where
  | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
  deriving DecidableEq

variable {w p r k : ℕ}

/-- Evaluate a binary arithmetic or bitwise opcode on width-w words. Arithmetic results are
word-sized, and a shift by at least the word width yields zero. -/
def BinaryOp.eval : BinaryOp → Word w → Word w → Word w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => Fin.ofNat _ (x.val / y.val)
  | .mod, x, y => Fin.ofNat _ (x.val % y.val)
  | .bitAnd, x, y => Fin.ofNat _ (x.val &&& y.val)
  | .bitOr, x, y => Fin.ofNat _ (x.val ||| y.val)
  | .bitXor, x, y => Fin.ofNat _ (x.val ^^^ y.val)
  | .shiftLeft, x, y => if y.val < w then Fin.ofNat _ (x.val <<< y.val) else 0
  | .shiftRight, x, y => if y.val < w then Fin.ofNat _ (x.val >>> y.val) else 0

/-- Each instruction has constant arity. The conditional tests and branch
choices designate two program counters; every other continuing instruction
designates one. -/
inductive Instr (w p r k : ℕ) where
  | constant (dst : Fin r) (value : Word w) (next : Fin p)
  | publicWord (dst : Fin r) (index : Fin k) (next : Fin p)
  | stateWord (dst : Fin r) (next : Fin p)
  | copy (dst src : Fin r) (next : Fin p)
  | binary (op : BinaryOp) (dst lhs rhs : Fin r) (next : Fin p)
  | loadPrivate (dst addr : Fin r) (next : Fin p)
  | storePrivate (addr src : Fin r) (next : Fin p)
  | jumpEq (lhs rhs : Fin r) (yes no : Fin p)
  | jumpLt (lhs rhs : Fin r) (yes no : Fin p)
  | choose (yes no : Fin p)
  | readExternal (dst addr : Fin r) (next : Fin p)
  | writeExternal (addr src : Fin r) (next : Fin p)
  | returnState (src : Fin r)
  | accept
  | reject
  deriving DecidableEq

/-- Finite instruction table for a burst RAM call, with an entry counter and an indexed table
of public operand words. -/
structure Machine (w p r k : ℕ) where
  /-- Program counter at which every fresh call starts. -/
  entry : Fin p
  /-- Instruction fetched at each of the machine’s finite program counters. -/
  code : Fin p → Instr w p r k
  /-- Public operand words addressed by the machine’s public-word load instructions. -/
  publicData : Fin k → Word w

/-- Private RAM state within one call, consisting of its program counter, persistent input
word, registers, and addressable private memory. -/
structure Config (w p r : ℕ) where
  /-- Program counter used to fetch the next instruction. -/
  pc : Fin p
  /-- Incoming persistent state word available to state-word loads during the call. -/
  persistent : Word w
  /-- Private word stored in each of the call’s registers. -/
  reg : Fin r → Word w
  /-- Private word memory indexed by a word address and initialized to zero at call entry. -/
  privateMem : Word w → Word w

/-- Write a value to the destination register and advance to the given program counter. -/
def Config.put (c : Config w p r) (next : Fin p) (dst : Fin r) (v : Word w) : Config w p r :=
  { c with pc := next, reg := Function.update c.reg dst v }

/-- Write a word at a private-memory address and advance to the given program counter. -/
def Config.store (c : Config w p r) (next : Fin p) (addr v : Word w) : Config w p r :=
  { c with pc := next, privateMem := Function.update c.privateMem addr v }

/-- Interpret one instruction as a local step, binary choice, external memory probe, return of
a persistent word, accepting halt, or rejection. -/
def Instr.run (i : Instr w p r k) (pub : Fin k → Word w) (c : Config w p r) :
    CallAction w (Config w p r) :=
  match i with
  | .constant dst v next => .localStep (c.put next dst v)
  | .publicWord dst j next => .localStep (c.put next dst (pub j))
  | .stateWord dst next => .localStep (c.put next dst c.persistent)
  | .copy dst src next => .localStep (c.put next dst (c.reg src))
  | .binary op dst x y next => .localStep (c.put next dst (op.eval (c.reg x) (c.reg y)))
  | .loadPrivate dst addr next => .localStep (c.put next dst (c.privateMem (c.reg addr)))
  | .storePrivate addr src next => .localStep (c.store next (c.reg addr) (c.reg src))
  | .jumpEq x y yes no => .localStep {c with pc := if c.reg x = c.reg y then yes else no}
  | .jumpLt x y yes no => .localStep {c with pc := if c.reg x < c.reg y then yes else no}
  | .choose yes no => .branch fun b => {c with pc := if b then yes else no}
  | .readExternal dst addr next => .read (c.reg addr) fun v => c.put next dst v
  | .writeExternal addr src next => .write (c.reg addr) (c.reg src) {c with pc := next}
  | .returnState src => .finish (some (c.reg src))
  | .accept => .finish none
  | .reject => .reject

/-- Executable translation to the burst interpreter. Resetting the private
workspace is part of call entry in this machine model. -/
def Machine.program (M : Machine w p r k) : Program w (Config w p r) where
  start s := ⟨M.entry, s, fun _ => 0, fun _ => 0⟩
  step c := (M.code c.pc).run M.publicData c

theorem Machine.start_spec (M : Machine w p r k) (s : Word w) :
    (M.program.start s).pc = M.entry ∧ (M.program.start s).persistent = s ∧
      (∀ i, (M.program.start s).reg i = 0) ∧ (∀ a, (M.program.start s).privateMem a = 0) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- The value returned by an external read is available to every later
instruction, in particular to the address operand of another probe. -/
theorem Machine.step_read (M : Machine w p r k) (c : Config w p r)
    {dst addr : Fin r} {next : Fin p} (h : M.code c.pc = .readExternal dst addr next) :
    M.program.step c = .read (c.reg addr) (fun v => c.put next dst v) := by
  simp [Machine.program, h, Instr.run]

@[simp] theorem Config.put_same (c : Config w p r) (next : Fin p) (dst : Fin r) (v : Word w) :
    (c.put next dst v).reg dst = v := by simp [Config.put]

@[simp] theorem Config.store_same (c : Config w p r) (next : Fin p) (a v : Word w) :
    (c.store next a v).privateMem a = v := by simp [Config.store]

theorem Config.store_other (c : Config w p r) (next : Fin p) (a b v : Word w) (h : b ≠ a) :
    (c.store next a v).privateMem b = c.privateMem b := by
  simp [Config.store, Function.update_of_ne h]

/-- Two consecutive external reads can use the answer of the first as the
address of the second. This is the native execution rule on actual memory. -/
theorem Machine.execute_dependent_reads (M : Machine w p r k) (c : Config w p r)
    (mem : Memory w) (bits : List Bool) (fuel : ℕ) {dst addr dst' : Fin r} {next next' : Fin p}
    (h₁ : M.code c.pc = .readExternal dst addr next)
    (h₂ : M.code next = .readExternal dst' dst next') :
    let a := c.reg addr
    let v := mem a.val
    let u := mem v.val
    execute M.program (fuel + 2) c mem bits =
      ((execute M.program fuel ((c.put next dst v).put next' dst' u) mem bits).map
        (Report.prepend (.read v u))).map (Report.prepend (.read a v)) := by
  dsimp only
  have hs := M.step_read (c.put next dst (mem (c.reg addr).val)) h₂
  simp only [execute, M.step_read c h₁, hs, Config.put_same]

/-- A conservative word-operation accounting for a dispatch: instruction
fetch and program-counter update, operand reads, one arithmetic operation
or comparison, and a destination write. Read/write probe logging and guess
bits are counted separately. -/
def Instr.wordWork : Instr w p r k → ℕ
  | .constant .. | .stateWord .. => 3
  | .publicWord .. | .copy .. => 4
  | .binary .. => 6
  | .loadPrivate .. | .storePrivate .. | .jumpEq .. | .jumpLt .. => 5
  | .choose .. => 3
  | .readExternal .. | .writeExternal .. => 4
  | .returnState .. => 2
  | .accept | .reject => 1

theorem Instr.wordWork_le (i : Instr w p r k) : i.wordWork ≤ 6 := by
  cases i <;> simp [Instr.wordWork]

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMPrivateLog.lean
section

/-!
# Linear-scan private memory

A fresh call has an empty list of writes. Storing a word conses an address and
value, while loading scans from the head and defaults to zero. A write to a
previously used address therefore supersedes its older entries. Each scan
compares full words without ever iterating up to a supplied address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

/-- Change only the private continuations of an instruction, including both
binary continuations and every possible read answer. -/
def CallAction.mapState (f : C → D) : CallAction w C → CallAction w D
  | .localStep c => .localStep (f c)
  | .branch g => .branch (fun b => f (g b))
  | .read a g => .read a (fun v => f (g v))
  | .write a v c => .write a v (f c)
  | .finish r => .finish r
  | .reject => .reject

namespace PrivateRAM

variable {p r k : ℕ}

/-- A newest-first list of private address-value writes. Looking up the first matching address
recovers its latest word. -/
abbrev WriteLog (w : ℕ) := List (Word w × Word w)

/-- A scan returns the newest value and a charge for testing the list, reading
the address, comparing it, and either advancing or copying the value. -/
def WriteLog.scan : WriteLog w → Word w → Word w × ℕ
  | [], _ => (0, 1)
  | (key, v) :: rest, a =>
    if a = key then (v, 4)
    else let t := scan rest a; (t.1, 4 + t.2)

theorem WriteLog.scan_work_le (log : WriteLog w) (a : Word w) :
    (WriteLog.scan log a).2 ≤ 4 * (log.length + 1) := by
  induction log with
  | nil => simp [WriteLog.scan]
  | cons e log ih =>
    obtain ⟨key, v⟩ := e
    by_cases h : a = key <;> simp [WriteLog.scan, h] <;> omega

/-- The total memory function represented by the log. -/
def WriteLog.memory (log : WriteLog w) (a : Word w) : Word w := (WriteLog.scan log a).1

@[simp] theorem WriteLog.memory_nil : WriteLog.memory ([] : WriteLog w) = fun _ => 0 := rfl

theorem WriteLog.memory_cons (log : WriteLog w) (key v : Word w) :
    WriteLog.memory ((key, v) :: log) = Function.update (WriteLog.memory log) key v := by
  funext a
  by_cases h : a = key <;> simp [WriteLog.memory, WriteLog.scan, h, Function.update_of_ne]

/-- Private RAM configuration with its program counter, persistent word, registers and a
newest-first log of writes. -/
structure LogConfig (w p r : ℕ) where
  /-- Instruction address currently selected in the private machine's finite program table. -/
  pc : Fin p
  /-- Persistent word carried in the current private call configuration. -/
  persistent : Word w
  /-- Current contents of the private word registers. -/
  reg : Fin r → Word w
  /-- Newest-first list of private stores since the beginning of the call. -/
  writes : WriteLog w

/-- Interpret a logged configuration as an ordinary RAM configuration by evaluating its write
log as a private memory. -/
def LogConfig.denote (l : LogConfig w p r) : Config w p r :=
  ⟨l.pc, l.persistent, l.reg, WriteLog.memory l.writes⟩

/-- A store extends the log once. Every other opcode retains the current log. -/
def Instr.nextLog (i : Instr w p r k) (l : LogConfig w p r) : WriteLog w :=
  match i with
  | .storePrivate addr src _ => (l.reg addr, l.reg src) :: l.writes
  | _ => l.writes

theorem Instr.nextLog_length_le (i : Instr w p r k) (l : LogConfig w p r) :
    (i.nextLog l).length ≤ l.writes.length + 1 := by cases i <;> simp [Instr.nextLog]

/-- Use the instruction's register and control updates unchanged. In the
input configuration the private read operation is the linear scan, and in
every continuing output the writes are kept as a list. -/
def Instr.runLogged (i : Instr w p r k) (pub : Fin k → Word w) (l : LogConfig w p r) :
    CallAction w (LogConfig w p r) :=
  (i.run pub l.denote).mapState fun c => ⟨c.pc, c.persistent, c.reg, i.nextLog l⟩

/-- The logged dispatcher implements all of the direct-memory opcodes. -/
theorem Instr.runLogged_correct (i : Instr w p r k) (pub : Fin k → Word w) (l : LogConfig w p r) :
    (i.runLogged pub l).mapState LogConfig.denote = i.run pub l.denote := by
  cases i <;>
    simp [Instr.runLogged, Instr.run, CallAction.mapState, Instr.nextLog, LogConfig.denote,
      Config.put, Config.store, WriteLog.memory_cons]

/-- Resetting the private log is independent of the width of the address
space. Public data and the persistent state have the native interpretation. -/
def Machine.logProgram (M : Machine w p r k) : Program w (LogConfig w p r) where
  start s := ⟨M.entry, s, fun _ => 0, []⟩
  step l := (M.code l.pc).runLogged M.publicData l

theorem Machine.logProgram_start (M : Machine w p r k) (s : Word w) :
    (M.logProgram.start s).denote = M.program.start s := rfl

theorem Machine.logProgram_step (M : Machine w p r k) (l : LogConfig w p r) :
    (M.logProgram.step l).mapState LogConfig.denote = M.program.step l.denote :=
  (M.code l.pc).runLogged_correct M.publicData l

end PrivateRAM
end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMChain.lean
section

/-!
# Successive calls with reset private memory and persistent external memory

A path is specified by its list of actual binary choices in each call. The
native run computes reads and addresses itself. A local replay uses the
reported values. Read consistency over the concatenated event log identifies
the two descriptions of a path, including when branches yield identical states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

theorem correct_append (m : Memory w) (es fs : List (Event w)) :
    Correct m (es ++ fs) ↔ Correct m es ∧ Correct (after m es) fs := by
  induction es generalizing m with
  | nil => simp [Correct, after]
  | cons e es ih => cases e <;> simp [Correct, after, update, ih, and_assoc]

/-- Native execution of consecutive calls. Each entry supplies just the branch
choices of that call. After a halt a further call rejects. -/
def runSegment (P : Program w C) (fuel : ℕ) :
    Option (Word w) → Memory w → List (List Bool) → Option (List (Report w))
  | _, _, [] => some []
  | none, _, _ :: _ => none
  | some state, m, bs :: more =>
    match execute P fuel (P.start state) m bs with
    | none => none
    | some r => (runSegment P fuel r.result (after m r.events) more).map (r :: ·)

/-- The local processor validates the sequence of calls using their reported
read answers, propagating the returned persistent word. -/
def LocalSegment (P : Program w C) (fuel : ℕ) : Option (Word w) → List (Report w) → Prop
  | _, [] => True
  | none, _ :: _ => False
  | some state, r :: rest =>
    Guessed P fuel (P.start state) r.events r.result ∧ LocalSegment P fuel r.result rest

/-- The persistent state after a sequence of reports, given by the last report's result or the
incoming state for an empty sequence. -/
def endState : Option (Word w) → List (Report w) → Option (Word w)
  | s, [] => s
  | _, r :: rest => endState r.result rest

/-- Extract one list of actual binary branch choices from each call report, in call order. -/
def branchPaths (rs : List (Report w)) : List (List Bool) := rs.map (fun r => choiceBits r.events)

/-- Concatenate all calls' events in execution order for replay against external memory. -/
def eventLog (rs : List (Report w)) : List (Event w) := rs.flatMap Report.events

theorem endState_append (s : Option (Word w)) (rs ts : List (Report w)) :
    endState s (rs ++ ts) = endState (endState s rs) ts := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simpa [endState] using ih r.result

theorem localSegment_append (P : Program w C) (fuel : ℕ) (s : Option (Word w))
    (rs ts : List (Report w)) :
    LocalSegment P fuel s (rs ++ ts) ↔
      LocalSegment P fuel s rs ∧ LocalSegment P fuel (endState s rs) ts := by
  induction rs generalizing s with
  | nil => simp [LocalSegment, endState]
  | cons r rs ih => cases s <;> simp [LocalSegment, endState, ih, and_assoc]

theorem runSegment_iff (P : Program w C) (fuel : ℕ) (s : Option (Word w)) (m : Memory w)
    (bits : List (List Bool)) (rs : List (Report w)) :
    runSegment P fuel s m bits = some rs ↔
      LocalSegment P fuel s rs ∧ Correct m (eventLog rs) ∧ branchPaths rs = bits := by
  induction bits generalizing rs s m with
  | nil => cases rs <;> simp [runSegment, LocalSegment, eventLog, Correct, branchPaths]
  | cons bs bits ih =>
    cases s with
    | none =>
      cases rs <;> simp [runSegment, LocalSegment, branchPaths]
    | some s =>
      cases h : execute P fuel (P.start s) m bs with
      | none =>
        cases rs with
        | nil => simp [runSegment, h, branchPaths]
        | cons r rs =>
          simp only [runSegment, h, reduceCtorEq, LocalSegment,
            eventLog, List.flatMap_cons, correct_append, branchPaths, List.map_cons,
            List.cons.injEq, false_iff]
          rintro ⟨⟨hg, _⟩, ⟨hm, _⟩, hb, _⟩
          have hr := (execute_iff (r := r) (P := P) (c := P.start s)).mpr ⟨hg, hm, hb⟩
          rw [h] at hr
          contradiction
      | some t =>
        have ht := execute_spec h
        cases rs with
        | nil =>
          simp [runSegment, h, branchPaths, Option.map_eq_some_iff]
        | cons r rs =>
          simp only [runSegment, h, Option.map_eq_some_iff,
            List.cons.injEq, LocalSegment, eventLog,
            List.flatMap_cons, correct_append, branchPaths, List.map_cons]
          constructor
          · rintro ⟨l, hl, rfl, rfl⟩
            obtain ⟨hL, hM, hB⟩ := (ih _ _ _).mp hl
            exact ⟨⟨ht.1, hL⟩, ⟨ht.2.1, hM⟩, ht.2.2, hB⟩
          · rintro ⟨⟨hg, hL⟩, ⟨hm, hM⟩, hb, hB⟩
            have hr := (execute_iff (r := r) (P := P) (c := P.start s)).mpr ⟨hg, hm, hb⟩
            have he : t = r := Option.some.inj (h.symm.trans hr)
            subst r
            exact ⟨rs, (ih _ _ _).mpr ⟨hL, hM, hB⟩, rfl, rfl⟩

/-- Accepted native paths subject to a predicate on their computed reports.
This predicate will impose the exact global and per-call cost caps. -/
abbrev ActualPaths (P : Program w C) (fuel : ℕ) (initial : Word w) (m : Memory w)
    (withinCaps : List (Report w) → Prop) :=
  {bits : List (List Bool) // ∃ rs, runSegment P fuel (some initial) m bits = some rs ∧
    endState (some initial) rs = none ∧ withinCaps rs}

/-- Accepted local call reports, with correct reads over the whole memory
history. The sorted-record check is a local implementation of this last test. -/
abbrev VerifiedReports (P : Program w C) (fuel : ℕ) (initial : Word w) (m : Memory w)
    (withinCaps : List (Report w) → Prop) :=
  {rs : List (Report w) // LocalSegment P fuel (some initial) rs ∧
    Correct m (eventLog rs) ∧ endState (some initial) rs = none ∧ withinCaps rs}

private noncomputable def getReports {P : Program w C} {fuel initial m cap}
    (b : ActualPaths P fuel initial m cap) : VerifiedReports P fuel initial m cap :=
  ⟨b.property.choose, by
    obtain ⟨h, ha, hc⟩ := b.property.choose_spec
    obtain ⟨hl, hm, _⟩ := (runSegment_iff ..).mp h
    exact ⟨hl, hm, ha, hc⟩⟩

private def getChoices {P : Program w C} {fuel initial m cap}
    (r : VerifiedReports P fuel initial m cap) : ActualPaths P fuel initial m cap :=
  ⟨branchPaths r.val, r.val, (runSegment_iff ..).mpr ⟨r.property.1, r.property.2.1, rfl⟩,
    r.property.2.2⟩

/-- Parsimony before partitioning calls into sites. -/
noncomputable def reportEquiv (P : Program w C) (fuel : ℕ) (initial : Word w) (m : Memory w)
    (withinCaps : List (Report w) → Prop) :
    ActualPaths P fuel initial m withinCaps ≃ VerifiedReports P fuel initial m withinCaps where
  toFun := getReports
  invFun := getChoices
  left_inv b := Subtype.ext ((runSegment_iff ..).mp b.property.choose_spec.1).2.2
  right_inv r := by
    apply Subtype.ext
    have h := (runSegment_iff P fuel (some initial) m (branchPaths r.val) r.val).mpr
      ⟨r.property.1, r.property.2.1, rfl⟩
    exact Option.some.inj ((getChoices r).property.choose_spec.1.symm.trans h)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMUniform.lean
section

/-!
# A single burst instruction table at different word widths

The public parameters and the machine word width depend on the input length.
The instruction destinations, operand registers, and literal constants of a
fixed program do not. A table in the finite literal format can be instantiated
at every width. Increasing the width past the literal width preserves each
constant's natural value.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

variable {p r k v w : ℕ}

/-- Resize just the immediate constants of an instruction. No opcode, register,
public-data location, jump target, or branch order is changed. -/
def Instr.resize (w : ℕ) : Instr v p r k → Instr w p r k
  | .constant dst value next => .constant dst (Fin.ofNat _ value.val) next
  | .publicWord dst i next => .publicWord dst i next
  | .stateWord dst next => .stateWord dst next
  | .copy dst src next => .copy dst src next
  | .binary op dst x y next => .binary op dst x y next
  | .loadPrivate dst a next => .loadPrivate dst a next
  | .storePrivate a src next => .storePrivate a src next
  | .jumpEq x y yes no => .jumpEq x y yes no
  | .jumpLt x y yes no => .jumpLt x y yes no
  | .choose yes no => .choose yes no
  | .readExternal dst a next => .readExternal dst a next
  | .writeExternal a src next => .writeExternal a src next
  | .returnState src => .returnState src
  | .accept => .accept
  | .reject => .reject

theorem resize_literal (hv : v ≤ w) (a : Word v) :
    (Fin.ofNat (2^w) a.val).val = a.val :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hv))

/-- The finite, length-independent part of a call program. -/
structure Template (p r k : ℕ) where
  /-- Bit width in which the fixed instruction table stores its literal constants. -/
  literalWidth : ℕ
  /-- First instruction address of this table, shared by all word-width instantiations. -/
  entry : Fin p
  /-- Instruction stored at each bounded program counter, with constants encoded at the
  template's literal width. -/
  code : Fin p → Instr literalWidth p r k

/-- Resize the table's literal constants to the runtime word width and install the supplied
public operands. -/
def Template.instantiate (t : Template p r k) (w : ℕ) (pub : Fin k → Word w) : Machine w p r k where
  entry := t.entry
  code i := (t.code i).resize w
  publicData := pub

theorem Template.constant_value (t : Template p r k) (w : ℕ) (pub : Fin k → Word w)
    (i : Fin p) (dst : Fin r) (a : Word t.literalWidth) (next : Fin p)
    (h : t.code i = .constant dst a next) (hw : t.literalWidth ≤ w) :
    (t.instantiate w pub).code i = .constant dst
      ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hw)⟩ next := by
  simp [instantiate, h, Instr.resize, Fin.ext_iff, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hw))]

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedStackRAMCode.lean
section

/-!
# Straight-line word code for the preorder counter

Each operation emits one instruction of the finite burst machine. Guards jump to
the program's reject instruction. The same block may occupy any prescribed
sequence of program counters, so stack and counter operations can be inserted
between the loops which read nondeterministic grammar choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedStackRAM

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

/-- Operands of a straight-line instruction, with a two-bit literal format. -/
inductive Op (r k : ℕ) where
  | constant (dst : Fin r) (value : Word 2)
  | publicWord (dst : Fin r) (i : Fin k)
  | stateWord (dst : Fin r)
  | copy (dst src : Fin r)
  | binary (op : BinaryOp) (dst lhs rhs : Fin r)
  | read (dst addr : Fin r)
  | write (addr src : Fin r)
  | guardEq (lhs rhs : Fin r)
  | guardLt (lhs rhs : Fin r)

/-- Translate one line using the successor and rejecting program counters. -/
def Op.emit (next bad : Fin p) : Op r k → Instr 2 p r k
  | .constant dst v => .constant dst v next
  | .publicWord dst i => .publicWord dst i next
  | .stateWord dst => .stateWord dst next
  | .copy dst src => .copy dst src next
  | .binary op dst x y => .binary op dst x y next
  | .read dst a => .readExternal dst a next
  | .write a s => .writeExternal a s next
  | .guardEq x y => .jumpEq x y next bad
  | .guardLt x y => .jumpLt x y next bad

/-- Contents of the `r` private registers, each holding a width-`w` word. -/
abbrev Regs (w r : ℕ) := Fin r → Word w
/-- Continuation that takes the current register file and external memory and returns an
optional burst report. -/
abbrev Cont (w r : ℕ) := Regs w r → Memory w → Option (Report w)

/-- Register, external-memory and event semantics of one line. -/
def Op.effect (pub : Fin k → Word w) (state : Word w) (op : Op r k)
    (regs : Regs w r) (mem : Memory w) : Option (Event w × Regs w r × Memory w) :=
  match op with
  | .constant dst v => some (.tick, Function.update regs dst (Fin.ofNat _ v.val), mem)
  | .publicWord dst i => some (.tick, Function.update regs dst (pub i), mem)
  | .stateWord dst => some (.tick, Function.update regs dst state, mem)
  | .copy dst src => some (.tick, Function.update regs dst (regs src), mem)
  | .binary op dst x y => some (.tick, Function.update regs dst (op.eval (regs x) (regs y)), mem)
  | .read dst a =>
    let v := mem (regs a).val
    some (.read (regs a) v, Function.update regs dst v, mem)
  | .write a s => some (.write (regs a) (regs s), regs, writeMemory mem (regs a) (regs s))
  | .guardEq x y => if regs x = regs y then some (.tick, regs, mem) else none
  | .guardLt x y => if regs x < regs y then some (.tick, regs, mem) else none

/-- Execute one straight-line operation, pass the resulting registers and memory to the
continuation, and prepend its event to a successful report. -/
def Op.run (pub : Fin k → Word w) (state : Word w) (op : Op r k) (next : Cont w r) :
    Cont w r := fun regs mem ↦ (op.effect pub state regs mem).bind fun (e, rs, m) =>
      (next rs m).map (Report.prepend e)

/-- Execute the straight-line block in list order before invoking the continuation with its
final registers and memory. -/
def run (ops : List (Op r k)) (pub : Fin k → Word w) (state : Word w) (next : Cont w r) :
    Cont w r := ops.foldr (Op.run pub state) next

theorem run_append (a b : List (Op r k)) (pub : Fin k → Word w) (state : Word w) (next : Cont w r) :
    run (a ++ b) pub state next = run a pub state (run b pub state next) := by simp [run]

/-- Evaluate a whole block, retaining the post-state for a subsequent block. -/
def trace (pub : Fin k → Word w) (state : Word w) :
    List (Op r k) → Regs w r → Memory w → Option (List (Event w) × Regs w r × Memory w)
  | [], rs, m => some ([], rs, m)
  | op :: rest, rs, m => do
    let (e, rs, m) ← op.effect pub state rs m
    let (es, rs, m) ← trace pub state rest rs m
    return (e :: es, rs, m)

theorem run_eq_trace (ops : List (Op r k)) (pub : Fin k → Word w) (state : Word w)
    (next : Cont w r) (regs : Regs w r) (mem : Memory w) :
    run ops pub state next regs mem =
      (trace pub state ops regs mem).bind fun (es, rs, m) =>
        (next rs m).map fun t => ⟨es ++ t.events, t.result⟩ := by
  induction ops generalizing regs mem with
  | nil => simp [run, trace]
  | cons op ops ih =>
    change op.run pub state (run ops pub state next) regs mem = _
    cases he : op.effect pub state regs mem with
    | none => simp [Op.run, trace, he]
    | some a =>
      obtain ⟨e, rs, m⟩ := a
      cases ht : trace pub state ops rs m with
      | none => simp [Op.run, trace, he, ih rs m, ht]
      | some a =>
        obtain ⟨es, rs', m'⟩ := a
        cases hn : next rs' m' <;> simp [Op.run, trace, he, ih rs m, ht, hn, Report.prepend]

/-- Concatenation runs the two blocks with the actual intermediate registers and memory. -/
theorem trace_append (pub : Fin k → Word w) (state : Word w) (a b : List (Op r k))
    (regs : Regs w r) (mem : Memory w) :
    trace pub state (a ++ b) regs mem =
      (trace pub state a regs mem).bind fun (es, rs, m) =>
        (trace pub state b rs m).map fun (fs, rs', m') => (es ++ fs, rs', m') := by
  induction a generalizing regs mem with
  | nil => simp [trace]
  | cons op a ih =>
    cases he : op.effect pub state regs mem with
    | none => simp [trace, he]
    | some t =>
      obtain ⟨e, rs, m⟩ := t
      cases ht : trace pub state a rs m with
      | none => simp [trace, he, ih, ht]
      | some t =>
        obtain ⟨es, rs', m'⟩ := t
        cases hf : trace pub state b rs' m' <;> simp [trace, he, ih, ht, hf]

/-- Registers available to surrounding blocks when no line names them as its destination. -/
def Op.destination : Op r k → Option (Fin r)
  | .constant i _ | .publicWord i _ | .stateWord i | .copy i _
  | .binary _ i _ _ | .read i _ => some i
  | .write .. | .guardEq .. | .guardLt .. => none

theorem trace_preserves {pub : Fin k → Word w} {state : Word w} {ops : List (Op r k)}
    {regs rs : Regs w r} {mem m : Memory w} {es : List (Event w)} {i : Fin r}
    (hw : ∀ op ∈ ops, op.destination ≠ some i)
    (ht : trace pub state ops regs mem = some (es, rs, m)) : rs i = regs i := by
  induction ops generalizing regs mem es with
  | nil => simp [trace] at ht; rw [ht.2.1]
  | cons op ops ih =>
    cases he : op.effect pub state regs mem with
    | none => simp [trace, he] at ht
    | some t =>
      obtain ⟨e, r₁, m₁⟩ := t
      cases hs : trace pub state ops r₁ m₁ with
      | none => simp [trace, he, hs] at ht
      | some t =>
        obtain ⟨es', r₂, m₂⟩ := t
        simp [trace, he, hs] at ht
        obtain ⟨_, rfl, rfl⟩ := ht
        rw [ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) hs]
        have hd := hw op (List.mem_cons_self ..)
        cases op <;> simp [Op.effect, Op.destination] at he hd
        all_goals first
          | exact congrFun he.2.1.symm i
          | rw [← he.2.1]; exact Function.update_of_ne (Ne.symm hd) _ _
          | exact congrFun he.2.2.1.symm i

/-- Occurrence of a block inside a possibly larger, looping instruction table. -/
inductive Contains (M : Machine w p r k) (bad : Fin p) : Fin p → List (Op r k) → Fin p → Prop
  | nil (pc : Fin p) : Contains M bad pc [] pc
  | cons {pc next stop op ops}
      (head : M.code pc = (Op.emit next bad op).resize w)
      (tail : Contains M bad next ops stop) : Contains M bad pc (op :: ops) stop

private theorem execute_reject (M : Machine w p r k) (c : Config w p r) (mem : Memory w)
    (bits : List Bool) (f : ℕ) (hb : M.code c.pc = .reject) :
    execute M.program f c mem bits = none := by
  cases f <;> simp [execute, Machine.program, hb, Instr.run]

private theorem program_step (M : Machine w p r k) (c : Config w p r) :
    M.program.step c = (M.code c.pc).run M.publicData c := rfl

/-- Native execution consumes one instruction of fuel per line and agrees
with the block semantics on registers, external memory and every event. -/
theorem Contains.execute {M : Machine w p r k} {bad start stop : Fin p} {ops : List (Op r k)}
    (h : Contains M bad start ops stop) (hb : M.code bad = .reject)
    (state : Word w) (regs : Regs w r) (priv : Word w → Word w)
    (mem : Memory w) (bits : List Bool) (f : ℕ) :
    BurstRAM.execute M.program (f + ops.length) ⟨start, state, regs, priv⟩ mem bits =
      run ops M.publicData state
        (fun regs mem ↦ BurstRAM.execute M.program f ⟨stop, state, regs, priv⟩ mem bits) regs mem := by
  induction h generalizing regs mem with
  | nil => rfl
  | @cons pc next stop op ops hhead htail ih =>
    have hre : BurstRAM.execute M.program (f + ops.length) ⟨bad, state, regs, priv⟩ mem bits = none :=
      execute_reject _ _ _ _ _ hb
    cases op <;>
      simp only [List.length_cons, BurstRAM.execute, program_step, hhead,
        Op.emit, Instr.resize, Instr.run, Config.put, run, List.foldr_cons, Op.run, Op.effect, Option.bind_some]
    all_goals first | exact congrArg (fun z => Option.map _ z) (ih _ _) | split <;> simp_all [run]

/-- Compile a whole block into a fixed table with a return and a reject instruction. -/
def template (ops : List (Op r k)) (result : Fin r) : Template (ops.length + 2) r k where
  literalWidth := 2
  entry := ⟨0, by omega⟩
  code i := if hi : i.val < ops.length then
      (ops[i.val]).emit ⟨i.val + 1, by omega⟩ ⟨ops.length + 1, by omega⟩
    else if i.val = ops.length then .returnState result else .reject

private theorem contains_indexed (M : Machine w p r k) (bad : Fin p) (ops : List (Op r k))
    (pc : Fin (ops.length+1) → Fin p)
    (hc : ∀ i : Fin ops.length, M.code (pc i.castSucc) =
      (Op.emit (pc i.succ) bad ops[i.val]).resize w) :
    Contains M bad (pc 0) ops (pc (Fin.last ops.length)) := by
  induction ops with
  | nil => exact .nil _
  | cons o ops ih =>
    apply Contains.cons (next := pc (⟨0, by simp⟩ : Fin (o :: ops).length).succ) (hc ⟨0, by simp⟩)
    exact ih (fun i => pc i.succ) (fun i => hc i.succ)

/-- The compiler places the complete block before its two terminal instructions. -/
theorem template_contains (ops : List (Op r k)) (result : Fin r) (pub : Fin k → Word w) :
    Contains ((template ops result).instantiate w pub) ⟨ops.length + 1, by omega⟩
      ⟨0, by omega⟩ ops ⟨ops.length, by omega⟩ := by
  apply contains_indexed _ _ ops (fun i => ⟨i.val, by have := i.isLt; omega⟩)
  intro i
  simp [template, Template.instantiate, i.isLt]

/-- Start at the entry of the actual opcode table. Registers may be supplied
by a preceding part of the same call. A standalone call supplies all zeros. -/
theorem execute_template (ops : List (Op r k)) (result : Fin r) (pub : Fin k → Word w)
    (state : Word w) (regs : Regs w r) (priv : Word w → Word w) (mem : Memory w) :
    let M := (template ops result).instantiate w pub
    BurstRAM.execute M.program (1 + ops.length) ⟨M.entry, state, regs, priv⟩ mem [] =
      run ops pub state (fun rs _ => some ⟨[], some (rs result)⟩) regs mem := by
  let M := (template ops result).instantiate w pub
  have hb : M.code ⟨ops.length + 1, by omega⟩ = .reject := by
    simp [M, template, Template.instantiate, Instr.resize, show ¬ops.length+1 < ops.length by omega]
  have he := (template_contains ops result pub).execute hb state regs priv mem [] 1
  have hret : M.code ⟨ops.length, by omega⟩ = .returnState result := by
    simp [M, template, Template.instantiate, Instr.resize]
  change _ = run ops M.publicData state _ regs mem
  apply he.trans
  congr 1
  funext rs m
  change BurstRAM.execute M.program 1 ⟨_, state, rs, priv⟩ m [] = _
  simp [BurstRAM.execute, program_step, hret, Instr.run]

end PrimedStackRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortNetwork.lean
section

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

private theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

/-- Equality of blocks can be checked separately on each half. -/
theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

section Map

variable {β : Type*} [LinearOrder β]

omit [LinearOrder α] [LinearOrder β] in
private theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl

/-- Thresholding commutes with every comparator, and hence with a full merge. -/
theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]

/-- A monotone map can be pushed from the output to the input of the network. -/
theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl

end Map

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeCeilLogCost.lean
section

/-!
# Cost of computing the ceiling binary logarithm on a unary tape

Each round pairs the remaining marks, keeps a mark for an unpaired last one,
outputs `B` marks, and transfers the shortened tally for the next round.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

theorem clog_step {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
  simpa using Nat.clog_of_two_le (by decide : 1 < 2) hn

/-- Count the unary scan, pair emission, fixed output and return transfer. -/
def roundCost (B n : ℕ) : ℕ := n + 3 * ((n + 1) / 2) + B + 3

/-- The stopping tests take one instruction on an empty tally and two on a singleton. -/
def cost (B n : ℕ) : ℕ :=
  if _h : 2 ≤ n then roundCost B n + cost B ((n + 1) / 2) else n + 1
termination_by n
decreasing_by omega

@[simp] theorem cost_zero (B : ℕ) : cost B 0 = 1 := by rw [cost, dite_eq_right (by decide)]

@[simp] theorem cost_one (B : ℕ) : cost B 1 = 2 := by rw [cost, dite_eq_right (by decide)]

theorem cost_step (B : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    cost B n = roundCost B n + cost B ((n + 1) / 2) := by
  rw [cost, dite_eq_left hn]

/-- For fixed output width the total instruction count is linear in the initial tally. -/
theorem cost_le (B n : ℕ) : cost B n ≤ (B + 32) * (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hhalf : (n + 1) / 2 < n := by omega
      have hB : B * ((n + 1) / 2 + 1) + B ≤ B * (n + 1) := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left B (by omega)
      rw [cost_step B hn]
      calc
        _ ≤ roundCost B n + (B + 32) * ((n + 1) / 2 + 1) :=
          Nat.add_le_add_left (ih _ hhalf) _
        _ ≤ (B + 32) * (n + 1) := by simp only [roundCost, Nat.add_mul]; omega
    · rw [cost, dite_eq_right hn]
      exact Nat.le_mul_of_pos_left _ (by omega)

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI

end

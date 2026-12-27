-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Order.WithBot
import Mathlib.Data.List.OfFn
import OAI.Computability.VPVNP.RAMTapeCeilLogCost
import OAI.Computability.VPVNP.RAMSortPulse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

-- OAI/Computability/VPVNP/RAMMemory.lean
section

/-!
# Memory checks in the distributed RAM transcript

In Lemma 10.1, the guessed values of external reads are checked using only the
previous record in address-sorted order. Initialization records are writes.
The chronological semantics below leaves memory unchanged on a read, and
checks the guessed value against the actual current memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

/-- Memory transcript operation, distinguished as a header initialization, an external read or
an external write. -/
inductive Kind where
  | init | read | write
  deriving DecidableEq

/-- Nonempty five-word records. Padding is represented by `none`. -/
structure Record (Word : Type*) where
  /-- Operation that produced this record, used to give header initialization priority over
  later probes. -/
  kind : Kind
  /-- External address to which this initialization or probe refers. -/
  address : ℕ
  /-- Word installed by an initialization or write, or the value claimed by a read. -/
  value : Word
  /-- Cumulative cost at the start of the issuing call. Initialization records use their own
  address in this timestamp field. -/
  startCost : ℕ
  /-- Probe index within its issuing call, used with the start cost to order probes
  chronologically. -/
  ordinal : ℕ
  deriving DecidableEq

variable {Word : Type*}

/-- Initialization precedes every probe. Probes are ordered by the starting
cost of their call and their ordinal within that call. -/
def Record.timestamp (r : Record Word) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (if r.kind = .init then 0 else 1, toLex (r.startCost, r.ordinal))

/-- The order of events in the RAM computation. -/
def Chronological (records : List (Record Word)) : Prop :=
  records.Pairwise fun x y => x.timestamp < y.timestamp

/-- Strict order of the nonempty keys in the sorted probe array. -/
def AddressSorted (records : List (Record Word)) : Prop :=
  records.Pairwise fun x y => x.address < y.address ∨
    x.address = y.address ∧ x.timestamp < y.timestamp

/-- Execute one probe. A read does not modify memory. -/
def afterRecord (mem : ℕ → Word) (r : Record Word) : ℕ → Word :=
  fun a => if r.kind = .read then mem a else Function.update mem r.address r.value a

/-- Correctness of the claimed read values under ordinary sequential RAM
execution from the given memory. Writes may overwrite any previous value. -/
def ReadsCorrect (mem : ℕ → Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = mem r.address) ∧
      ReadsCorrect (afterRecord mem r) rs

variable [Zero Word]

/-- Previous value if the previous record addresses this cell, and zero
otherwise. This needs only the predecessor site's last record at a block edge. -/
def previousValue (previous : Option (Record Word)) (address : ℕ) : Word :=
  match previous with
  | none => 0
  | some r => if r.address = address then r.value else 0

/-- The local predecessor test on all reads of one block. -/
def PredecessorCheck (previous : Option (Record Word)) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = previousValue previous r.address) ∧
      PredecessorCheck (some r) rs

private def atAddress (a : ℕ) (records : List (Record Word)) :=
  records.filter fun r => r.address == a

private def cellCheck (v : Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = v) ∧
      cellCheck (if r.kind = .read then v else r.value) rs

omit [Zero Word] in
private theorem readsCorrect_iff_cells (mem : ℕ → Word) (records : List (Record Word)) :
    ReadsCorrect mem records ↔ ∀ a, cellCheck (mem a) (atAddress a records) := by
  induction records generalizing mem with
  | nil => simp [ReadsCorrect, atAddress, cellCheck]
  | cons r rs ih =>
    rw [ReadsCorrect, ih]
    have hsame : afterRecord mem r r.address =
        if r.kind = .read then mem r.address else r.value := by
      split <;> simp_all [afterRecord]
    have hother (a : ℕ) (ha : r.address ≠ a) : afterRecord mem r a = mem a := by
      simp [afterRecord, Function.update_of_ne ha.symm]
    constructor
    · rintro ⟨hread, htail⟩ a
      by_cases ha : r.address = a
      · subst a
        simpa [atAddress, cellCheck, hsame] using And.intro hread (htail r.address)
      · simpa [atAddress, ha, hother a ha] using htail a
    · intro hall
      have h := hall r.address
      simp [atAddress, cellCheck] at h
      refine ⟨h.1, fun a => ?_⟩
      by_cases ha : r.address = a
      · subst a
        simpa [hsame, atAddress] using h.2
      · simpa [atAddress, ha, hother a ha] using hall a

omit [Zero Word] in
/-- Sorting groups each address while preserving its complete probe history,
including intermediate reads. Strict timestamps prevent tie ambiguities. -/
private theorem address_histories_eq {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (hc : Chronological chron) (hs : AddressSorted sorted) (a : ℕ) :
    atAddress a chron = atAddress a sorted := by
  let p := fun (r : Record Word) => r.address == a
  have hchron := hc.filter p
  have hsorted := hs.filter p
  have htime : (sorted.filter p).Pairwise fun x y => x.timestamp < y.timestamp := by
    apply hsorted.imp_of_mem
    intro x y hx hy hxy
    have hxa : x.address = a := by simpa [p] using (List.mem_filter.mp hx).2
    have hya : y.address = a := by simpa [p] using (List.mem_filter.mp hy).2
    simpa [hxa, hya] using hxy
  exact (hp.filter p).eq_of_pairwise (fun _ _ _ _ hxy hyx => (lt_asymm hxy hyx).elim)
    hchron htime

private theorem predecessorCheck_iff_sorted {previous : Option (Record Word)}
    {mem : ℕ → Word} {sorted : List (Record Word)} (hs : AddressSorted sorted)
    (hp : ∀ p ∈ previous, ∀ r ∈ sorted, p.address ≤ r.address)
    (hm : ∀ r ∈ sorted, mem r.address = previousValue previous r.address) :
    PredecessorCheck previous sorted ↔ ReadsCorrect mem sorted := by
  induction sorted generalizing previous mem with
  | nil => simp [PredecessorCheck, ReadsCorrect]
  | cons r rs ih =>
    obtain ⟨hr, htail⟩ := List.pairwise_cons.mp hs
    have hle (s : Record Word) (hsr : s ∈ rs) : r.address ≤ s.address :=
      (hr s hsr).elim le_of_lt (fun h => h.1.le)
    rw [PredecessorCheck, ReadsCorrect, hm r (List.mem_cons_self ..)]
    apply and_congr_right
    intro hread
    apply ih htail
    · simpa using hle
    · intro s hsr
      by_cases heq : r.address = s.address
      · rw [← heq]
        simp only [previousValue, afterRecord]
        by_cases hk : r.kind = .read
        · simpa [hk, hm r (List.mem_cons_self ..)] using (hread hk).symm
        · simp [hk]
      · have hzero : previousValue previous s.address = 0 := by
          cases previous with
          | none => rfl
          | some p =>
            have hpr := hp p (by simp) r (List.mem_cons_self ..)
            have hps : p.address ≠ s.address :=
              (lt_of_le_of_lt hpr (lt_of_le_of_ne (hle s hsr) heq)).ne
            simp [previousValue, hps]
        simp [afterRecord, Function.update_of_ne (Ne.symm heq), previousValue, heq,
          (hm s (List.mem_cons_of_mem _ hsr)).trans hzero]

/-- The neighboring-record tests on the actual sorted permutation accept
exactly the chronological histories whose read answers are correct. -/
theorem predecessorCheck_iff_readsCorrect {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (hc : Chronological chron) (hs : AddressSorted sorted) :
    PredecessorCheck none sorted ↔ ReadsCorrect (fun _ => 0) chron := by
  rw [predecessorCheck_iff_sorted (mem := fun _ => 0) hs (by simp) (by simp [previousValue])]
  rw [readsCorrect_iff_cells, readsCorrect_iff_cells]
  exact forall_congr' fun a => by rw [address_histories_eq hp hc hs a]

/-- Successor messages suffice for blockwise checking, including the case
of an empty block. -/
theorem predecessorCheck_append (previous : Option (Record Word)) (xs ys : List (Record Word)) :
    PredecessorCheck previous (xs ++ ys) ↔
      PredecessorCheck previous xs ∧ PredecessorCheck (xs.getLast?.or previous) ys := by
  induction xs generalizing previous with
  | nil => simp [PredecessorCheck]
  | cons r rs ih =>
    rw [List.cons_append, PredecessorCheck, PredecessorCheck, ih]
    cases rs <;> simp [and_assoc, List.getLast?_cons]

/-- The initialization writes specified by the headers at addresses below S. -/
def initRecord (header : ℕ → Word) (a : ℕ) : Record Word := ⟨.init, a, header a, a, 0⟩

/-- Header initialization writes for the consecutive addresses from zero through `S - 1`,
listed in address order. -/
def initialRecords (S : ℕ) (header : ℕ → Word) : List (Record Word) :=
  (List.range S).map (initRecord header)

/-- External memory with the supplied header words below `S` and zero at every higher address. -/
def initialMemory (S : ℕ) (header : ℕ → Word) (a : ℕ) : Word :=
  if a < S then header a else 0

/-- Processing the synthetic initialization writes installs exactly the header
memory, retaining zero on all other addresses. -/
theorem readsCorrect_initialRecords_append (S : ℕ) (header : ℕ → Word)
    (probes : List (Record Word)) :
    ReadsCorrect (fun _ => 0) (initialRecords S header ++ probes) ↔
      ReadsCorrect (initialMemory S header) probes := by
  induction S generalizing probes with
  | zero =>
    have hz : initialMemory 0 header = fun _ => 0 := by funext a; simp [initialMemory]
    simp [initialRecords, hz]
  | succ S ih =>
    have hlist : initialRecords (S + 1) header = initialRecords S header ++ [initRecord header S] := by
      simp [initialRecords, List.range_succ]
    rw [hlist, List.append_assoc, List.singleton_append, ih, ReadsCorrect]
    have hmem : afterRecord (initialMemory S header) (initRecord header S) =
        initialMemory (S + 1) header := by
      funext a
      by_cases h : a = S
      · subst a
        simp [afterRecord, initRecord, initialMemory]
      · have hequiv : a < S + 1 ↔ a < S := by omega
        simp [afterRecord, initRecord, Function.update_of_ne h, initialMemory, hequiv]
    rw [hmem]
    simp [initRecord]

omit [Zero Word] in
theorem chronological_initialRecords_append {S : ℕ} {header : ℕ → Word}
    {probes : List (Record Word)} (ht : Chronological probes)
    (hprobe : ∀ r ∈ probes, r.kind ≠ .init) :
    Chronological (initialRecords S header ++ probes) := by
  apply List.pairwise_append.mpr
  refine ⟨?_, ht, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp fun h => by
      simp [initRecord, Record.timestamp, Prod.Lex.toLex_lt_toLex, h]
  · intro r hr s hs
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    simp [initRecord, Record.timestamp, Prod.Lex.toLex_lt_toLex, hprobe s hs]

/-- The nonempty key has four components: address, initialization priority,
starting cost, and ordinal. A padding record is larger than every such key. -/
def paddedKey : Option (Record Word) → WithTop (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))))
  | none => ⊤
  | some r => ↑(toLex (r.address, r.timestamp))

omit [Zero Word] in
theorem addressSorted_of_padded_sort {chron : List (Record Word)}
    {sorted : List (Option (Record Word))} (hp : chron.Perm (sorted.filterMap id))
    (hc : Chronological chron) (hs : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) :
    AddressSorted (sorted.filterMap id) := by
  have hle : (sorted.filterMap id).Pairwise fun x y =>
      x.address < y.address ∨ x.address = y.address ∧ x.timestamp ≤ y.timestamp := by
    apply hs.filterMap id
    intro x y h s hx t hy
    change x = some s at hx
    change y = some t at hy
    subst x
    subst y
    simpa [paddedKey, Prod.Lex.toLex_le_toLex] using h
  have hn : (chron.map Record.timestamp).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (hc.imp fun h => h.ne))
  have hn' := (hp.map Record.timestamp).nodup_iff.mp hn
  have hne := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hn')
  exact (hle.and hne).imp fun ⟨hord, hd⟩ => hord.imp_right fun ⟨ha, ht⟩ =>
    ⟨ha, lt_of_le_of_ne ht hd⟩

/-- Validation after sorting and removing padding agrees with executing the
probes against the specified headers. The premises on the sort are its usual
permutation and non-strict ordering postconditions. -/
theorem padded_predecessorCheck_iff {S : ℕ} {header : ℕ → Word}
    {probes : List (Record Word)} {raw sorted : List (Option (Record Word))}
    (hrecords : (initialRecords S header ++ probes).Perm (raw.filterMap id))
    (hperm : raw.Perm sorted) (hsorted : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y)
    (ht : Chronological probes) (hprobe : ∀ r ∈ probes, r.kind ≠ .init) :
    PredecessorCheck none (sorted.filterMap id) ↔ ReadsCorrect (initialMemory S header) probes := by
  have hp := hrecords.trans (hperm.filterMap id)
  have hc := chronological_initialRecords_append (S := S) (header := header) ht hprobe
  exact (predecessorCheck_iff_readsCorrect hp hc (addressSorted_of_padded_sort hp hc hsorted)).trans
    (readsCorrect_initialRecords_append S header probes)

/-- The site validator scans its physical slots, including empties. Its
incoming predecessor field is the final physical slot of the preceding site. -/
def PaddedCheck (previous : Option (Record Word)) : List (Option (Record Word)) → Prop
  | [] => True
  | none :: rs => PaddedCheck none rs
  | some r :: rs => (r.kind = .read → r.value = previousValue previous r.address) ∧
      PaddedCheck (some r) rs

theorem paddedCheck_append (previous : Option (Record Word))
    (xs ys : List (Option (Record Word))) :
    PaddedCheck previous (xs ++ ys) ↔
      PaddedCheck previous xs ∧ PaddedCheck (xs.getLast?.getD previous) ys := by
  induction xs generalizing previous with
  | nil => simp [PaddedCheck]
  | cons r rs ih =>
    cases r with
    | none =>
      rw [List.cons_append, PaddedCheck, PaddedCheck, ih]
      simp [List.getLast?_cons]
    | some r =>
      rw [List.cons_append, PaddedCheck, PaddedCheck, ih]
      simp [List.getLast?_cons, and_assoc]

/-- In a sorted array a padding record cannot interrupt an address history. -/
theorem paddedCheck_iff_filter {sorted : List (Option (Record Word))}
    (hs : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) (previous : Option (Record Word)) :
    PaddedCheck previous sorted ↔ PredecessorCheck previous (sorted.filterMap id) := by
  induction sorted generalizing previous with
  | nil => simp [PaddedCheck, PredecessorCheck]
  | cons r rs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    cases r with
    | none =>
      have hempty : rs.filterMap id = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hx
        change r = some x at he
        subst r
        simpa [paddedKey] using hh _ hr
      rw [PaddedCheck, ih ht none, List.filterMap_cons_none (by rfl), hempty]
      rfl
    | some r => simp [PaddedCheck, PredecessorCheck, ih ht]

/-- Physical site checks, with actual empty slots, recover precisely the
valid RAM reads starting from the headers. -/
theorem paddedCheck_iff_readsCorrect {S : ℕ} {header : ℕ → Word}
    {probes : List (Record Word)} {raw sorted : List (Option (Record Word))}
    (hrecords : (initialRecords S header ++ probes).Perm (raw.filterMap id))
    (hperm : raw.Perm sorted) (hsorted : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y)
    (ht : Chronological probes) (hprobe : ∀ r ∈ probes, r.kind ≠ .init) :
    PaddedCheck none sorted ↔ ReadsCorrect (initialMemory S header) probes :=
  (paddedCheck_iff_filter hsorted none).trans
    (padded_predecessorCheck_iff hrecords hperm hsorted ht hprobe)

end RAMMemory

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMBoundary.lean
section

/-!
# Last-record fields in the distributed RAM transcript

In Lemma 10.1 each interior successor link carries the final physical slot of its
source's sorted block. The receiving validator uses this slot as the predecessor
of its first record. Flattening the blocks gives precisely the same read checks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open RAMMemory

variable {S B : ℕ} {Word : Type*}

/-- Each interior successor edge has one shared last-record field. -/
abbrev Sends (S : ℕ) (Word : Type*) := Fin (S - 1) → Option (Record Word)

/-- Physical slots in site-major order. -/
def flat (blocks : Fin S → Fin B → Option (Record Word)) : List (Option (Record Word)) :=
  (List.ofFn fun v ↦ List.ofFn (blocks v)).flatten

/-- Last slot of a nonempty block, including its padding if present. -/
def lastSlot (hB : 0 < B) (block : Fin B → Option (Record Word)) : Option (Record Word) :=
  block ⟨B - 1, by omega⟩

/-- The fields prescribed by the final sorted blocks. -/
def actual (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word)) : Sends S Word :=
  fun i ↦ lastSlot hB (blocks ⟨i.val, by have := i.isLt; omega⟩)

/-- The physical send at the final site is clamped. -/
def outgoing (sent : Sends S Word) (v : Fin S) : Option (Record Word) :=
  if h : v.val + 1 < S then sent ⟨v.val, by omega⟩ else none

private def receiveFrom (initial : Option (Record Word)) (sent : Sends S Word) :
    Fin S → Option (Record Word)
  | ⟨0, _⟩ => initial
  | ⟨i + 1, _⟩ => sent ⟨i, by omega⟩

/-- An incoming field is the preceding site's shared send. The first receive
has the clamped value, so a read with no preceding write must return zero. -/
def receive (sent : Sends S Word) (v : Fin S) : Option (Record Word) :=
  receiveFrom none sent v

@[simp] theorem receive_first (sent : Sends (S + 1) Word) : receive sent 0 = none := rfl

@[simp] theorem outgoing_last (sent : Sends (S + 1) Word) :
    outgoing sent (Fin.last S) = none := by simp [outgoing]

theorem receive_succ (sent : Sends (S + 1) Word) (v : Fin S) :
    receive sent v.succ = outgoing sent v.castSucc := by
  simp only [outgoing, Fin.val_castSucc, Nat.add_lt_add_iff_right, v.isLt, dite_true]
  rfl

/-- At a singleton site both endpoint fields are clamped and there are no interior sends. -/
theorem singleton_clamps (sent : Sends 1 Word) :
    outgoing sent 0 = none ∧ receive sent 0 = none := ⟨rfl, rfl⟩

variable [Zero Word]

/-- The validator checks each read using its incoming field and, when a successor
exists, checks its outgoing field against its own final physical slot. -/
def checkAt (hB : 0 < B) (sent : Sends S Word) (v : Fin S)
    (block : Fin B → Option (Record Word)) : Prop :=
  PaddedCheck (receive sent v) (List.ofFn block) ∧
    (v.val + 1 < S → outgoing sent v = lastSlot hB block)

/-- Apply the one-site validator to the corresponding block of the sorted array. -/
def checks (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (sent : Sends S Word) (v : Fin S) : Prop := checkAt hB sent v (blocks v)

omit [Zero Word] in
private theorem block_last (hB : 0 < B) (block : Fin B → Option (Record Word)) :
    (List.ofFn block).getLast? = some (lastSlot hB block) := by
  have hne : List.ofFn block ≠ [] := mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)
  rw [List.getLast?_eq_some_getLast hne, List.getLast_ofFn]
  rfl

private theorem paddedCheck_flat_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (previous : Option (Record Word)) :
    PaddedCheck previous (flat blocks) ↔
      ∀ v, PaddedCheck (receiveFrom previous (actual hB blocks) v) (List.ofFn (blocks v)) := by
  induction S generalizing previous with
  | zero => simp [flat, PaddedCheck]
  | succ S ih =>
    let rest := fun v : Fin S ↦ blocks v.succ
    have hflat : flat blocks = List.ofFn (blocks 0) ++ flat rest := by
      unfold flat
      rw [List.ofFn_succ, List.flatten_cons]
    rw [hflat, paddedCheck_append, block_last hB, Option.getD_some, ih rest, Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
    have hreceive : receiveFrom (lastSlot hB (blocks 0)) (actual hB rest) v =
        receiveFrom previous (actual hB blocks) v.succ := by
      rcases v with ⟨i, hi⟩
      cases i <;> rfl
    rw [hreceive]

/-- The outgoing checks force the complete assignment of interior fields.
The remaining site checks are equivalent to one scan of the physical array. -/
theorem checks_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (sent : Sends S Word) :
    (∀ v, checks hB blocks sent v) ↔ PaddedCheck none (flat blocks) ∧ sent = actual hB blocks := by
  constructor
  · intro hv
    have he : sent = actual hB blocks := by
      funext i
      have hi : i.val + 1 < S := by have := i.isLt; omega
      let v : Fin S := ⟨i.val, by omega⟩
      simpa only [v, outgoing, hi, dite_eq_left, actual] using (hv v).2 hi
    subst sent
    exact ⟨(paddedCheck_flat_iff hB blocks none).mpr (fun v ↦ (hv v).1), rfl⟩
  · rintro ⟨hp, rfl⟩ v
    refine ⟨(paddedCheck_flat_iff hB blocks none).mp hp v, fun hv ↦ ?_⟩
    simp [outgoing, hv, actual]

/-- Exactly one shared last-record assignment passes all the local checks
when the flattened physical array passes its global predecessor check. -/
theorem existsUnique_checks_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word)) :
    (∃! sent : Sends S Word, ∀ v, checks hB blocks sent v) ↔ PaddedCheck none (flat blocks) := by
  constructor
  · rintro ⟨sent, h, _⟩
    exact ((checks_iff hB blocks sent).mp h).1
  · intro h
    exact ⟨actual hB blocks, (checks_iff ..).mpr ⟨h, rfl⟩,
      fun sent hs ↦ ((checks_iff ..).mp hs).2⟩

end RAMBoundary

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMRecordOrder.lean
section

/-!
# Deterministic comparison of complete RAM record slots

The sorting network moves a whole five-word record at each comparison.
The address and timestamp decide the primary order. When keys tie, the
kind and value distinguish the remaining payload using fields already in
the record. The unique empty slot sorts after every nonempty one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

variable {Word : Type*}

/-- Tie-breaking rank of an initialization, read, or write in the sort order, numbered zero,
one, and two respectively. -/
def Kind.code : Kind → ℕ
  | .init => 0
  | .read => 1
  | .write => 2

private theorem kind_code_injective : Function.Injective Kind.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [Kind.code]

/-- Physical record with the network's deterministic total order. -/
structure OrderedSlot (Word : Type*) where
  /-- Optional memory record at a sorting wire, with the empty option representing a padding
  slot. -/
  record : Option (Record Word)

/-- Lexicographic sorting key for an occupied slot, using address and timestamp followed by
kind rank and value. Padding sorts above every record. -/
def OrderedSlot.code (s : OrderedSlot Word) :
    WithTop (Lex (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))) × Lex (ℕ × Word))) :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.timestamp), toLex (Kind.code r.kind, r.value)))

private theorem slot_code_injective : Function.Injective (@OrderedSlot.code Word) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases a with
  | none =>
    cases b <;> simp_all [OrderedSlot.code]
  | some r =>
    cases b with
    | none => simp [OrderedSlot.code] at h
    | some s =>
      simp [OrderedSlot.code, Record.timestamp] at h
      obtain ⟨⟨ha, _, hc, hj⟩, hk, hv⟩ := h
      have he := kind_code_injective hk
      cases r
      cases s
      simp_all

instance [LinearOrder Word] : LinearOrder (OrderedSlot Word) :=
  LinearOrder.lift' OrderedSlot.code slot_code_injective

/-- Every ascending comparator output is ascending in the paper's primary
key even when a tie required consulting the remaining fields. -/
theorem paddedKey_mono [LinearOrder Word] : Monotone (fun s : OrderedSlot Word => paddedKey s.record) := by
  rintro ⟨a⟩ ⟨b⟩ h
  change OrderedSlot.code ⟨a⟩ ≤ OrderedSlot.code ⟨b⟩ at h
  cases a with
  | none =>
    cases b <;> simp_all [OrderedSlot.code, paddedKey]
  | some r =>
    cases b with
    | none => simp [paddedKey]
    | some s =>
      simp only [OrderedSlot.code, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex] at h
      simpa [paddedKey] using h.elim le_of_lt (fun e => e.1.le)

end RAMMemory

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMRecords.lean
section

/-!
# Chronological probe records of a burst RAM execution

In Lemma 10.1 each external read or write emits a five-word record, carrying
its call's starting cost and its ordinal among the probes of that call.
Internal steps and binary choices produce no records. These timestamps are
strictly increasing, and the record-level memory checks recover the read
semantics of the original events.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- The number of external word probes made by the events. -/
def countProbes : List (Event w) → ℕ
  | [] => 0
  | .read _ _ :: es | .write _ _ :: es => 1 + countProbes es
  | _ :: es => countProbes es

/-- Number of external read and write events in this call report. -/
def Report.probes (r : Report w) : ℕ := countProbes r.events

/-- Probe ordinals start at zero and advance only at external reads and writes. -/
def eventRecords (start : ℕ) : ℕ → List (Event w) → List (Record (Word w))
  | _, [] => []
  | j, .read a v :: es => ⟨.read, a.val, v, start, j⟩ :: eventRecords start (j + 1) es
  | j, .write a v :: es => ⟨.write, a.val, v, start, j⟩ :: eventRecords start (j + 1) es
  | j, _ :: es => eventRecords start j es

/-- All non-initialization records emitted by the sequence of calls. -/
def probeRecords : ℕ → List (Report w) → List (Record (Word w))
  | _, [] => []
  | start, r :: rs => eventRecords start 0 r.events ++
    probeRecords (start + (1 + r.probes)) rs

theorem length_eventRecords (start j : ℕ) (es : List (Event w)) :
    (eventRecords start j es).length = countProbes es := by
  induction es generalizing j with
  | nil => rfl
  | cons e es ih => cases e <;> simp [eventRecords, countProbes, ih, Nat.add_comm]

theorem length_probeRecords (start : ℕ) (rs : List (Report w)) :
    (probeRecords start rs).length = RAMBuckets.probeCount Report.probes rs := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    simp [probeRecords, RAMBuckets.probeCount, length_eventRecords, ih, Report.probes]

theorem probeRecords_append (start : ℕ) (rs ts : List (Report w)) :
    probeRecords start (rs ++ ts) = probeRecords start rs ++
      probeRecords (start + RAMBuckets.cost Report.probes rs) ts := by
  induction rs generalizing start with
  | nil => simp [probeRecords, RAMBuckets.cost]
  | cons r rs ih => simp [probeRecords, RAMBuckets.cost, ih, List.append_assoc, Nat.add_assoc]

theorem mem_eventRecords {start j : ℕ} {es : List (Event w)} {r : Record (Word w)}
    (h : r ∈ eventRecords start j es) :
    r.kind ≠ .init ∧ r.startCost = start ∧ j ≤ r.ordinal := by
  induction es generalizing j with
  | nil => simp [eventRecords] at h
  | cons e es ih =>
    cases e with
    | tick | choice => exact ih h
    | read a v | write a v =>
      rcases List.mem_cons.mp h with rfl | ht
      · simp
      · obtain ⟨hk, hc, hj⟩ := ih ht
        exact ⟨hk, hc, by omega⟩

theorem mem_probeRecords {start : ℕ} {rs : List (Report w)} {r : Record (Word w)}
    (h : r ∈ probeRecords start rs) :
    r.kind ≠ .init ∧ start ≤ r.startCost := by
  induction rs generalizing start with
  | nil => simp [probeRecords] at h
  | cons s rs ih =>
    rcases List.mem_append.mp h with hs | ht
    · obtain ⟨hk, he, _⟩ := mem_eventRecords hs
      exact ⟨hk, he.ge⟩
    · obtain ⟨hk, hle⟩ := ih ht
      exact ⟨hk, by omega⟩

theorem chronological_eventRecords (start j : ℕ) (es : List (Event w)) :
    Chronological (eventRecords start j es) := by
  induction es generalizing j with
  | nil => exact List.Pairwise.nil
  | cons e es ih =>
    cases e with
    | tick | choice => exact ih j
    | read a v | write a v =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih (j + 1)⟩
      intro r hr
      obtain ⟨hk, hc, hj⟩ := mem_eventRecords hr
      simpa [Record.timestamp, Prod.Lex.toLex_lt_toLex, hk, hc] using (show j < r.ordinal from hj)

theorem chronological_probeRecords (start : ℕ) (rs : List (Report w)) :
    Chronological (probeRecords start rs) := by
  induction rs generalizing start with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    apply List.pairwise_append.mpr
    refine ⟨chronological_eventRecords .., ih _, ?_⟩
    intro a ha b hb
    obtain ⟨hka, hca, _⟩ := mem_eventRecords ha
    obtain ⟨hkb, hcb⟩ := mem_probeRecords hb
    have hlt : a.startCost < b.startCost := by omega
    simp [Record.timestamp, Prod.Lex.toLex_lt_toLex, hka, hkb, hlt]

private theorem eventRecords_reads_append (start j : ℕ) (es tail : List (Event w))
    (records : List (Record (Word w))) (m : Memory w)
    (h : ∀ m, ReadsCorrect m records ↔ Correct m tail) :
    ReadsCorrect m (eventRecords start j es ++ records) ↔ Correct m (es ++ tail) := by
  induction es generalizing m j with
  | nil => exact h m
  | cons e es ih =>
    cases e with
    | tick | choice => exact ih j m
    | read a v =>
      have hu : afterRecord m ⟨.read, a.val, v, start, j⟩ = m := by
        funext i
        simp [afterRecord]
      simp [eventRecords, ReadsCorrect, Correct, hu, ih]
    | write a v =>
      have hu : afterRecord m ⟨.write, a.val, v, start, j⟩ = writeMemory m a v := by
        funext i
        simp [afterRecord, writeMemory, Function.update_apply]
      simp [eventRecords, ReadsCorrect, Correct, update, hu, ih]

/-- Checking all read records chronologically is equivalent to checking the
actual events, starting from any prescribed external memory. -/
theorem readsCorrect_probeRecords (start : ℕ) (rs : List (Report w)) (m : Memory w) :
    ReadsCorrect m (probeRecords start rs) ↔ Correct m (rs.map Report.events).flatten := by
  induction rs generalizing m start with
  | nil => rfl
  | cons r rs ih => exact eventRecords_reads_append _ _ _ _ _ _ (ih _)

/-- The sorted-record check in Lemma 10.1 tests precisely the read answers of
the original call reports, including the first read at an initialized address. -/
theorem padded_read_check {S : ℕ} {header : ℕ → Word w} {rs : List (Report w)}
    {raw sorted : List (Option (Record (Word w)))}
    (hrecords : (initialRecords S header ++ probeRecords 0 rs).Perm (raw.filterMap id))
    (hperm : raw.Perm sorted) (hsorted : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) :
    PredecessorCheck none (sorted.filterMap id) ↔
      Correct (initialMemory S header) (rs.map Report.events).flatten :=
  (padded_predecessorCheck_iff hrecords hperm hsorted (chronological_probeRecords ..)
    fun _ hr => (mem_probeRecords hr).1).trans (readsCorrect_probeRecords ..)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMRecordBlocks.lean
section

/-!
# Padded record blocks for the RAM transcript

Each site in Lemma 10.1 contributes one initialization record, the probes of the
calls whose starting costs belong to that site, and enough empty slots to fill
a block of size `4H`. Filtering the physical array to its occupied slots gives
exactly the initialization and probe records, up to permutation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- Fill the slots in a single site. The cost of its first call is supplied
by the predecessor, so probe timestamps are global across sites. -/
def siteRecordBlock (header : ℕ → Word w) (H site start : ℕ) (rs : List (Report w)) :
    List (Option (Record (Word w))) :=
  let records := initRecord header site :: probeRecords start rs
  records.map some ++ List.replicate (4 * H - records.length) none

theorem siteRecordBlock_occupied (header : ℕ → Word w) (H site start : ℕ)
    (rs : List (Report w)) :
    (siteRecordBlock header H site start rs).filterMap id =
      initRecord header site :: probeRecords start rs := by
  simp [siteRecordBlock, List.filterMap_map]

theorem length_siteRecordBlock (header : ℕ → Word w) (H site start : ℕ) (rs : List (Report w))
    (hfit : 1 + RAMBuckets.probeCount Report.probes rs ≤ 4 * H) :
    (siteRecordBlock header H site start rs).length = 4 * H := by
  simp only [siteRecordBlock, List.length_append, List.length_map, List.length_cons,
    List.length_replicate, length_probeRecords]
  omega

/-- Encode consecutive sites starting at `site`, maintaining the actual
cumulative cost across the entire chain, including the sites after halt. -/
def recordBlocks (header : ℕ → Word w) (H : ℕ) :
    ℕ → ℕ → List (List (Report w)) → List (List (Option (Record (Word w))))
  | _, _, [] => []
  | site, start, front :: rest =>
    siteRecordBlock header H site start front ::
      recordBlocks header H (site + 1) (start + RAMBuckets.cost Report.probes front) rest

theorem length_recordBlocks (header : ℕ → Word w) (H site start : ℕ)
    (blocks : List (List (Report w))) :
    (recordBlocks header H site start blocks).length = blocks.length := by
  induction blocks generalizing site start with
  | nil => rfl
  | cons front rest ih => simp [recordBlocks, ih]

theorem recordBlocks_width (header : ℕ → Word w) (H site start : ℕ)
    (blocks : List (List (Report w)))
    (hfit : ∀ rs ∈ blocks, 1 + RAMBuckets.probeCount Report.probes rs ≤ 4 * H) :
    ∀ block ∈ recordBlocks header H site start blocks, block.length = 4 * H := by
  induction blocks generalizing site start with
  | nil => simp [recordBlocks]
  | cons front rest ih =>
    intro block hblock
    rcases List.mem_cons.mp hblock with rfl | hmem
    · exact length_siteRecordBlock header H site start front (hfit front (List.mem_cons_self ..))
    · exact ih _ _ (fun rs hrs => hfit rs (List.mem_cons_of_mem _ hrs)) block hmem

/-- The cost supplied to a site's encoder is the sum of the charges at
all preceding sites. Empty buckets contribute no charge. -/
theorem getElem_recordBlocks (header : ℕ → Word w) (H site start : ℕ)
    (blocks : List (List (Report w))) (i : ℕ) (hi : i < blocks.length) :
    (recordBlocks header H site start blocks)[i]'(by simpa [length_recordBlocks] using hi) =
      siteRecordBlock header H (site + i)
        (start + RAMBuckets.cost Report.probes (blocks.take i).flatten) blocks[i] := by
  induction blocks generalizing site start i with
  | nil => simp at hi
  | cons front rest ih =>
    cases i with
    | zero => simp [recordBlocks, RAMBuckets.cost]
    | succ i =>
      have hrest : i < rest.length := by simpa using hi
      simpa [recordBlocks, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (site + 1) (start + RAMBuckets.cost Report.probes front) i hrest

/-- Gather the initialization records in address order and the probes in time
order. Their interleaving within the physical array preserves their multiset. -/
theorem recordBlocks_perm (header : ℕ → Word w) (H site start : ℕ)
    (blocks : List (List (Report w))) :
    ((List.range' site blocks.length).map (initRecord header) ++
      probeRecords start blocks.flatten).Perm
      ((recordBlocks header H site start blocks).flatten.filterMap id) := by
  induction blocks generalizing site start with
  | nil => simp [recordBlocks, probeRecords]
  | cons front rest ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.flatten_cons,
      probeRecords_append, List.cons_append, recordBlocks, List.filterMap_append,
      siteRecordBlock_occupied]
    apply List.Perm.cons
    exact (List.perm_append_comm_assoc _ _ _).trans ((ih _ _).append_left _)

/-- The input blocks for the global sort, obtained from the unique grouping
by starting costs. Even sites with no calls contribute their header record. -/
def canonicalRecordBlocks (header : ℕ → Word w) (S H : ℕ) (rs : List (Report w)) :
    List (List (Option (Record (Word w)))) :=
  recordBlocks header H 0 0 (RAMBuckets.partition Report.probes H 0 S 0 rs)

theorem length_canonicalRecordBlocks (header : ℕ → Word w) (S H : ℕ) (rs : List (Report w)) :
    (canonicalRecordBlocks header S H rs).length = S := by
  simp [canonicalRecordBlocks, length_recordBlocks]

/-- Read the physical row at site `v` directly from its canonical bucket,
using the total cost of the preceding buckets as its start. -/
theorem getElem_canonicalRecordBlocks (header : ℕ → Word w) (S H : ℕ)
    (rs : List (Report w)) (v : Fin S) :
    let buckets := RAMBuckets.partition Report.probes H 0 S 0 rs
    (canonicalRecordBlocks header S H rs)[v.val]'(by simp [length_canonicalRecordBlocks]) = siteRecordBlock header H v.val
      (RAMBuckets.cost Report.probes (buckets.take v.val).flatten)
      (buckets[v.val]'(by simp [buckets])) := by
  simpa [canonicalRecordBlocks] using
    getElem_recordBlocks header H 0 0 (RAMBuckets.partition Report.probes H 0 S 0 rs)
      v.val (by simp)

theorem canonicalRecordBlocks_width (header : ℕ → Word w) {S H : ℕ} {rs : List (Report w)}
    (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ H) :
    ∀ block ∈ canonicalRecordBlocks header S H rs, block.length = 4 * H :=
  recordBlocks_width header H 0 0 _ fun ys hys =>
    (RAMBuckets.partition_block_bounds hH hcap hc ys hys).2

theorem length_flatten_canonicalRecordBlocks (header : ℕ → Word w) {S H : ℕ} {rs : List (Report w)}
    (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ H) :
    (canonicalRecordBlocks header S H rs).flatten.length = S * (4 * H) := by
  let blocks := canonicalRecordBlocks header S H rs
  have hlen : blocks.map List.length = List.replicate blocks.length (4 * H) :=
    List.map_eq_replicate_iff.mpr (canonicalRecordBlocks_width header hH hcap hc)
  change blocks.flatten.length = S * (4 * H)
  rw [List.length_flatten, hlen, List.sum_replicate_nat, length_canonicalRecordBlocks]

theorem canonicalRecordBlocks_perm (header : ℕ → Word w) {S H : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ S * H) :
    (initialRecords S header ++ probeRecords 0 rs).Perm
      ((canonicalRecordBlocks header S H rs).flatten.filterMap id) := by
  have h := RAMBuckets.partition_spec (v := 0) (start := 0) (sites := S)
    (xs := rs) (fun _ => by simp) (by simpa using hcap)
  simpa only [canonicalRecordBlocks, RAMBuckets.length_partition, h.1, initialRecords,
    List.range_eq_range'] using
      recordBlocks_perm header H 0 0 (RAMBuckets.partition Report.probes H 0 S 0 rs)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMWordBounds.lean
section

/-!
# Word bounds for burst RAM records

The address of a probe is already a word. Its starting cost and ordinal are
bounded by the total cost of the calls, including the one unit charged per
call. Initialization at site `a` uses `a` for both address and timestamp.
These bounds hold throughout every permutation of the padded input blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- All three natural-valued fields of an occupied record fit in words. -/
def RecordFitsWord (r : Record (Word w)) : Prop :=
  r.address < 2 ^ w ∧ r.startCost < 2 ^ w ∧ r.ordinal < 2 ^ w

theorem eventRecords_bounds {start j : ℕ} {es : List (Event w)} {r : Record (Word w)}
    (hr : r ∈ eventRecords start j es) :
    r.address < 2 ^ w ∧ r.ordinal < j + countProbes es := by
  induction es generalizing j with
  | nil => simp [eventRecords] at hr
  | cons e es ih =>
    cases e with
    | tick | choice => exact ih hr
    | read a v | write a v =>
      rcases List.mem_cons.mp hr with rfl | ht
      · exact ⟨a.isLt, by change j < j + (1 + countProbes es); omega⟩
      · simpa only [countProbes, Nat.add_assoc] using ih ht

/-- The start and ordinal of a chronological probe are jointly bounded by the
ending cost. This estimate holds even for the final call at the budget cap. -/
theorem probeRecords_bounds {start : ℕ} {rs : List (Report w)} {r : Record (Word w)}
    (hr : r ∈ probeRecords start rs) :
    r.address < 2 ^ w ∧ r.startCost + r.ordinal < start + RAMBuckets.cost Report.probes rs := by
  induction rs generalizing start with
  | nil => simp [probeRecords] at hr
  | cons s rs ih =>
    rcases List.mem_append.mp hr with hs | ht
    · obtain ⟨ha, hj⟩ := eventRecords_bounds hs
      have he := (mem_eventRecords hs).2.1
      refine ⟨ha, ?_⟩
      simp only [RAMBuckets.cost, Report.probes, he]
      omega
    · simpa only [RAMBuckets.cost, Nat.add_assoc] using ih ht

theorem probeRecords_fitsWord {start : ℕ} {rs : List (Report w)} {r : Record (Word w)}
    (hcost : start + RAMBuckets.cost Report.probes rs ≤ 2 ^ w)
    (hr : r ∈ probeRecords start rs) : RecordFitsWord r := by
  obtain ⟨ha, ht⟩ := probeRecords_bounds hr
  exact ⟨ha, by omega, by omega⟩

theorem initialRecords_fitsWord (header : ℕ → Word w) {S : ℕ} {r : Record (Word w)}
    (hS : S ≤ 2 ^ w) (hr : r ∈ initialRecords S header) : RecordFitsWord r := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  have h := (List.mem_range.mp ha).trans_le hS
  exact ⟨h, h, Nat.two_pow_pos w⟩

theorem canonicalRecordBlocks_fitsWord (header : ℕ → Word w) {S H : ℕ} {rs : List (Report w)}
    {r : Record (Word w)} (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H)
    (hword : S * H < 2 ^ w) (hr : some r ∈ (canonicalRecordBlocks header S H rs).flatten) :
    RecordFitsWord r := by
  have hp := canonicalRecordBlocks_perm header hcap
  have hm := hp.mem_iff.mpr (List.mem_filterMap.mpr ⟨_, hr, rfl⟩)
  rcases List.mem_append.mp hm with hi | ht
  · exact initialRecords_fitsWord header ((Nat.le_mul_of_pos_right S hH).trans hword.le) hi
  · exact probeRecords_fitsWord (by simpa only [Nat.zero_add] using hcap.trans hword.le) ht

/-- Every occupied slot still fits in words after any sorting-network permutation. -/
theorem perm_canonicalRecordBlocks_fitsWord (header : ℕ → Word w) {S H : ℕ}
    {rs : List (Report w)} {out : List (Option (Record (Word w)))} {r : Record (Word w)}
    (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H) (hword : S * H < 2 ^ w)
    (hp : (canonicalRecordBlocks header S H rs).flatten.Perm out) (hr : some r ∈ out) :
    RecordFitsWord r :=
  canonicalRecordBlocks_fitsWord header hH hcap hword (hp.mem_iff.mpr hr)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSerialization.lean
section

/-!
# Binary messages of the RAM transcript

Lemma 10.1 sends an eight-word successor message and a block of `4H`
five-word records at each cross-site sorting layer. Each word occupies exactly
`w` bits in little-endian order. The parsers below decode fixed-size fields and
check the input against the canonical encoding. This rejects unknown tags,
nonzero padding, and nonzero state fields for halted calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

/-- Least significant bit first. -/
def wordBits (w : ℕ) : Word w ≃ (Fin w → Bool) :=
  finFunctionFinEquiv.symm.trans ((Equiv.refl _).arrowCongr finTwoEquiv)

/-- Concatenate `k` fixed-width words in their given order. -/
def arrayBits (k w : ℕ) : (Fin k → Word w) ≃ (Fin (k * w) → Bool) :=
  (((Equiv.refl _).arrowCongr (wordBits w)).trans (Equiv.curry _ _ _).symm).trans
    (finProdFinEquiv.arrowCongr (Equiv.refl _))

variable {w k : ℕ}

theorem arrayBits_at (a : Fin k → Word w) (i : Fin k) (j : Fin w) :
    arrayBits k w a (finProdFinEquiv (i, j)) = wordBits w (a i) j := by
  simp [arrayBits, Equiv.curry]

theorem wordBits_zero (j : Fin w) : wordBits w 0 j = false := by
  change (finFunctionFinEquiv.symm (0 : Word w) j == 1) = false
  have hz : finFunctionFinEquiv.symm (0 : Word w) j = 0 := by
    apply Fin.ext
    simp [finFunctionFinEquiv_symm_apply_val]
  simp [hz]

/-- Natural-valued records from the trace, with their word range enforced
for all three counter/address fields. -/
structure WordRecord (w : ℕ) where
  /-- Whether this serialized record describes initialization, an external read, or an external
  write. -/
  kind : Kind
  /-- External word address of the recorded initialization or probe. -/
  address : Word w
  /-- Word initialized, returned by a read, or supplied to a write. -/
  value : Word w
  /-- Word-sized start-cost field used with the ordinal to order probes from the same address. -/
  startCost : Word w
  /-- Word-sized ordinal giving a probe’s position among the external accesses in its call. -/
  ordinal : Word w
  deriving DecidableEq

/-- Widen the address, start cost, and ordinal to natural numbers to obtain the memory record
used by the ordering and read checks. -/
def WordRecord.record (r : WordRecord w) : Record (Word w) :=
  ⟨r.kind, r.address.val, r.value, r.startCost.val, r.ordinal.val⟩

/-- Convert a memory record to word fields using bounds on its address, start cost, and
ordinal. -/
def WordRecord.ofRecord (r : Record (Word w))
    (h : RecordFitsWord r) : WordRecord w :=
  ⟨r.kind, ⟨r.address, h.1⟩, r.value, ⟨r.startCost, h.2.1⟩, ⟨r.ordinal, h.2.2⟩⟩

@[simp] theorem WordRecord.ofRecord_record (r : Record (Word w)) (h) :
    (WordRecord.ofRecord r h).record = r := rfl

theorem WordRecord.record_injective : Function.Injective (WordRecord.record (w := w)) := by
  rintro ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, ⟨_, _⟩⟩ h
  cases h
  rfl

/-- A fixed-length word format with a left inverse. On arbitrary bit strings the
public decoder checks that re-encoding reproduces every bit. -/
structure Format (w k : ℕ) (α : Type*) where
  /-- The fixed array of width-w words that canonically represents a message. -/
  words : α → Fin k → Word w
  /-- Recover a candidate message from a fixed word array, with exact recovery on arrays
  produced by the encoder. -/
  parse : (Fin k → Word w) → α
  parse_words : ∀ a, parse (words a) = a

variable {α : Type*}

/-- Concatenate the message’s word fields in order, with each field written least significant
bit first. -/
def Format.encode (f : Format w k α) (a : α) : Fin (k * w) → Bool := arrayBits k w (f.words a)

/-- Parse the input bits as a word array and accept the resulting message exactly when
re-encoding it reproduces the input. -/
def Format.decode (f : Format w k α) (b : Fin (k * w) → Bool) : Option α :=
  let x := f.parse ((arrayBits k w).symm b)
  if f.encode x = b then some x else none

theorem Format.decode_iff (f : Format w k α) (b : Fin (k * w) → Bool) (x : α) :
    f.decode b = some x ↔ b = f.encode x := by
  constructor
  · simp only [Format.decode]
    split
    · rename_i h
      intro he
      cases he
      exact h.symm
    · simp
  · rintro rfl
    simp [Format.decode, Format.encode, f.parse_words]

theorem Format.encode_injective (f : Format w k α) : Function.Injective f.encode := by
  intro x y h
  exact Option.some.inj (((f.decode_iff _ x).2 rfl).symm.trans ((f.decode_iff _ y).2 h))

/-- The valid binary patterns are in bijection with the typed messages. -/
def Format.canonicalEquiv (f : Format w k α) : α ≃ {b // (f.decode b).isSome} where
  toFun a := ⟨f.encode a, by rw [(f.decode_iff _ a).2 rfl]; rfl⟩
  invFun b := (f.decode b.val).get b.property
  left_inv a := by
    apply Option.some.inj
    exact (Option.some_get _).trans ((f.decode_iff _ a).2 rfl)
  right_inv b := Subtype.ext ((f.decode_iff _ _).mp (Option.some_get _).symm).symm

private def kindTag : Kind → Fin 4
  | .init => 1
  | .read => 2
  | .write => 3

private def tagWord (hw : 2 ≤ w) (tag : Fin 4) : Word w :=
  ⟨tag.val, tag.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)⟩

/-- `(kind, address, value, start cost, ordinal)`. The all-zero tuple alone
encodes the empty record. The other tags are 1 for init, 2 for read, 3 for write. -/
def recordFormat (hw : 2 ≤ w) : Format w 5 (Option (WordRecord w)) where
  words
    | none => fun _ ↦ 0
    | some r => ![tagWord hw (kindTag r.kind), r.address, r.value, r.startCost, r.ordinal]
  parse a :=
    let mk := fun k ↦ some (WordRecord.mk k (a 1) (a 2) (a 3) (a 4))
    match (a 0).val with
    | 1 => mk .init
    | 2 => mk .read
    | 3 => mk .write
    | _ => none
  parse_words := by
    rintro (_ | ⟨k, a, v, c, j⟩)
    · rfl
    · cases k <;> rfl

theorem recordFormat_empty (hw : 2 ≤ w) : (recordFormat hw).encode none = fun _ ↦ false := by
  funext i
  obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (arrayBits_at _ j t).trans (wordBits_zero t)

/-- Consecutive copies of the same format. Each record occupies its own
complete five-word interval in a sorting block. -/
def Format.replicate (f : Format w k α) (m : ℕ) : Format w (m * k) (Fin m → α) where
  words a i :=
    let p := finProdFinEquiv.symm i
    f.words (a p.1) p.2
  parse a i := f.parse (fun j ↦ a (finProdFinEquiv (i, j)))
  parse_words a := by
    funext i
    simp [f.parse_words]

/-- Format for a sorting block of 4H slots, each occupying five words and holding either a word
record or canonical padding. -/
def blockFormat (H : ℕ) (hw : 2 ≤ w) : Format w (4 * H * 5) (Fin (4 * H) → Option (WordRecord w)) :=
  (recordFormat hw).replicate (4 * H)

theorem block_decode_iff (H : ℕ) (hw : 2 ≤ w) (b : Fin (RAMLayout.blockBits H w) → Bool)
    (r : Fin (4 * H) → Option (WordRecord w)) :
    (blockFormat H hw).decode b = some r ↔ b = (blockFormat H hw).encode r :=
  Format.decode_iff ..

/-- Narrow a padded slot once its three natural-valued fields have been
checked against the word width. -/
def narrowSlot (r : Option (Record (Word w))) (h : ∀ t ∈ r, RecordFitsWord t) :
    Option (WordRecord w) :=
  match r with
  | none => none
  | some t => some (WordRecord.ofRecord t (h t rfl))

@[simp] theorem widen_narrowSlot (r : Option (Record (Word w))) (h) :
    (narrowSlot r h).map WordRecord.record = r := by cases r <;> rfl

private theorem widenSlot_injective :
    Function.Injective (Option.map (WordRecord.record (w := w))) := by
  intro x y h
  cases x <;> cases y <;> simp_all [WordRecord.record_injective.eq_iff]

/-- Decoding a block produces the same padded-record type that the network sorts. -/
def decodeBlock (H : ℕ) (hw : 2 ≤ w) (b : Fin (RAMLayout.blockBits H w) → Bool) :
    Option (Fin (4 * H) → Option (Record (Word w))) :=
  ((blockFormat H hw).decode b).map fun a i ↦ (a i).map WordRecord.record

/-- Every representable sorting block has just one accepted bit pattern. -/
theorem decodeBlock_iff (H : ℕ) (hw : 2 ≤ w) (r : Fin (4 * H) → Option (Record (Word w)))
    (hr : ∀ i t, t ∈ r i → RecordFitsWord t) (b : Fin (RAMLayout.blockBits H w) → Bool) :
    decodeBlock H hw b = some r ↔
      b = (blockFormat H hw).encode (fun i ↦ narrowSlot (r i) (hr i)) := by
  rw [decodeBlock, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    have he : a = fun i ↦ narrowSlot (r i) (hr i) := by
      funext i
      apply widenSlot_injective
      exact (congrFun h i).trans (widen_narrowSlot _ _).symm
    rw [← he]
    exact (block_decode_iff H hw _ _).mp ha
  · intro h
    exact ⟨_, (block_decode_iff H hw _ _).mpr h, funext fun i ↦ widen_narrowSlot _ _⟩

/-- In a capped run the representability condition follows from membership
in the padded input array. It therefore holds in every permuted intermediate
sorting array. -/
theorem permuted_block_encoding {S H : ℕ} (hw : 2 ≤ w) (header : ℕ → Word w)
    {rs : List (Report w)} {out : List (Option (Record (Word w)))}
    (hH : 0 < H) (hc : RAMBuckets.cost Report.probes rs ≤ S * H) (hword : S * H < 2 ^ w)
    (hp : (canonicalRecordBlocks header S H rs).flatten.Perm out)
    (r : Fin (4 * H) → Option (Record (Word w))) (hm : ∀ i, r i ∈ out) :
    ∃! b, decodeBlock H hw b = some r := by
  have hr (i : Fin (4 * H)) (t : Record (Word w)) (ht : t ∈ r i) : RecordFitsWord t :=
    perm_canonicalRecordBlocks_fitsWord header hH hc hword hp (ht ▸ hm i)
  exact ⟨_, (decodeBlock_iff H hw r hr _).2 rfl, fun _ h ↦ (decodeBlock_iff H hw r hr _).1 h⟩

/-- The paper sets `w = (r+10)^4`, where `r = B ⌈log₂ n⌉`. A polynomial
site/call budget gives `d+e = log₂ (SH) ≤ K(r+1)` for some fixed `K`.
Already at `r+1 ≥ K`, all four tags and the final cost `SH` fit. -/
theorem word_capacity (r d e K : ℕ) (hsize : d + e ≤ K * (r + 1)) (hr : K ≤ r + 1) :
    2 ≤ (r + 10) ^ 4 ∧ 2 ^ d * 2 ^ e < 2 ^ ((r + 10) ^ 4) := by
  have hpow : 2 ≤ (r + 10) ^ 4 := by
    calc
      2 ≤ 10 ^ 4 := by decide
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  refine ⟨hpow, ?_⟩
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have hquad := hsize.trans (Nat.mul_le_mul_right (r + 1) hr)
  calc
    d + e ≤ (r + 1) ^ 2 := by simpa [pow_two] using hquad
    _ < (r + 10) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ (r + 10) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)

/-- The status distinguishes a running state word from an accepted halt.
The actual cumulative cost may equal the global cap. -/
structure Successor (w cap : ℕ) where
  /-- Persistent word passed to a running successor, or the empty option for an accepted halt. -/
  state : Option (Word w)
  /-- Cumulative cost transmitted across the site boundary, bounded inclusively by the global
  cap. -/
  cost : Fin (cap + 1)
  /-- Last padded slot of the sender’s sorted block, transmitted for the predecessor check
  across the site boundary. -/
  lastRecord : Option (WordRecord w)

variable {cap : ℕ}

private def controlWords (hw : 2 ≤ w) (hc : cap < 2 ^ w) (s : Successor w cap) : Fin 3 → Word w :=
  ![tagWord hw (if s.state.isSome then 1 else 2),
    ⟨s.cost.val, lt_of_le_of_lt (Nat.le_of_lt_succ s.cost.isLt) hc⟩, s.state.getD 0]

/-- `(status, cost, state)` followed by the last sorted record. Status 1 means
running and 2 means accepted. On a halt the state word is zero. The whole cost,
including a final cost exactly `SH`, fits when `SH < 2^w`. -/
def successorFormat (hw : 2 ≤ w) (hc : cap < 2 ^ w) : Format w 8 (Successor w cap) where
  words s := Fin.append (controlWords hw hc s) ((recordFormat hw).words s.lastRecord)
  parse a :=
    let status := a (Fin.castAdd 5 (0 : Fin 3))
    let cost := a (Fin.castAdd 5 (1 : Fin 3))
    let state := a (Fin.castAdd 5 (2 : Fin 3))
    ⟨if status.val = 1 then some state else none,
      if h : cost.val ≤ cap then ⟨cost.val, Nat.lt_succ_of_le h⟩ else 0,
      (recordFormat hw).parse (fun i ↦ a (Fin.natAdd 3 i))⟩
  parse_words := by
    rintro ⟨state, cost, last⟩
    have h := Nat.le_of_lt_succ cost.isLt
    simp only [Fin.append_left, Fin.append_right, Format.parse_words]
    cases state <;> simp [controlWords, tagWord, h]

theorem successor_decode_iff (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool)
    (s : Successor w cap) :
    (successorFormat hw hc).decode b = some s ↔ b = (successorFormat hw hc).encode s :=
  Format.decode_iff ..

/-- The prescribed all-zero end field cannot be misread as a successor
message. A validator handles the boundary locally using its site identifier. -/
theorem clamped_successor (hw : 2 ≤ w) (hc : cap < 2 ^ w) :
    (successorFormat hw hc).decode (fun _ ↦ false) = none := by
  cases h : (successorFormat hw hc).decode (fun _ ↦ false) with
  | none => rfl
  | some s =>
    have he := (successor_decode_iff hw hc _ s).mp h
    have hz : arrayBits 8 w (fun _ ↦ 0) = fun _ ↦ false := by
      funext i
      obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective i
      exact (arrayBits_at _ j t).trans (wordBits_zero t)
    have heq := (arrayBits 8 w).injective (hz.trans he)
    have htag := congrArg (fun f : Fin 8 → Word w ↦ (f (Fin.castAdd 5 (0 : Fin 3))).val) heq
    change 0 = (tagWord hw (if s.state.isSome then 1 else 2)).val at htag
    cases hs : s.state <;> simp [hs, tagWord] at htag

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMWordBits.lean
section

/-!
# Reading one RAM word from a bit stream

The private choices for a reported RAM call contain fixed-width read answers.
They use the same least-significant-bit-first encoding as the shared messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ}

/-- The `w` consecutive bits of a word, in increasing order of significance. -/
def wordBits (a : Word w) : List Bool := List.ofFn (RAMSerialization.wordBits w a)

@[simp] theorem length_wordBits (a : Word w) : (wordBits a).length = w :=
  List.length_ofFn

private def pushLow (b : Bool) (hi : Word w) : Word (w + 1) :=
  ⟨(finTwoEquiv.symm b).val + 2 * hi.val, by
    have hb := (finTwoEquiv.symm b).isLt
    have hh := hi.isLt
    rw [pow_succ]
    omega⟩

private theorem decode_digits (d : Fin w → Bool) :
    ((RAMSerialization.wordBits w).symm d).val = ∑ i, (finTwoEquiv.symm (d i)).val * 2 ^ i.val :=
  finFunctionFinEquiv_apply _

private theorem decode_cons (b : Bool) (d : Fin w → Bool) :
    (RAMSerialization.wordBits (w + 1)).symm (Fin.cons b d) =
      pushLow b ((RAMSerialization.wordBits w).symm d) := by
  apply Fin.ext
  rw [decode_digits, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ, pow_succ,
    ← Nat.mul_assoc, ← Finset.sum_mul]
  simp [pushLow, decode_digits, Nat.mul_comm]

private theorem wordBits_pushLow (b : Bool) (hi : Word w) :
    wordBits (pushLow b hi) = b :: wordBits hi := by
  have he := decode_cons b (RAMSerialization.wordBits w hi)
  rw [Equiv.symm_apply_apply] at he
  simp [wordBits, ← he, List.ofFn_succ]

/-- Consume one bit per iteration. Each return computes the word by a single
left shift and the addition of its low bit, without inspecting the suffix. -/
def takeWord : (w : ℕ) → List Bool → Option (Word w × List Bool)
  | 0, xs => some (0, xs)
  | _ + 1, [] => none
  | k + 1, b :: xs => (takeWord k xs).map (fun (a, tail) => (pushLow b a, tail))

private theorem takeWord_sound (xs : List Bool) (a : Word w) (tail : List Bool)
    (h : takeWord w xs = some (a, tail)) : xs = wordBits a ++ tail := by
  induction w generalizing xs with
  | zero =>
    have he : ((0 : Word 0), xs) = (a, tail) := Option.some.inj h
    obtain ⟨_, rfl⟩ := Prod.mk.inj he
    simp [wordBits]
  | succ w ih =>
    cases xs with
    | nil => simp [takeWord] at h
    | cons b xs =>
      simp only [takeWord, Option.map_eq_some_iff] at h
      obtain ⟨⟨hi, ts⟩, hh, he⟩ := h
      cases he
      rw [wordBits_pushLow, List.cons_append, ih _ _ hh]

private theorem takeWord_wordBits (a : Word w) (tail : List Bool) :
    takeWord w (wordBits a ++ tail) = some (a, tail) := by
  induction w with
  | zero =>
    have ha : a = 0 := by
      apply Fin.ext
      have h := a.isLt
      simp at h
      omega
    simp [wordBits, takeWord, ha]
  | succ w ih =>
    let d := RAMSerialization.wordBits (w + 1) a
    have he := decode_cons (d 0) (Fin.tail d)
    rw [Fin.cons_self_tail, Equiv.symm_apply_apply] at he
    rw [he, wordBits_pushLow, List.cons_append, takeWord, ih]
    rfl

theorem takeWord_eq_some_iff (xs : List Bool) (a : Word w) (tail : List Bool) :
    takeWord w xs = some (a, tail) ↔ xs = wordBits a ++ tail :=
  ⟨takeWord_sound xs a tail, fun he => he ▸ takeWord_wordBits a tail⟩

/-- Meter the width test, list dispatch, low-bit conversion, shift and addition.
On a short stream, including when the first missing bit is the last requested
bit, the parser returns within the same bound as on a complete word. -/
def meteredTakeWord : (w : ℕ) → List Bool → Option (Word w × List Bool) × ℕ
  | 0, xs => (some (0, xs), 1)
  | _ + 1, [] => (none, 2)
  | k + 1, b :: xs =>
    let (out, work) := meteredTakeWord k xs
    (out.map (fun (a, tail) => (pushLow b a, tail)), 5 + work)

/-- The metered stream parser realizes the decoder used by local calls. -/
theorem meteredTakeWord_spec (w : ℕ) (xs : List Bool) :
    (meteredTakeWord w xs).1 = takeWord w xs ∧ (meteredTakeWord w xs).2 ≤ 5 * w + 1 := by
  induction w generalizing xs with
  | zero => simp [meteredTakeWord, takeWord]
  | succ k ih =>
    cases xs with
    | nil => simp [meteredTakeWord, takeWord]; omega
    | cons b xs =>
      obtain ⟨ho, hw⟩ := ih xs
      simp only [meteredTakeWord, takeWord, ho, true_and]
      omega

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LinearNormalizationTower.lean
section

/-!
# Descending integrality along a change of generators

If the old generators are integral over a new subalgebra, all their
polynomial expressions belong to its integral closure. Any element integral
over the old generators is consequently integral over the new subalgebra.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]

theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h

end LinearNormalization

end VPVNP
end Computability
end OAI

end

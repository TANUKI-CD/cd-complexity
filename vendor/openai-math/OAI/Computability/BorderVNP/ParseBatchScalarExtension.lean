-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.LinearNormalizationTower
import OAI.Computability.VPVNP.RAMSortBlockSlices
import Mathlib.Data.List.Perm.Basic
import OAI.Computability.BorderVNP.RoutingMessages
import Mathlib.Data.Nat.Log
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import Mathlib.Data.List.FinRange
import OAI.Computability.VPVNP.RAMTapeCeilLogCost
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Ring.Finset

-- OAI/Computability/BorderVNP/TeamRecords.lean
section

/-!
# Shared-memory records in the team simulation

In §7.2 of *An explicit VNP family requires superpolynomial border circuit size over every
field*, every probe claims the previous word, including a probe which overwrites it. A read
copies that word to the output field. The actual Batcher sort groups records by address and
then time. Its neighboring-record check recovers precisely the unique chronological record
list of the supplied reads and writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRecords

open VPVNP

/-- The occupied four-word slot from §7.2. -/
structure Record (Word : Type*) where
  /-- Memory address of the probe. -/
  address : ℕ
  /-- Global tick, zero for initialization. -/
  tick : ℕ
  /-- Guessed previous word. -/
  before : Word
  /-- Word left by the instruction. -/
  after : Word
  deriving DecidableEq

variable {Word : Type*}

/-- Chronological order. Time-zero initialization records are enumerated by address. -/
def Chronological (rs : List (Record Word)) : Prop :=
  rs.Pairwise fun r s => r.tick < s.tick ∨ r.tick = s.tick ∧ r.address < s.address

/-- Sorted active slots, with strict time order inside each address. -/
def AddressSorted (rs : List (Record Word)) : Prop :=
  rs.Pairwise fun r s => r.address < s.address ∨ r.address = s.address ∧ r.tick < s.tick

private def previousWord [Zero Word] (p : Option (Record Word)) (a : ℕ) : Word :=
  match p with
  | none => 0
  | some r => if r.address = a then r.after else 0

/-- Test the previous field against the preceding resulting word, or zero at a new address. -/
def NeighborCheck [Zero Word] (prev : Option (Record Word)) : List (Record Word) → Prop
  | [] => True
  | r :: rs => r.before = previousWord prev r.address ∧ NeighborCheck (some r) rs

/-- Chronological execution of the occupied slots from memory `m`. -/
def MemoryCheck (m : ℕ → Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => r.before = m r.address ∧ MemoryCheck (Function.update m r.address r.after) rs

/-- Read half of a physical probe, checking the claimed previous word. -/
def inputRecord (r : Record Word) : RAMMemory.Record Word :=
  ⟨.read, r.address, r.before, r.tick, 2 * r.address⟩

/-- Write half of the same probe. Its ordinal immediately follows the read half. -/
def outputRecord (r : Record Word) : RAMMemory.Record Word :=
  ⟨.write, r.address, r.after, r.tick, 2 * r.address + 1⟩

/-- Two ordinary memory records implementing one four-word before/after probe. -/
def pair (r : Record Word) : List (RAMMemory.Record Word) :=
  [inputRecord r, outputRecord r]

/-- Checking all expanded read/write pairs from a memory is equivalent to checking the probes. -/
theorem memoryCheck_pair (rs : List (Record Word)) (m : ℕ → Word) :
    RAMMemory.ReadsCorrect m (rs.flatMap pair) ↔ MemoryCheck m rs := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    have hread : RAMMemory.afterRecord m (inputRecord r) = m := rfl
    have hwrite : RAMMemory.afterRecord m (outputRecord r) = Function.update m r.address r.after := rfl
    simp only [List.flatMap_cons, pair, List.cons_append, List.nil_append, RAMMemory.ReadsCorrect,
      hread, hwrite, ih, MemoryCheck]
    simp [inputRecord, outputRecord]

private theorem neighborCheck_pair [Zero Word] (rs : List (Record Word)) (p : Option (Record Word)) :
    RAMMemory.PredecessorCheck (p.map outputRecord) (rs.flatMap pair) ↔ NeighborCheck p rs := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    have h : RAMMemory.PredecessorCheck (some (outputRecord r)) (rs.flatMap pair) ↔
        NeighborCheck (some r) rs := ih (some r)
    simp only [List.flatMap_cons, pair, List.cons_append, List.nil_append,
      RAMMemory.PredecessorCheck, h, NeighborCheck]
    cases p <;> simp [inputRecord, outputRecord, RAMMemory.previousValue, previousWord]
    tauto

/-- Read/write expansion preserves strict chronological ordering, including initializations. -/
theorem pair_chronological {rs : List (Record Word)} (h : Chronological rs) :
    RAMMemory.Chronological (rs.flatMap pair) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨?_, ih ht, ?_⟩
    · simp [pair, inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex]
    · intro a ha b hb
      obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
      have hrs := hr s hs
      simp [pair] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex] <;>
        omega

private theorem pair_addressSorted {rs : List (Record Word)} (h : AddressSorted rs) :
    RAMMemory.AddressSorted (rs.flatMap pair) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨?_, ih ht, ?_⟩
    · simp [pair, inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex]
    · intro a ha b hb
      obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
      have hrs := hr s hs
      simp [pair] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex] <;>
        omega

/-- For the paper's four-word records the address-local tests recover every previous word,
including the word overwritten by a write. -/
theorem neighborCheck_iff_memoryCheck [Zero Word] {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (ht : Chronological chron) (ha : AddressSorted sorted) :
    NeighborCheck none sorted ↔ MemoryCheck (fun _ => 0) chron := by
  exact (neighborCheck_pair sorted none).symm.trans
    ((RAMMemory.predecessorCheck_iff_readsCorrect (hp.flatMap fun _ _ => .refl _)
      (pair_chronological ht) (pair_addressSorted ha)).trans (memoryCheck_pair ..))

/-- A fixed path specifies each address and the word to be written, if any. -/
structure Access (Word : Type*) where
  /-- Address read or written. -/
  address : ℕ
  /-- Logical time of this probe. -/
  tick : ℕ
  /-- A present value overwrites the word; an absent value denotes a read. -/
  write : Option Word

/-- Fill a record using a local guess for the previous word. -/
def Access.record (e : Access Word) (v : Word) : Record Word :=
  ⟨e.address, e.tick, v, e.write.getD v⟩

/-- Local instruction checks fix the address, tick and action, leaving the old word to be checked. -/
def Matches (es : List (Access Word)) (rs : List (Record Word)) : Prop :=
  List.Forall₂ (fun (e : Access Word) (r : Record Word) => r = e.record r.before) es rs

/-- The records obtained by executing a fixed path from memory `m`. -/
def transcript (m : ℕ → Word) : List (Access Word) → List (Record Word)
  | [] => []
  | e :: es =>
    let r := e.record (m e.address)
    r :: transcript (Function.update m r.address r.after) es

/-- Every chronological execution supplies all the locally prescribed fields. -/
theorem matches_transcript (m : ℕ → Word) (es : List (Access Word)) :
    Matches es (transcript m es) := by
  induction es generalizing m with
  | nil => exact .nil
  | cons e es ih => exact .cons rfl (ih _)

/-- Given the locally prescribed memory actions, a passing chronological transcript is unique. -/
theorem memoryCheck_iff_transcript {es : List (Access Word)} {rs : List (Record Word)}
    (h : Matches es rs) (m : ℕ → Word) : MemoryCheck m rs ↔ rs = transcript m es := by
  induction h generalizing m with
  | nil => simp [MemoryCheck, transcript]
  | @cons e r es rs he _ ih =>
    change r = e.record r.before at he
    constructor
    · rintro ⟨hbefore, hrest⟩
      have hr : r = e.record (m e.address) := by
        have haddr : r.address = e.address := congrArg Record.address he
        exact he.trans (congrArg e.record (hbefore.trans (congrArg m haddr)))
      rw [transcript, ← hr, ih _ |>.mp hrest]
    · intro eqs
      have hr := (List.cons.inj eqs).1
      refine ⟨?_, (ih _).mpr ?_⟩
      · rw [hr]; rfl
      · simpa only [hr] using (List.cons.inj eqs).2

/-- A padding slot compares above occupied slots, with deterministic payload tie-breaking. -/
structure Slot (Word : Type*) where
  /-- The four-word record, or the unique empty slot. -/
  record : Option (Record Word)

/-- Primary address-time key, then previous and resulting words, with padding last. -/
def Slot.code (s : Slot Word) : WithTop (Lex (Lex (ℕ × ℕ) × Lex (Word × Word))) :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.tick), toLex (r.before, r.after)))

private theorem slot_injective : Function.Injective (@Slot.code Word) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases a with
  | none => cases b <;> simp_all [Slot.code]
  | some r =>
    cases b with
    | none => simp [Slot.code] at h
    | some s =>
      cases r; cases s; simp_all [Slot.code]

instance [LinearOrder Word] : LinearOrder (Slot Word) := LinearOrder.lift' Slot.code slot_injective

/-- The occupied records on the output wires of the actual ascending Batcher network. -/
def sortedRecords [LinearOrder Word] (b : ℕ) (xs : RAMSort.Wires b (Slot Word)) :
    List (Record Word) :=
  (List.ofFn (RAMSort.sort b true xs)).filterMap Slot.record

private theorem perm_sortedRecords [LinearOrder Word] (b : ℕ) (xs : RAMSort.Wires b (Slot Word)) :
    ((List.ofFn xs).filterMap Slot.record).Perm (sortedRecords b xs) :=
  (RAMSort.sort_perm b true xs).symm.filterMap _

private theorem addressSorted_sortedRecords [LinearOrder Word] {chron : List (Record Word)}
    {b : ℕ} {xs : RAMSort.Wires b (Slot Word)}
    (hp : chron.Perm ((List.ofFn xs).filterMap Slot.record)) (ht : Chronological chron) :
    AddressSorted (sortedRecords b xs) := by
  have hs : (List.ofFn (RAMSort.sort b true xs)).Pairwise (· ≤ ·) := by
    exact List.pairwise_ofFn.mpr fun _ _ h => RAMSort.sort_monotone _ _ h.le
  have hweak : (sortedRecords b xs).Pairwise fun r s =>
      r.address < s.address ∨ r.address = s.address ∧ r.tick ≤ s.tick := by
    apply hs.filterMap Slot.record
    rintro ⟨x⟩ ⟨y⟩ h r hxr s hys
    change x = some r at hxr
    change y = some s at hys
    subst x; subst y
    change Slot.code ⟨some r⟩ ≤ Slot.code ⟨some s⟩ at h
    simp only [Slot.code, WithTop.coe_le_coe,
      Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at h
    rcases h with ha | ⟨ha, _⟩
    · omega
    · have he := congrArg ofLex ha
      exact Or.inr ⟨congrArg Prod.fst he, (congrArg Prod.snd he).le⟩
  let key (r : Record Word) := (r.address, r.tick)
  have hn : (chron.map key).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    exact ht.imp fun hr he => by
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      simp only [key] at h₁ h₂
      omega
  have hn' := ((hp.trans (perm_sortedRecords b xs)).map key).nodup_iff.mp hn
  have hne := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hn')
  exact (hweak.and hne).imp fun ⟨hw, hd⟩ => hw.imp_right fun ⟨ha, ht'⟩ =>
    ⟨ha, lt_of_le_of_ne ht' fun he => hd (Prod.ext ha he)⟩

/-- The valid order of probes in a path. Distinct initialization addresses may share tick zero. -/
def Timed (es : List (Access Word)) : Prop :=
  (es.map fun e => toLex (e.tick, e.address)).Pairwise (· < ·)

/-- The timestamps and addresses on a matching record trace inherit the instruction order. -/
theorem chronological_of_matches {es : List (Access Word)} {rs : List (Record Word)}
    (he : Matches es rs) (ht : Timed es) : Chronological rs := by
  have keys : (rs.map fun r => toLex (r.tick, r.address)) = es.map fun e => toLex (e.tick, e.address) := by
    clear ht
    induction he with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      rw [h]
      rfl
  change (es.map fun e => toLex (e.tick, e.address)).Pairwise (· < ·) at ht
  rw [← keys] at ht
  exact (List.pairwise_map.mp ht).imp fun h => Prod.Lex.toLex_lt_toLex.mp h

/-- Running the actual Batcher network and testing its neighbors accepts precisely the unique
transcript of the specified path, even when the physical inputs are arbitrarily interleaved
among processors and padded with empty records. -/
theorem sortedCheck_iff_transcript [LinearOrder Word] [Zero Word] {es : List (Access Word)}
    {rs : List (Record Word)} {b : ℕ} {xs : RAMSort.Wires b (Slot Word)}
    (he : Matches es rs) (ht : Timed es)
    (hp : rs.Perm ((List.ofFn xs).filterMap Slot.record)) :
    NeighborCheck none (sortedRecords b xs) ↔ rs = transcript (fun _ => 0) es :=
  let hchron := chronological_of_matches he ht
  (neighborCheck_iff_memoryCheck (hp.trans (perm_sortedRecords b xs)) hchron
    (addressSorted_sortedRecords hp hchron)).trans (memoryCheck_iff_transcript he _)

private theorem exists_padded_input {rs : List (Record Word)} {b : ℕ} (hfit : rs.length ≤ 2 ^ b) :
    ∃ xs : RAMSort.Wires b (Slot Word), (List.ofFn xs).filterMap Slot.record = rs := by
  let padded := rs.map (fun r => Slot.mk (some r)) ++ List.replicate (2 ^ b - rs.length) ⟨none⟩
  have hlen : padded.length = 2 ^ b := by simp [padded, Nat.add_sub_cancel' hfit]
  let xs : RAMSort.Wires b (Slot Word) := fun i => padded[i.val]'(by rw [hlen]; exact i.isLt)
  have hraw : List.ofFn xs = padded := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp [xs]
  refine ⟨xs, ?_⟩
  rw [hraw]
  simp [padded, List.filterMap_map]

/-- For every timed path that fits in the padded array there is exactly one chronological
list of previous and resulting words with a successful sort and local neighbor checks. -/
theorem existsUnique_sorted_transcript [LinearOrder Word] [Zero Word] (es : List (Access Word))
    {b : ℕ} (ht : Timed es) (hfit : es.length ≤ 2 ^ b) :
    ∃! rs, Matches es rs ∧ ∃ xs : RAMSort.Wires b (Slot Word),
      rs.Perm ((List.ofFn xs).filterMap Slot.record) ∧ NeighborCheck none (sortedRecords b xs) := by
  let rs := transcript (fun _ => 0) es
  have hm : Matches es rs := matches_transcript ..
  obtain ⟨xs, hxs⟩ := exists_padded_input (hm.length_eq ▸ hfit)
  refine ⟨rs, ⟨hm, xs, hxs ▸ .refl _, ?_⟩, ?_⟩
  · exact (sortedCheck_iff_transcript hm ht (hxs ▸ .refl _)).mpr rfl
  · rintro candidate ⟨hlocal, ys, hperm, hcheck⟩
    exact (sortedCheck_iff_transcript hlocal ht hperm).mp hcheck

/-- Each prescribed input word occupies its own address, with timestamp zero. -/
def initialization (S : ℕ) (header : ℕ → Word) : List (Access Word) :=
  (List.range S).map fun a => ⟨a, 0, some (header a)⟩

/-- Time-zero initialization can precede any correctly ordered trace beginning at tick one. -/
theorem timed_initialization {S : ℕ} {header : ℕ → Word} {es : List (Access Word)}
    (ht : Timed es) (hpos : ∀ e ∈ es, 0 < e.tick) : Timed (initialization S header ++ es) := by
  simp only [Timed, List.map_append, List.pairwise_append, initialization, List.map_map]
  refine ⟨?_, ht, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp fun h => by simpa [Prod.Lex.toLex_lt_toLex] using h
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hpos e he))

/-- Initialization claims zero even on writes and installs precisely the prescribed header.
All subsequent records start from that memory. -/
theorem transcript_initialization [Zero Word] (S : ℕ) (header : ℕ → Word) (es : List (Access Word)) :
    transcript (fun _ => 0) (initialization S header ++ es) =
      (List.range S).map (fun a => ⟨a, 0, 0, header a⟩) ++
        transcript (RAMMemory.initialMemory S header) es := by
  induction S generalizing es with
  | zero =>
    have hm : RAMMemory.initialMemory 0 header = fun _ => 0 := by
      funext a
      simp [RAMMemory.initialMemory]
    simp [initialization, hm]
  | succ S ih =>
    have hinit : initialization (S + 1) header =
        initialization S header ++ [⟨S, 0, some (header S)⟩] := by
      simp [initialization, List.range_succ]
    have hm : Function.update (RAMMemory.initialMemory S header) S (header S) =
        RAMMemory.initialMemory (S + 1) header := by
      funext a
      by_cases ha : a = S
      · subst a; simp [RAMMemory.initialMemory]
      · have hlt : a < S + 1 ↔ a < S := by omega
        simp [Function.update_of_ne ha, RAMMemory.initialMemory, hlt]
    rw [hinit, List.append_assoc, ih, List.range_succ]
    simp [transcript, Access.record, RAMMemory.initialMemory, hm]

/-- A local subroutine reads `q` consecutive words on its first `q` ticks.
The remaining tick of its `q+1` charge emits no memory record. -/
def readBurst (a t : ℕ) : ℕ → List (Access Word)
  | 0 => []
  | q + 1 => ⟨a, t, none⟩ :: readBurst (a + 1) (t + 1) q

/-- Consecutive subroutine reads preserve memory, including the words visible to following
instructions. The returned record at offset `i` contains exactly the word at `a+i`. -/
theorem transcript_readBurst (m : ℕ → Word) (a t q : ℕ) (es : List (Access Word)) :
    transcript m (readBurst a t q ++ es) =
      (List.ofFn fun i : Fin q => ⟨a + i.val, t + i.val, m (a + i.val), m (a + i.val)⟩) ++
        transcript m es := by
  induction q generalizing a t with
  | zero => simp [readBurst]
  | succ q ih =>
    rw [List.ofFn_succ]
    simp [readBurst, transcript, Access.record, Function.update_eq_self, ih,
      Nat.add_assoc, Nat.add_comm 1]

end TeamRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSorting.lean
section

/-!
# Routing the team record sort

In Lemma 7.1 the number of processors need not be a power of two. The next power of two
supplies the block addresses for the XOR sorting schedule. Each extra block belongs to one
of the initial processors. Physical send checks at these owners determine all messages and
recover the sorted array of four-word records, with the empty slots last.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSorting

open VPVNP RAMSort

/-- Power-of-two padding requires strictly fewer than twice the original number of blocks. -/
theorem padding_lt_twice {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r < 2 * r := by
  by_cases he : r = 1
  · simp [he]
  · have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (show 1 < r by omega)
    rw [Nat.pred_eq_sub_one] at hpred
    have hpos := Nat.clog_pos (b := 2) (by decide) (show 1 < r by omega)
    have h : Nat.clog 2 r = (Nat.clog 2 r - 1) + 1 := by omega
    calc
      _ = 2 ^ ((Nat.clog 2 r - 1) + 1) := congrArg (2 ^ ·) h
      _ = 2 ^ (Nat.clog 2 r - 1) * 2 := Nat.pow_succ ..
      _ < 2 * r := by omega

/-- Processor that owns a block. Padding block `r+j` is handled by processor `j`. -/
def owner {r : ℕ} (hr : 0 < r) (v : Fin (2 ^ Nat.clog 2 r)) : Fin r :=
  if hv : v.val < r then ⟨v.val, hv⟩
  else ⟨v.val - r, by have := v.isLt; have := padding_lt_twice hr; omega⟩

/-- The physical blocks that a given processor must replay. -/
abbrev Owned {r : ℕ} (hr : 0 < r) (j : Fin r) :=
  {v : Fin (2 ^ Nat.clog 2 r) // owner hr v = j}

/-- At most one ordinary and one padding block reside at any processor. -/
theorem owned_card_le {r : ℕ} (hr : 0 < r) (j : Fin r) : Fintype.card (Owned hr j) ≤ 2 := by
  let extra (v : Owned hr j) : Bool := decide (r ≤ v.val.val)
  have hinj : Function.Injective extra := by
    intro a b hab
    have ha := congrArg Fin.val a.property
    have hb := congrArg Fin.val b.property
    apply Subtype.ext
    apply Fin.ext
    have hs : r ≤ a.val.val ↔ r ≤ b.val.val := by simpa only [extra, decide_eq_decide] using hab
    by_cases ha' : a.val.val < r
    · have hb' : b.val.val < r := by omega
      simpa only [owner, dite_eq_left ha', dite_eq_left hb'] using ha.trans hb.symm
    · have hb' : ¬ b.val.val < r := by omega
      simp only [owner, dite_eq_right ha', dite_eq_right hb'] at ha hb
      omega
  simpa using Fintype.card_le_of_injective extra hinj

/-- Processor-local send checks for the sort, including each extra block at its owner.
The partner and the layer number are determined by the XOR schedule. -/
def ChecksAt {r : ℕ} (hr : 0 < r) {h : ℕ} {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) (j : Fin r) : Prop :=
  ∀ v : Owned hr j, checks v.val _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends)
    (block h v.val.val x)

private theorem allChecks_iff {r h : ℕ} (hr : 0 < r) {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) :
    (∀ j, ChecksAt hr sends x j) ↔
      ∀ v, checks v _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends) (block h v.val x) :=
  ⟨fun hc v => hc (owner hr v) ⟨v, rfl⟩, fun hc _ v => hc v.val⟩

/-- For any positive team size and any input, a unique assignment of sorting link messages
passes every physical processor's checks. -/
theorem existsUnique_sends {r : ℕ} (hr : 0 < r) (h : ℕ) {α : Type*} [LinearOrder α]
    (x : ℕ → α) :
    ∃! sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α,
      ∀ j, ChecksAt hr sends x j := by
  exact existsUnique_congr (fun s => (allChecks_iff hr s x).symm) |>.mp
    (existsUnique_physicalFields h (Nat.clog 2 r) x)

/-- The concatenated local replay outputs are exactly the ascending network's output. -/
theorem flatten_replay {r h : ℕ} (hr : 0 < r) {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) (hc : ∀ j, ChecksAt hr sends x j) :
    (List.ofFn fun v : Fin (2 ^ Nat.clog 2 r) => List.ofFn
      (replay v _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends) (block h v.val x))).flatten =
      List.ofFn (sort (h + Nat.clog 2 r) true (block (h + Nat.clog 2 r) 0 x)) := by
  simp_rw [replay_phases _ x ((allChecks_iff hr sends x).mp hc)]
  rw [flatten_ofFn_blocks, block_runPhases]
  rfl

/-- Testing the neighboring occupied records produced by the local replays recovers precisely
the chronological memory transcript, even for team sizes between successive powers of two. -/
theorem replayCheck_iff_transcript {r h : ℕ} (hr : 0 < r)
    {Word : Type*} [LinearOrder Word] [Zero Word]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h (TeamRecords.Slot Word))
    (x : ℕ → TeamRecords.Slot Word) (hc : ∀ j, ChecksAt hr sends x j)
    {es : List (TeamRecords.Access Word)} {rs : List (TeamRecords.Record Word)}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : rs.Perm ((List.ofFn (block (h + Nat.clog 2 r) 0 x)).filterMap TeamRecords.Slot.record)) :
    TeamRecords.NeighborCheck none
      ((List.ofFn fun v : Fin (2 ^ Nat.clog 2 r) => List.ofFn (replay v _
        (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val x))).flatten.filterMap
        TeamRecords.Slot.record) ↔ rs = TeamRecords.transcript (fun _ => 0) es := by
  rw [flatten_replay hr sends x hc]
  exact TeamRecords.sortedCheck_iff_transcript he ht hp

/-- A reserved bit position at a processor, indexed by its local block and its position
in the two successor fields or the send/receive pair of a cross-block layer. The sort
uses five words per padded record (one tag word and four data words). -/
abbrev BitPort {r : ℕ} (hr : 0 < r) (j : Fin r) (e w : ℕ) :=
  Owned hr j × Fin (RAMLayout.width (Nat.clog 2 r) (2 ^ e) w)

/-- Each processor reserves at most twice the per-block routing width, including the
record slots at list boundaries. There are `4 * 2^e` record positions per block. -/
theorem bitPort_card_le {r : ℕ} (hr : 0 < r) (j : Fin r) (e w : ℕ) :
    Fintype.card (BitPort hr j e w) ≤
      112 * 2 ^ e * w * ((4 * 2 ^ e * 2 ^ Nat.clog 2 r).log2) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have h := Nat.mul_le_mul (owned_card_le hr j) (RAMLayout.width_le (Nat.clog 2 r) e w)
  exact h.trans_eq (by ring)

private theorem siteBits_le {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Nat.clog 2 r + 1 ≤ TeamScales.logWidth r n := by
  have hdouble : Nat.clog 2 (2 * r) = Nat.clog 2 r + 1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega), show (2 * r + 2 - 1) / 2 = r by omega]
  rw [← hdouble]
  have he : TeamScales.logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold TeamScales.logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  exact Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn))

/-- For `H` RAM ticks per processor the padded sort fits in this many incident bit positions,
uniformly in the positive team size. The two initial padding operations are both included. -/
theorem bitPort_card_le_logWidth {r n H : ℕ} (hr : 0 < r) (hn : 0 < n) (hH : 0 < H)
    (j : Fin r) (w : ℕ) :
    Fintype.card (BitPort hr j (Nat.clog 2 H) w) ≤
      192 * H * w * TeamScales.logWidth r n ^ 2 := by
  let L := TeamScales.logWidth r n
  have hd : Nat.clog 2 r + 1 ≤ L := siteBits_le hr hn
  have hl : 1 ≤ L^2 := Nat.one_le_pow _ _ (by omega)
  have hc : (Nat.clog 2 r + 1).choose 2 ≤ L^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hd (by omega))
  have hs : 16 * w ≤ 16 * H * w * L^2 :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 16 hH)).trans
      (Nat.le_mul_of_pos_right _ hl)
  have hb := Nat.mul_le_mul
    (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 40 (padding_lt_twice hH).le)) hc
  rw [Fintype.card_prod, Fintype.card_fin, RAMLayout.width_eq]
  calc
    _ ≤ 2 * (16 * H * w * L^2 + 40 * (2*H) * w * L^2) :=
      Nat.mul_le_mul (owned_card_le hr j) (Nat.add_le_add hs hb)
    _ = _ := by dsimp [L]; ring

/-- The actual bit positions for sorter exchanges and list boundaries occupy `o(n)` bits,
uniformly for every team of at most `2^(n^ω)` processors. The exponent `D` specifies the
word length, and one choice of `ω` works for every requested constant factor `c`. -/
theorem eventually_bitPorts (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (r : ℕ) (hr : 0 < r), (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ∀ j : Fin r,
      c * Fintype.card (BitPort hr j (Nat.clog 2 (TeamScales.block ξ n))
        (TeamScales.logWidth r n ^ D)) ≤ n := by
  obtain ⟨ω, hω, hsmall⟩ := TeamScales.eventually_sorting_links (D + 2) hξ
  refine ⟨ω, hω, fun c => ?_⟩
  filter_upwards [hsmall (c * 192), Filter.eventually_ge_atTop 1] with n hbudget hn
  intro r hr hmax j
  have hH : 0 < TeamScales.block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ)) (show 0 ≤ 1 - ξ / 3 by linarith)
  refine (Nat.mul_le_mul_left c (bitPort_card_le_logWidth hr hn hH j _)).trans ?_
  simpa only [pow_add, Nat.mul_assoc] using hbudget r hr hmax

section BoundaryChecks

open TeamRecords

variable {Word : Type*} [Zero Word]

/-- Predecessor scan on physical slots. A padding slot clears the predecessor. -/
def scanSlots (previous : Option (Record Word)) : List (Slot Word) → Prop
  | [] => True
  | ⟨none⟩ :: rest => scanSlots none rest
  | ⟨some r⟩ :: rest => NeighborCheck previous [r] ∧ scanSlots (some r) rest

private theorem scan_append (xs ys : List (Slot Word)) (previous : Option (Record Word)) :
    scanSlots previous (xs ++ ys) ↔
      scanSlots previous xs ∧ scanSlots ((xs.getLast?.map Slot.record).getD previous) ys := by
  induction xs generalizing previous with
  | nil => simp [scanSlots]
  | cons s ss ih =>
    rcases s with ⟨_ | r⟩ <;> rw [List.cons_append, scanSlots, scanSlots, ih] <;>
      simp [List.getLast?_cons, and_assoc]

private theorem scan_sorted [LinearOrder Word] (xs : List (Slot Word))
    (hs : xs.Pairwise (· ≤ ·)) (previous : Option (Record Word)) :
    scanSlots previous xs ↔ NeighborCheck previous (xs.filterMap Slot.record) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    rcases s with ⟨_ | r⟩
    · have hempty : ss.filterMap Slot.record = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        obtain ⟨⟨t⟩, ht, hrec⟩ := List.mem_filterMap.mp hr
        change t = some r at hrec
        subst t
        have bad := hh ⟨some r⟩ ht
        change Slot.code ⟨none⟩ ≤ Slot.code ⟨some r⟩ at bad
        exact (WithTop.coe_lt_top (toLex (toLex (r.address, r.tick), toLex (r.before, r.after)))).not_ge bad
      rw [scanSlots, ih ht, List.filterMap_cons_none (by rfl), hempty]
      rfl
    · simp [scanSlots, NeighborCheck, ih ht]

/-- One shared predecessor record on each boundary between successive sorted blocks. -/
abbrev Boundary (S : ℕ) (Word : Type*) := Fin (S - 1) → Option (Record Word)

omit [Zero Word] in
private def receive {S : ℕ} (initial : Option (Record Word)) (sent : Boundary S Word) :
    Fin S → Option (Record Word)
  | ⟨0, _⟩ => initial
  | ⟨k + 1, _⟩ => sent ⟨k, by omega⟩

omit [Zero Word] in
private def endSlot {B : ℕ} (hB : 0 < B) (row : Fin B → Slot Word) : Option (Record Word) :=
  (row ⟨B - 1, by omega⟩).record

omit [Zero Word] in
private def boundaryMessages {S B : ℕ} (hB : 0 < B)
    (rows : Fin S → Fin B → Slot Word) : Boundary S Word :=
  fun i => endSlot hB (rows ⟨i.val, by have := i.isLt; omega⟩)

/-- Each local validator checks the physical final slot sent to its successor, and scans
its own slots using the incoming predecessor. At the first block the predecessor is empty. -/
def BoundaryAt {S B : ℕ} (hB : 0 < B) (sent : Boundary S Word)
    (v : Fin S) (row : Fin B → Slot Word) : Prop :=
  scanSlots (receive none sent v) (List.ofFn row) ∧
    ∀ hv : v.val + 1 < S, sent ⟨v.val, by omega⟩ = endSlot hB row

private theorem scanRows {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    (previous : Option (Record Word)) :
    scanSlots previous (List.ofFn fun v => List.ofFn (rows v)).flatten ↔
      ∀ v, scanSlots (receive previous (boundaryMessages hB rows) v) (List.ofFn (rows v)) := by
  induction S generalizing previous with
  | zero => simp [scanSlots]
  | succ S ih =>
    let tail := fun v : Fin S => rows v.succ
    have hl : ((List.ofFn (rows 0)).getLast?.map Slot.record).getD previous =
        endSlot hB (rows 0) := by
      have hne : List.ofFn (rows 0) ≠ [] := mt List.ofFn_eq_nil_iff.mp hB.ne'
      rw [List.getLast?_eq_some_getLast hne, List.getLast_ofFn]
      rfl
    rw [List.ofFn_succ, List.flatten_cons, scan_append, hl, ih tail, Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun v => ?_)
    rcases v with ⟨k, hk⟩
    cases k <;> rfl

private theorem boundaryAt_iff {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    (sent : Boundary S Word) :
    (∀ v, BoundaryAt hB sent v (rows v)) ↔
      sent = boundaryMessages hB rows ∧ scanSlots none (List.ofFn fun v => List.ofFn (rows v)).flatten := by
  constructor
  · intro hc
    have he : sent = boundaryMessages hB rows := by
      funext i
      have hi := i.isLt
      exact (hc ⟨i.val, by omega⟩).2 (show i.val + 1 < S by omega)
    subst sent
    exact ⟨rfl, (scanRows hB rows none).mpr fun v => (hc v).1⟩
  · rintro ⟨rfl, hc⟩ v
    exact ⟨(scanRows hB rows none).mp hc v, fun _ => rfl⟩

/-- All locally accepted boundary assignments on the same blocks agree, since each
interior outgoing field is checked against its sender's final physical slot. -/
theorem boundary_ext {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    {sent other : Boundary S Word} (hs : ∀ v, BoundaryAt hB sent v (rows v))
    (ho : ∀ v, BoundaryAt hB other v (rows v)) : sent = other :=
  ((boundaryAt_iff hB rows sent).mp hs).1.trans ((boundaryAt_iff hB rows other).mp ho).1.symm

/-- A single boundary-record assignment passes all local checks exactly when the
claimed chronological records agree with actual RAM execution. This also covers the
singleton team whose sole block has no outgoing predecessor field. -/
theorem existsUnique_boundary_iff_transcript {r h : ℕ} (hr : 0 < r) [LinearOrder Word]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h (Slot Word))
    (x : ℕ → Slot Word) (hc : ∀ j, ChecksAt hr sends x j)
    {es : List (Access Word)} {rs : List (Record Word)}
    (he : Matches es rs) (ht : Timed es)
    (hp : rs.Perm ((List.ofFn (block (h + Nat.clog 2 r) 0 x)).filterMap Slot.record)) :
    (∃! sent : Boundary (2 ^ Nat.clog 2 r) Word, ∀ j, ∀ v : Owned hr j,
      BoundaryAt (Nat.two_pow_pos h) sent v.val (replay v.val _
        (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val.val x))) ↔
      rs = transcript (fun _ => 0) es := by
  let rows := fun v : Fin (2 ^ Nat.clog 2 r) => replay v _
    (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val x)
  let flat := (List.ofFn fun v => List.ofFn (rows v)).flatten
  have sorted : flat.Pairwise (· ≤ ·) := by
    dsimp only [flat, rows]
    rw [flatten_replay hr sends x hc]
    exact List.pairwise_ofFn.mpr fun _ _ hij => sort_monotone _ _ hij.le
  have hscan : scanSlots none flat ↔ rs = transcript (fun _ => 0) es :=
    (scan_sorted flat sorted none).trans (replayCheck_iff_transcript hr sends x hc he ht hp)
  have checksIff (sent : Boundary (2 ^ Nat.clog 2 r) Word) :
      (∀ j, ∀ v : Owned hr j, BoundaryAt (Nat.two_pow_pos h) sent v.val (rows v.val)) ↔
        sent = boundaryMessages (Nat.two_pow_pos h) rows ∧ scanSlots none flat :=
    (show (∀ j, ∀ v : Owned hr j, BoundaryAt (Nat.two_pow_pos h) sent v.val (rows v.val)) ↔
        ∀ v, BoundaryAt (Nat.two_pow_pos h) sent v (rows v) from
      ⟨fun hv v => hv (owner hr v) ⟨v, rfl⟩, fun hv _ v => hv v.val⟩).trans (boundaryAt_iff ..)
  constructor
  · rintro ⟨sent, hs, _⟩
    exact hscan.mp ((checksIff sent).mp hs).2
  · intro hactual
    exact ⟨boundaryMessages _ rows, (checksIff _).mpr ⟨rfl, hscan.mpr hactual⟩,
      fun sent hs => ((checksIff sent).mp hs).1⟩

end BoundaryChecks

end TeamSorting

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamTranscript.lean
section

/-!
# Weighted RAM histories in processor teams

In §7.2 of *An explicit VNP family requires superpolynomial border circuit size
over every field*, an ordinary instruction can access at most one word and a
local subroutine can read a consecutive interval. Fixing a path fixes these
operations, their private choices and their weights. The greedy processor
boundaries, guessed words and physical sorting messages are then uniquely
recoverable from their local checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTranscript

open Filter VPVNP

/-- Memory action specified by a path at one instruction. Ordinary instructions can
omit the probe, read its address, or write a new value. A subroutine reads a burst. -/
inductive Action (Word : Type*) where
  | ordinary (probe : Option (ℕ × Option Word))
  | burst (start length : ℕ)

variable {Word A : Type*}

/-- Extra ticks charged for subroutine input. -/
def Action.extra : Action Word → ℕ
  | .ordinary _ => 0
  | .burst _ q => q

/-- Records emitted by an instruction starting at a given tick. -/
def Action.accesses (t : ℕ) : Action Word → List (TeamRecords.Access Word)
  | .ordinary none => []
  | .ordinary (some (a, v)) => [⟨a, t, v⟩]
  | .burst a q => TeamRecords.readBurst a t q

private theorem burst_bounds (a t q : ℕ) :
    let es := TeamRecords.readBurst (Word := Word) a t q
    es.length = q ∧ es.Pairwise (fun e f => e.tick < f.tick) ∧
      ∀ e ∈ es, t ≤ e.tick ∧ e.tick < t + q := by
  induction q generalizing a t with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    obtain ⟨hlen, hp, hb⟩ := ih (a + 1) (t + 1)
    simp only [TeamRecords.readBurst, List.length_cons, hlen, List.pairwise_cons, true_and]
    refine ⟨⟨fun e he => (hb e he).1, hp⟩, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have := hb e he; omega

private theorem action_bounds (t : ℕ) (x : Action Word) :
    (x.accesses t).length ≤ 1 + x.extra ∧
    (x.accesses t).Pairwise (fun e f => e.tick < f.tick) ∧
    ∀ e ∈ x.accesses t, t ≤ e.tick ∧ e.tick < t + (1 + x.extra) := by
  cases x with
  | ordinary p =>
    cases p with
    | none => simp [Action.accesses, Action.extra]
    | some p => obtain ⟨a, v⟩ := p; simp [Action.accesses, Action.extra]
  | burst a q =>
    obtain ⟨hlen, hp, hb⟩ := burst_bounds (Word := Word) a t q
    refine ⟨by simp [Action.accesses, Action.extra, hlen], hp, ?_⟩
    intro e he
    have ⟨hlo, hhi⟩ := hb e he
    exact ⟨hlo, by simp only [Action.extra]; omega⟩

/-- Chronological probes of a path, with the actual one-plus-burst tick charges. -/
def probes (action : A → Action Word) : ℕ → List A → List (TeamRecords.Access Word)
  | _, [] => []
  | t, x :: xs => (action x).accesses t ++ probes action (t + (1 + (action x).extra)) xs

/-- A path produces at most one record per charged tick. Its occupied slots are
strictly increasing in time, including when consecutive instructions share an address. -/
theorem probes_spec (action : A → Action Word) (t : ℕ) (xs : List A) :
    let es := probes action t xs
    es.length ≤ RAMBuckets.cost (fun x => (action x).extra) xs ∧
      es.Pairwise (fun e f => e.tick < f.tick) ∧ ∀ e ∈ es, t ≤ e.tick := by
  induction xs generalizing t with
  | nil => simp [probes, RAMBuckets.cost]
  | cons x xs ih =>
    have ⟨hlen, horder, htime⟩ := action_bounds t (action x)
    have ⟨hrest, horder', htime'⟩ := ih (t + (1 + (action x).extra))
    simp only [probes, List.length_append, RAMBuckets.cost, List.pairwise_append]
    refine ⟨Nat.add_le_add hlen hrest, ⟨horder, horder', fun e he f hf =>
      (htime e he).2.trans_le (htime' f hf)⟩, ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (htime e he).1
    · exact (Nat.le_add_right ..).trans (htime' _ he)

/-- All prescribed inputs are written at time zero. Logical instructions start at one. -/
def accesses (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    List (TeamRecords.Access Word) := TeamRecords.initialization S header ++ probes action 1 xs

/-- The chronology required by the adjacent-record test follows from the path clock. -/
theorem accesses_timed (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    TeamRecords.Timed (accesses action S header xs) := by
  have ⟨_, ho, hpos⟩ := probes_spec action 1 xs
  apply TeamRecords.timed_initialization _ hpos
  exact List.pairwise_map.mpr (ho.imp fun h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

/-- For all sufficiently large lengths the processor boundary tests uniquely split
every admissible path, uniformly over positive team sizes. -/
theorem eventually_unique_blocks {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    (action : A → Action Word) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ xs : List A,
      (∀ x ∈ xs, (action x).extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun x => (action x).extra) xs ≤ TeamScales.ticks ξ r n →
      ∃! bs : List (List A), bs.length = r ∧ bs.flatten = xs ∧
        Team.ValidBlocks (fun x => (action x).extra) (TeamScales.block ξ n) bs := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr xs bounded ht
  exact Team.existsUnique_teamBlocks _ _ _ _ _ bounded (ht.trans (hcap _ hr).le)

/-- At most three blocks of initialization plus one block of genuine instruction records
suffice for the initial sorting array. -/
theorem accesses_length_le {ξ : ℝ} {r n S : ℕ} (action : A → Action Word) (header : ℕ → Word)
    (xs : List A) (hi : S ≤ r * (3 * TeamScales.block ξ n))
    (ht : RAMBuckets.cost (fun x => (action x).extra) xs ≤ r * TeamScales.block ξ n) :
    (accesses action S header xs).length ≤
      2 ^ (Nat.clog 2 (4 * TeamScales.block ξ n) + Nat.clog 2 r) := by
  have hp := (probes_spec action 1 xs).1
  rw [accesses, List.length_append, TeamRecords.initialization, List.length_map, List.length_range]
  calc
    _ ≤ r * (3 * TeamScales.block ξ n) + r * TeamScales.block ξ n := Nat.add_le_add hi (hp.trans ht)
    _ = (4 * TeamScales.block ξ n) * r := by ring
    _ ≤ 2 ^ Nat.clog 2 (4 * TeamScales.block ξ n) * 2 ^ Nat.clog 2 r :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
    _ = _ := (Nat.pow_add ..).symm


private def padded (rs : List (TeamRecords.Record Word)) (N : ℕ) : List (TeamRecords.Slot Word) :=
  rs.map (fun r => ⟨some r⟩) ++ List.replicate (N - rs.length) ⟨none⟩

/-- A placement of the chronological records into physical input slots. The permutation
allows local initialization and execution records to occupy consecutive slots at their owner. -/
def slotInput {b : ℕ} (place : Equiv.Perm (Fin (2 ^ b))) (rs : List (TeamRecords.Record Word))
    (i : ℕ) : TeamRecords.Slot Word :=
  if hi : i < 2 ^ b then ((padded rs (2 ^ b))[(place ⟨i, hi⟩).val]?).getD ⟨none⟩ else ⟨none⟩

private theorem slotInput_perm {b : ℕ} (place : Equiv.Perm (Fin (2 ^ b)))
    (rs : List (TeamRecords.Record Word)) (hfit : rs.length ≤ 2 ^ b) :
    rs.Perm ((List.ofFn (RAMSort.block b 0 (slotInput place rs))).filterMap TeamRecords.Slot.record) := by
  let p := padded rs (2 ^ b)
  have hlen : p.length = 2 ^ b := by simp [p, padded, Nat.add_sub_cancel' hfit]
  let f (i : Fin (2 ^ b)) := p[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : List.ofFn f = p := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj; simp [f]
  have hblock : RAMSort.block b 0 (slotInput place rs) = f ∘ place := by
    funext i
    have hpos : (place i).val < p.length := by rw [hlen]; exact (place i).isLt
    simp [RAMSort.block, slotInput, i.isLt, f, p, List.getElem?_eq_getElem (l := p) hpos]
  rw [hblock]
  have hp := ((place.ofFn_comp_perm f).symm).filterMap TeamRecords.Slot.record
  simpa only [hf, p, padded, List.filterMap_append, List.filterMap_map,
    Function.comp_def, List.filterMap_some, List.filterMap_replicate, List.append_nil] using hp

/-- A typed history records all processor chunks, the four-word chronological
transcript, and the actual cross-block messages of the Batcher network. -/
structure History (A Word : Type*) (r h : ℕ) where
  /-- Instructions and their chosen private data at each processor. -/
  chunks : List (List A)
  /-- Chronological records, including time-zero initialization. -/
  records : List (TeamRecords.Record Word)
  /-- Data sent by a block on each cross-block comparison layer. -/
  sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → RAMSort.Wires h (TeamRecords.Slot Word)
  /-- Record sent across each boundary between two adjacent sorted blocks. -/
  boundary : TeamSorting.Boundary (2 ^ Nat.clog 2 r) Word

/-- The local replays test their own adjacent words and the predecessor record on
each incoming boundary. The outgoing value is the final record of the local block. -/
def History.Boundaries [LinearOrder Word] [Zero Word] {r h : ℕ} (t : History A Word r h)
    (hr : 0 < r) (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) : Prop :=
  ∀ j, ∀ v : TeamSorting.Owned hr j, TeamSorting.BoundaryAt (Nat.two_pow_pos h) t.boundary v.val
    (RAMSort.replay v.val _ (RAMSort.physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ t.sends)
      (RAMSort.block h v.val.val (slotInput place t.records)))

/-- The processor stop rule, local instruction fields, cross-block sends and neighboring
word comparisons that must pass for the path `xs`. -/
def History.Valid [LinearOrder Word] [Zero Word] {r h : ℕ} (t : History A Word r h)
    (hr : 0 < r) (H : ℕ) (action : A → Action Word) (S : ℕ) (header : ℕ → Word)
    (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) (xs : List A) : Prop :=
  t.chunks.length = r ∧ t.chunks.flatten = xs ∧ Team.ValidBlocks (fun x => (action x).extra) H t.chunks ∧
  TeamRecords.Matches (accesses action S header xs) t.records ∧
  (∀ j, TeamSorting.ChecksAt hr t.sends (slotInput place t.records) j) ∧
  t.Boundaries hr place

/-- Product of the path weights recorded locally by the processors, in processor order. -/
def History.weight {M : Type*} [Monoid M] {r h : ℕ} (t : History A Word r h) (w : A → M) : M :=
  (t.chunks.map fun chunk => (chunk.map w).prod).prod

/-- All local multiplications retain the weight of the global chronological path. -/
theorem History.Valid.weight_eq {M : Type*} [Monoid M] [LinearOrder Word] [Zero Word] {r h H S : ℕ}
    {t : History A Word r h} {hr : 0 < r} {action : A → Action Word} {header : ℕ → Word}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))} {xs : List A}
    (valid : t.Valid hr H action S header place xs) (w : A → M) :
    t.weight w = (xs.map w).prod := Team.prod_block_weights w valid.2.1

/-- Passing the local boundary and send tests forces the global chronological memory
record, including the guessed old words at store instructions. -/
theorem History.Valid.records_eq [LinearOrder Word] [Zero Word] {r h H S : ℕ}
    {t : History A Word r h} {hr : 0 < r} {action : A → Action Word} {header : ℕ → Word}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))} {xs : List A}
    (valid : t.Valid hr H action S header place xs)
    (fit : (accesses action S header xs).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    t.records = TeamRecords.transcript (fun _ => 0) (accesses action S header xs) := by
  obtain ⟨_, _, _, hm, hs, hb⟩ := valid
  apply (TeamSorting.existsUnique_boundary_iff_transcript hr t.sends _ hs hm (accesses_timed ..)
    (slotInput_perm place t.records (hm.length_eq ▸ fit))).mp
  refine ⟨t.boundary, hb, fun other ho => ?_⟩
  exact TeamSorting.boundary_ext (Nat.two_pow_pos h) _
    (fun v => ho (TeamSorting.owner hr v) ⟨v, rfl⟩) (fun v => hb (TeamSorting.owner hr v) ⟨v, rfl⟩)

/-- Below the effective tick capacity, a path has one accepted typed history at every
fixed physical placement of its records. Neither old words nor sorting sends contribute
additional path multiplicity. -/
theorem existsUnique_history [LinearOrder Word] [Zero Word] {r : ℕ} (hr : 0 < r)
    (h H maxBurst : ℕ) (action : A → Action Word) (S : ℕ) (header : ℕ → Word)
    (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) (xs : List A)
    (bounded : ∀ x ∈ xs, (action x).extra ≤ maxBurst)
    (cap : RAMBuckets.cost (fun x => (action x).extra) xs ≤ r * (H - maxBurst))
    (fit : (accesses action S header xs).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    ∃! t : History A Word r h, t.Valid hr H action S header place xs := by
  obtain ⟨bs, hb, hub⟩ := Team.existsUnique_teamBlocks _ H maxBurst r xs bounded cap
  let es := accesses action S header xs
  let rs := TeamRecords.transcript (fun _ => 0) es
  have hm : TeamRecords.Matches es rs := TeamRecords.matches_transcript ..
  have ht : TeamRecords.Timed es := accesses_timed ..
  obtain ⟨ss, hs, hus⟩ := TeamSorting.existsUnique_sends hr h (slotInput place rs)
  have hp := slotInput_perm place rs (hm.length_eq ▸ fit)
  obtain ⟨boundary, hboundary, unique_boundary⟩ :=
    (TeamSorting.existsUnique_boundary_iff_transcript hr ss _ hs hm ht hp).mpr rfl
  let t : History A Word r h := ⟨bs, rs, ss, boundary⟩
  refine ⟨t, ⟨hb.1, hb.2.1, hb.2.2, hm, hs, hboundary⟩, ?_⟩
  intro t' hv
  obtain ⟨bs', rs', ss', boundary'⟩ := t'
  obtain rfl : rs' = rs := hv.records_eq fit
  obtain ⟨hn', hf', hb', _, hs', hc'⟩ := hv
  obtain rfl : bs' = bs := hub bs' ⟨hn', hf', hb'⟩
  obtain rfl := hus ss' hs'
  obtain rfl := unique_boundary boundary' hc'
  rfl

/-- Quantitative, weight-preserving transcript extension at the exact tick cutoff of
Lemma 7.1, uniformly in team size. The prescribed initialization field can include the
literal, exterior links and optional second pin field (at most `3H` bits per processor). -/
theorem eventually_unique_weighted_history {M : Type*} [Monoid M] [LinearOrder Word] [Zero Word]
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) (action : A → Action Word) (w : A → M) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ S : ℕ, S ≤ r * (3 * TeamScales.block ξ n) →
      ∀ (header : ℕ → Word) (xs : List A),
      (∀ x ∈ xs, (action x).extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun x => (action x).extra) xs ≤ TeamScales.ticks ξ r n →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r))), ∃! t : History A Word r h,
        t.Valid hr (TeamScales.block ξ n) action S header place xs ∧ t.weight w = (xs.map w).prod := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr S hi header xs bounded ht h place
  have hc := ht.trans (hcap r hr).le
  have hp := accesses_length_le action header xs hi (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨t, hv, hu⟩ := existsUnique_history hr h _ _ action S header place xs bounded hc hp
  exact ⟨t, ⟨hv, hv.weight_eq w⟩, fun t' ht' => hu t' ht'.1⟩

end TeamTranscript

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamRAM.lean
section

/-!
# Adaptive shared-memory instructions and signed paths

A control state in §7.2 contains the program counter and registers. It determines
the next instruction and its address before a probe. A load can choose its next
state from the retrieved word. A private routine reads a consecutive interval,
uses its own branch choices, and returns only its path contribution. This module
relates native execution to local guessed-word runs on these instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRAM

open VPVNP
open VPVNP.BurstRAM (Word Memory)

variable {w : ℕ} {S : Type*}

/-- The integer contribution returned by a subroutine or ordinary sign instruction. -/
inductive Sign where
  | plus | minus | zero
  deriving DecidableEq

/-- Coefficient weight of a single local choice. -/
def Sign.value : Sign → ℤ
  | .plus => 1
  | .minus => -1
  | .zero => 0

/-- A decoded instruction at the current register state. Arithmetic, comparisons and
shifts give a local transition or rejection. An out-of-range burst rejects. Only the
sign is returned from its private run, indexed by the exact binary choices it consumes. -/
inductive Instr (w : ℕ) (S : Type*) where
  | accept | reject
  | localStep (next : S) (sign : Sign)
  | choose (next : Bool → S)
  | load (address : Word w) (next : Word w → S)
  | store (address value : Word w) (next : S)
  | call (address : Word w) (length : ℕ) (run : List (Word w) → List Bool → Option Sign) (next : S)

/-- Persistent external memory operations visible to the distributed validators. -/
def Instr.action : Instr w S → Option (TeamTranscript.Action (Word w))
  | .accept | .reject => none
  | .localStep .. | .choose .. => some (.ordinary none)
  | .load a _ => some (.ordinary (some (a.val, none)))
  | .store a v _ => some (.ordinary (some (a.val, some v)))
  | .call a q _ _ => if a.val + q ≤ 2 ^ w then some (.burst a.val q) else none

/-- Local state and path weight after the claimed probe values and private choices.
Unused choices at deterministic instructions are rejected. A store's previous
word contributes only to its memory record. -/
def Instr.advance : Instr w S → List Bool → List (Word w) → Option (S × Sign)
  | .localStep next sign, [], [] => some (next, sign)
  | .choose next, [b], [] => some (next b, .plus)
  | .load _ next, [], [v] => some (next v, .plus)
  | .store _ _ next, [], [_] => some (next, .plus)
  | .call _ q run next, bits, vs => if vs.length = q then (run vs bits).map (next, ·) else none
  | _, _, _ => none

/-- Old words at the accessed addresses, before executing the instruction. -/
def previous (m : Memory w) : TeamTranscript.Action (Word w) → List (Word w)
  | .ordinary none => []
  | .ordinary (some (a, _)) => [m a]
  | .burst a q => List.ofFn (fun i : Fin q => m (a + i.val))

/-- Only a store changes persistent memory. Consecutive subroutine reads are private input. -/
def afterAction (m : Memory w) : TeamTranscript.Action (Word w) → Memory w
  | .ordinary (some (a, some v)) => Function.update m a v
  | _ => m

/-- A path step retains its branch identity even if another choice yields the same state. -/
structure Event (w : ℕ) where
  /-- External action fetched before the read. -/
  action : TeamTranscript.Action (Word w)
  /-- Claimed previous words, in address order for a burst. -/
  old : List (Word w)
  /-- Exact binary choices consumed by this instruction or its private routine. -/
  choices : List Bool
  /-- Local signed contribution. -/
  sign : Sign

/-- Native execution on the true external memory. The choice tape has one block per
executed instruction, including empty blocks for deterministic transitions. -/
def execute (P : S → Instr w S) : S → Memory w → List (List Bool) → Option (List (Event w))
  | s, _, [] => match P s with | .accept => some [] | _ => none
  | s, m, bits :: rest =>
    match (P s).action with
    | none => none
    | some act =>
      match (P s).advance bits (previous m act) with
      | none => none
      | some (next, sign) => (execute P next (afterAction m act) rest).map fun tail =>
        ⟨act, previous m act, bits, sign⟩ :: tail

/-- Local instruction execution can use guessed words. The fetched action still depends
on the state reached by every preceding branch, read and register update. -/
def Local (P : S → Instr w S) : S → List (Event w) → Prop
  | s, [] => P s = .accept
  | s, e :: es => (P s).action = some e.action ∧
    ∃ next, (P s).advance e.choices e.old = some (next, e.sign) ∧ Local P next es

/-- The previous-word claims agree with chronological shared-memory execution. -/
def Correct (m : Memory w) : List (Event w) → Prop
  | [] => True
  | e :: es => e.old = previous m e.action ∧ Correct (afterAction m e.action) es

/-- Native accepting paths give locally valid transitions, true old words, and exactly
the original choice tape (including the private choices at each call). -/
theorem execute_spec {P : S → Instr w S} {s : S} {m : Memory w} {bits : List (List Bool)}
    {es : List (Event w)} (h : execute P s m bits = some es) :
    Local P s es ∧ Correct m es ∧ es.map Event.choices = bits := by
  induction bits generalizing s m es with
  | nil =>
    cases hp : P s <;> simp [execute, hp] at h
    subst es
    exact ⟨hp, trivial, rfl⟩
  | cons b bs ih =>
    cases ha : (P s).action with
    | none => simp [execute, ha] at h
    | some act =>
      cases hn : (P s).advance b (previous m act) with
      | none => simp [execute, ha, hn] at h
      | some step =>
        obtain ⟨next, sign⟩ := step
        cases ht : execute P next (afterAction m act) bs with
        | none => simp [execute, ha, hn, ht] at h
        | some tail =>
          simp [execute, ha, hn, ht] at h
          subst es
          obtain ⟨hl, hc, hb⟩ := ih ht
          exact ⟨⟨ha, next, hn, hl⟩, ⟨rfl, hc⟩, congrArg (b :: ·) hb⟩

/-- Once the local words have been checked, instruction replay recovers the native
accepting path with its private choice identities. -/
theorem execute_iff {P : S → Instr w S} {s : S} {m : Memory w} {bits : List (List Bool)}
    {es : List (Event w)} : execute P s m bits = some es ↔
      Local P s es ∧ Correct m es ∧ es.map Event.choices = bits := by
  refine ⟨execute_spec, ?_⟩
  rintro ⟨hl, hc, rfl⟩
  induction es generalizing s m with
  | nil => simp [execute, (show P s = .accept from hl)]
  | cons e es ih =>
    obtain ⟨ha, next, hn, hl'⟩ := hl
    obtain ⟨he, hc'⟩ := hc
    rcases e with ⟨act, vs, bits, sign⟩
    change vs = previous m act at he
    subst vs
    simp [execute, ha, hn, ih hl' hc']

/-- Read the claimed old words out of each instruction's portion of a chronological record
array. No previous-word claim can be dropped even when the instruction writes. -/
def Claims : ℕ → List (Event w) → List (TeamRecords.Record (Word w)) → Prop
  | _, [], rs => rs = []
  | t, e :: es, rs =>
    let k := (e.action.accesses t).length
    (rs.take k).map TeamRecords.Record.before = e.old ∧
      Claims (t + (1 + e.action.extra)) es (rs.drop k)

private theorem transcript_action (m : Memory w) (t : ℕ) (act : TeamTranscript.Action (Word w))
    (tail : List (TeamRecords.Access (Word w))) :
    ∃ rs : List (TeamRecords.Record (Word w)), rs.length = (act.accesses t).length ∧
      rs.map TeamRecords.Record.before = previous m act ∧
      TeamRecords.transcript m (act.accesses t ++ tail) =
        rs ++ TeamRecords.transcript (afterAction m act) tail := by
  cases act with
  | ordinary p =>
    cases p with
    | none => exact ⟨[], rfl, rfl, rfl⟩
    | some p =>
      obtain ⟨a, v⟩ := p
      cases v with
      | none =>
        refine ⟨[⟨a, t, m a, m a⟩], rfl, rfl, ?_⟩
        simp [TeamTranscript.Action.accesses, TeamRecords.transcript, TeamRecords.Access.record,
          afterAction, Function.update_eq_self]
      | some v => exact ⟨[⟨a, t, m a, v⟩], rfl, rfl, rfl⟩
  | burst a q =>
    refine ⟨_, ?_, ?_, TeamRecords.transcript_readBurst m a t q tail⟩
    · simp only [List.length_ofFn, TeamTranscript.Action.accesses]
      induction q generalizing a t with
      | zero => rfl
      | succ q ih => simp [TeamRecords.readBurst, ← ih]
    · rw [List.map_ofFn]; rfl

/-- Testing the fetched old-word lists against the canonical records recovers exactly
the adaptive chronological memory condition. -/
theorem claims_transcript_iff (m : Memory w) (t : ℕ) (es : List (Event w)) :
    Claims t es (TeamRecords.transcript m (TeamTranscript.probes Event.action t es)) ↔ Correct m es := by
  induction es generalizing t m with
  | nil => simp [Claims, Correct, TeamTranscript.probes, TeamRecords.transcript]
  | cons e es ih =>
    obtain ⟨rs, hlen, hwords, heq⟩ := transcript_action m t e.action
      (TeamTranscript.probes Event.action (t + (1 + e.action.extra)) es)
    simp only [TeamTranscript.probes, Claims, Correct, heq, ← hlen,
      List.take_left, List.drop_left, hwords, ih, eq_comm]


/-- The only old-word claims passing the local sorted checks are the actual ones,
including at loads which determine future register states and memory addresses. -/
theorem claims_of_history_iff {r h H I : ℕ} {hr : 0 < r} {header : ℕ → Word w}
    {es : List (Event w)} {t : TeamTranscript.History (Event w) (Word w) r h}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))}
    (hv : t.Valid hr H Event.action I header place es)
    (fit : (TeamTranscript.accesses Event.action I header es).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    Claims 1 es (t.records.drop I) ↔ Correct (RAMMemory.initialMemory I header) es := by
  rw [hv.records_eq fit, TeamTranscript.accesses, TeamRecords.transcript_initialization]
  let init := (List.range I).map (fun a => (⟨a, 0, 0, header a⟩ : TeamRecords.Record (Word w)))
  change Claims 1 es ((init ++ _).drop I) ↔ _
  have hlen : init.length = I := by simp [init]
  rw [← hlen, List.drop_left, hlen]
  exact claims_transcript_iff ..

/-- Native execution and local validation have the same signed paths at the team tick bound.
A valid local history determines every guessed word and every sorting and boundary message.
Conversely each native path extends uniquely, retaining its exact ordinary and private
choice tapes and the product of its signed contributions. -/
theorem eventually_execute_iff {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    (P : S → Instr w S) (start : S) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ I : ℕ, I ≤ r * (3 * TeamScales.block ξ n) →
      ∀ (header : ℕ → Word w) (es : List (Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun e => e.action.extra) es ≤ TeamScales.ticks ξ r n →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r))),
        execute P start (RAMMemory.initialMemory I header) bits = some es ↔
          ∃! t : TeamTranscript.History (Event w) (Word w) r h,
            t.Valid hr (TeamScales.block ξ n) Event.action I header place es ∧
            Local P start es ∧ Claims 1 es (t.records.drop I) ∧ es.map Event.choices = bits ∧
            t.weight (Sign.value ∘ Event.sign) = (es.map (Sign.value ∘ Event.sign)).prod := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr I hi header es bits bounded ht h place
  have hc := ht.trans (hcap r hr).le
  have fit := TeamTranscript.accesses_length_le Event.action header es hi
    (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨t, hv, hu⟩ := TeamTranscript.existsUnique_history hr h _ _ Event.action I header place es
    bounded hc fit
  constructor
  · intro he
    obtain ⟨hl, hm, hb⟩ := execute_spec he
    exact ⟨t, ⟨hv, hl, (claims_of_history_iff hv fit).mpr hm, hb, hv.weight_eq _⟩,
      fun t' ht' => hu t' ht'.1⟩
  · rintro ⟨t', ⟨hv', hl, hc', hb, _⟩, _⟩
    exact execute_iff.mpr ⟨hl, (claims_of_history_iff hv' fit).mp hc', hb⟩

end TeamRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionPaths.lean
section

/-! # Finite signed path sums of the charged team RAM

The external instruction clock bounds the number of choice blocks. The private clock
bounds the length of each block, including branches inside bursts. These two bounds
make the accepting adaptive RAM paths finite without any finiteness assumption on
the semantic state space. The choice tape determines the event list even when distinct
branch choices give the same registers and sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamRAM
open BurstRAM (Word)
open scoped BigOperators Classical

/-- The machine, initial state, and the actual consecutive word header. -/
structure MachineInput (w : ℕ) (S : Type*) where
  /-- Fixed semantic instruction table. -/
  program : S → Instr w S
  /-- Initial control and registers. -/
  start : S
  /-- Number of occupied input addresses. -/
  inputSize : ℕ
  /-- Initial data at those addresses. -/
  header : ℕ → Word w

/-- Independent resource bounds on a chronological trace. -/
structure Within {w : ℕ} (ticks burst privateClock : ℕ) (es : List (Event w)) : Prop where
  /-- Total charged ticks, one plus the burst length at each call. -/
  cost : RAMBuckets.cost (fun e => e.action.extra) es ≤ ticks
  /-- Maximum number of consecutive addressed words read by a private routine. -/
  length : ∀ e ∈ es, e.action.extra ≤ burst
  /-- Maximum number of binary transitions on any instruction's exact private tape. -/
  choices : ∀ e ∈ es, e.choices.length ≤ privateClock

variable {w : ℕ} {S : Type*}

/-- Genuine accepting paths, retaining the individual private branch strings.
Every old word comes from execution on the real mutable external memory. -/
abbrev NativePath (M : MachineInput w S) (ticks burst privateClock : ℕ) :=
  { es : List (Event w) // execute M.program M.start (RAMMemory.initialMemory M.inputSize M.header)
      (es.map Event.choices) = some es ∧ Within ticks burst privateClock es }

private abbrev Tapes (ticks clock : ℕ) :=
  { bs : List (List Bool) // bs.length ≤ ticks ∧ ∀ b ∈ bs, b.length ≤ clock }

private theorem tapesFinite (ticks clock : ℕ) : Finite (Tapes ticks clock) := by
  let Short := {b : List Bool // b.length ≤ clock}
  let : Finite Short := List.finite_length_le Bool clock
  let : Finite {bs : List Short // bs.length ≤ ticks} := List.finite_length_le Short ticks
  let code (bs : Tapes ticks clock) : {s : List Short // s.length ≤ ticks} :=
    ⟨bs.val.attachWith _ bs.property.2, List.length_attachWith.le.trans bs.property.1⟩
  apply Finite.of_injective code
  intro b c he
  apply Subtype.ext
  simpa [code,Short] using congrArg (fun s : {s : List Short // s.length ≤ ticks} => s.val.map Subtype.val) he

/-- Every accepted trace is uniquely indexed by its actual chronological choice blocks. -/
instance finiteNativePath (M : MachineInput w S) (ticks burst clock : ℕ) :
    Finite (NativePath M ticks burst clock) := by
  let := tapesFinite ticks clock
  let tape (p : NativePath M ticks burst clock) : Tapes ticks clock := ⟨p.val.map Event.choices, by
    constructor
    · rw [List.length_map]; have h := p.property.2.cost; rw [RAMBuckets.cost_eq_length_add_probes] at h; omega
    · intro b hb; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb; exact p.property.2.choices e he⟩
  apply Finite.of_injective tape
  intro p q he
  apply Subtype.ext
  have ht : p.val.map Event.choices = q.val.map Event.choices := congrArg Subtype.val he
  have hx := p.property.1
  rw [ht,q.property.1] at hx
  exact Option.some.inj hx.symm

/-- The paper's weight on an accepting path, multiplying only the actual instruction signs. -/
def pathWeight (es : List (Event w)) : ℤ := (es.map (Sign.value ∘ Event.sign)).prod

/-- Signed value of the RAM on its true shared memory up to the charged cutoff. -/
noncomputable def nativeValue (M : MachineInput w S) (ticks burst privateClock : ℕ) : ℤ :=
  letI := Fintype.ofFinite (NativePath M ticks burst privateClock)
  ∑ p : NativePath M ticks burst privateClock, pathWeight p.val

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingNetwork.lean
section

/-!
# Placed bit-cable networks with external ports

Each cable carries a word of a fixed integral width. Both endpoint tables
read the same word, and the contraction sums once over all cable words.
A vertex table can read only its incident cables and its own external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators

/-- A finite network layout in a Euclidean unit ball. Each external port is a bit bundle. -/
structure Network (D : ℕ) (P : Type*) (bits : P → ℕ) where
  /-- Local tensor sites. -/
  Site : Type
  /-- Internal cables. -/
  Edge : Type
  finiteSite : Fintype Site
  finiteEdge : Fintype Edge
  /-- Initial endpoint of an internal cable. -/
  src : Edge → Site
  /-- Final endpoint of an internal cable. -/
  dst : Edge → Site
  /-- Integral width of each internal cable. -/
  width : Edge → ℕ
  /-- Site at which an external port is attached. -/
  attach : P → Site
  /-- Euclidean position of each site. -/
  position : Site → EuclideanSpace ℝ (Fin D)
  in_ball : ∀ v, ‖position v‖ ≤ 1

attribute [instance] Network.finiteSite Network.finiteEdge

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- The bit strings on all external ports. -/
abbrev Ports (bits : P → ℕ) := ∀ p, Fin (bits p) → Bool

/-- The internal indices of a contraction, shared by the two endpoints. -/
abbrev Network.Assignment (N : Network D P bits) := ∀ e : N.Edge, Fin (N.width e) → Bool

/-- Exactly the internal and external indices visible to each local tensor. -/
abbrev Network.Tables (N : Network D P bits) (K : Type*) :=
  ∀ v : N.Site,
    (∀ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val) → Bool) →
    (∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool) → K

/-- Restrict a whole assignment to the local table at a site. -/
def Network.read {K : Type*} (N : Network D P bits) (table : N.Tables K)
    (a : N.Assignment) (x : Ports bits) (v : N.Site) : K :=
  table v (fun e => a e.val) (fun p => x p.val)

/-- The tensor computed on the external ports by summing all internal words. -/
noncomputable def Network.value {K : Type*} [CommSemiring K] (N : Network D P bits)
    (table : N.Tables K) (x : Ports bits) : K := by
  classical
  exact ∑ a : N.Assignment, ∏ v : N.Site, N.read table a x v

/-- Total width-weighted Euclidean length of the internal cables. -/
noncomputable def Network.cost (N : Network D P bits) : ℝ :=
  ∑ e : N.Edge, (N.width e : ℝ) * dist (N.position (N.src e)) (N.position (N.dst e))

/-- Fixed placements of the external ports may coincide. -/
def Network.PlacedAt (N : Network D P bits) (place : P → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ p, N.position (N.attach p) = place p

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchScalarExtension.lean
section

/-! # Specialization of a network over the integer parameter ring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open Crossing

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Apply a coefficient map to each local table entry, preserving the physical wiring. -/
def mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) : N.Tables S :=
  fun v a x => f (t v a x)

/-- The equality of formal query polynomials from Lemma 2.3 specializes in every
characteristic. Scalar extensions and parameter substitutions commute with the
full finite contraction, including shared-index summation. -/
theorem value_mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) (x : Ports bits) :
    N.value (N.mapTables f t) x = f (N.value t x) := by
  classical
  simp only [Network.value, Network.read, mapTables, map_sum, map_prod]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

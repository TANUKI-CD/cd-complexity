-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.VPVNP.StructuredStackClock
import OAI.Computability.VPVNP.RAMTapeWordSimple
import OAI.Computability.BorderVNP.RoutingMessages
import Mathlib.FieldTheory.Finite.Basic
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import OAI.Computability.VPVNP.RAMSortPulse
import Mathlib.Data.Nat.Log
import OAI.Computability.VPVNP.LinearNormalizationTower
import Mathlib.Data.Fin.VecNotation

-- OAI/Computability/BorderVNP/TeamTapeSortingRecords.lean
section

/-!
# Sorting physical read/write pairs for team probes

The named-stack memory pass checks the old word on reads. To check it on *every*
companion-paper probe, each probe is expanded into a read of its `before` field and a
write of its `after` field. They have consecutive ordinals at the same address and
logical time. Thus the existing fixed verifier checks exactly the four-word relation,
including overwrites and time-zero input initializations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMMemory RAMSort RAMSerialization

variable {w h d : ℕ}

/-- Parse bounded emitted records on the initial wires. The optional value marks padding. -/
def wire (x : ℕ → Option (WordRecord w)) (i : ℕ) : OrderedSlot (Word w) :=
  ⟨(x i).map WordRecord.record⟩

/-- All active records in the finite physical input before sorting. -/
def occupied (b : ℕ) (x : ℕ → Option (WordRecord w)) : List (RAMMemory.Record (Word w)) :=
  (List.ofFn (block b 0 (wire x))).filterMap OrderedSlot.record

/-- A four-word probe is representable if its address, doubled address with a phase bit,
and logical tick fit the physical word. The before/after payloads already have this width. -/
def ProbeFits (r : TeamRecords.Record (Word w)) : Prop :=
  2 * r.address + 1 < 2^w ∧ r.tick < 2^w

/-- The physical pair to emit into the sorting buffer for a single bounded probe. -/
def wordPair (r : TeamRecords.Record (Word w)) (hr : ProbeFits r) : List (WordRecord w) :=
  [WordRecord.ofRecord (TeamRecords.inputRecord r)
      ⟨by have := hr.1; change r.address < 2^w; omega, hr.2,
        by have := hr.1; change 2 * r.address < 2^w; omega⟩,
    WordRecord.ofRecord (TeamRecords.outputRecord r)
      ⟨by have := hr.1; change r.address < 2^w; omega, hr.2, hr.1⟩]

/-- Reading the serialized pair produces precisely the two chronological memory records. -/
theorem wordPair_decode (r : TeamRecords.Record (Word w)) (hr : ProbeFits r) :
    (wordPair r hr).map WordRecord.record = TeamRecords.pair r := rfl

/-- One extra address bit suffices for the phase ordinal of both physical records. -/
theorem doubledAddress_fits {address : ℕ} (ha : address < 2^w) :
    2*address+1 < 2^(w+1) := by rw [pow_succ]; omega

private theorem sortedFlat (x : ℕ → Option (WordRecord w)) :
    RAMBoundary.flat (sortedBlock h d (wire x)) =
      (List.ofFn (sort (h+d) true (block (h+d) 0 (wire x)))).map OrderedSlot.record := by
  let y := runPhases (h+d) (wire x)
  have eq := flatten_ofFn_blocks h d (fun i => (y i).record)
  calc
    _ = List.ofFn (block (h+d) 0 (fun i => (y i).record)) := eq
    _ = (List.ofFn (block (h+d) 0 y)).map OrderedSlot.record := by rw [List.map_ofFn]; rfl
    _ = _ := by simp only [y, block_runPhases, Nat.zero_mod, decide_true]

/-- The old bitonic memory verifier on read/write pairs accepts precisely the unique
companion-paper path transcript. Local checks also force all sorting and boundary messages. -/
theorem pairedMemory_iff_transcript (x : ℕ → Option (WordRecord w)) (m : MemoryMessages h d w)
    {es : List (TeamRecords.Access (Word w))} {rs : List (TeamRecords.Record (Word w))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied (h+d) x)) :
    (∀ v, MemoryAt m v (block h v.val (wire x))) ↔
      m = actualMemoryMessages h d (wire x) ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
  let ys := List.ofFn (sort (h+d) true (block (h+d) 0 (wire x)))
  let zs := ys.map OrderedSlot.record
  have hz : zs.Pairwise fun a b => paddedKey a ≤ paddedKey b := by
    apply List.pairwise_map.mpr
    exact List.pairwise_ofFn.mpr fun _ _ hij => paddedKey_mono (sort_monotone _ _ hij.le)
  have hperm : (rs.flatMap TeamRecords.pair).Perm (zs.filterMap id) := by
    have hs := (sort_perm (h+d) true (block (h+d) 0 (wire x))).symm.filterMap OrderedSlot.record
    simpa only [zs, ys, List.filterMap_map, Function.id_comp] using hp.trans hs
  have hchron := TeamRecords.pair_chronological (TeamRecords.chronological_of_matches he ht)
  have hzread := predecessorCheck_iff_readsCorrect hperm hchron (addressSorted_of_padded_sort hperm hchron hz)
  rw [memoryAt_iff, sortedFlat]
  exact and_congr_right' <| (paddedCheck_iff_filter hz none).trans <| hzread.trans <|
    (TeamRecords.memoryCheck_pair rs _).trans (TeamRecords.memoryCheck_iff_transcript he _)

/-- All true exchange records fit the physical words because comparisons only move complete
input slots. This includes every last-slot boundary record. -/
theorem actualFits (x : ℕ → Option (WordRecord w)) :
    (actualMemoryMessages h d (wire x)).FitsWord := by
  let P (s : OrderedSlot (Word w)) := ∀ t ∈ s.record, RecordFitsWord t
  have hx : ∀ i, P (wire x i) := by
    intro i t ht
    change (x i).map WordRecord.record = some t at ht
    obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨z.address.isLt, z.startCost.isLt, z.ordinal.isLt⟩
  exact ⟨fun l v i => actual_sortSends_preserves _ _ hx l v i,
    fun j => runPhases_preserves _ hx _⟩

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamProbeWordCast.lean
section

/-!
# Extending logical probe words to physical sorting words

The phase bit used to distinguish the two records of a probe requires one more
address bit. Zero-extending the payload and access words to this physical
width preserves every step of the logical memory execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM TeamRecords

variable {w : ℕ}

/-- Extend a little-endian logical word by one zero high bit. -/
def widen (a : Word w) : Word (w + 1) :=
  ⟨a.val, a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ w))⟩

/-- The enlarged word has exactly the old bits followed by a zero. -/
theorem wordBits_widen (a : Word w) : wordBits (widen a) = wordBits a ++ [false] := by
  apply TapeWord.eq_of_length_value
  · simp
  · simp [TapeWord.value_append, TapeWord.value_wordBits, TapeWord.value, widen]

/-- Widening preserves distinct word values. -/
theorem widen.injective : Function.Injective (widen (w := w)) :=
  fun _ _ h => Fin.ext (congrArg (fun a : Word (w + 1) => a.val) h)

/-- Change only the payload width of a four-word probe record. -/
def widenRecord (r : Record (Word w)) : Record (Word (w + 1)) :=
  ⟨r.address, r.tick, widen r.before, widen r.after⟩

/-- Zero-extend the optional write of an access. A read stays a read. -/
def widenAccess (e : Access (Word w)) : Access (Word (w + 1)) :=
  ⟨e.address, e.tick, e.write.map widen⟩

/-- Bounded logical addresses and ticks fit the physical pair, including its phase bit. -/
theorem probeFits_widenRecord (r : Record (Word w)) (ha : r.address < 2^w)
    (ht : r.tick < 2^w) : TeamTapeSorting.ProbeFits (widenRecord r) :=
  ⟨TeamTapeSorting.doubledAddress_fits ha,
   ht.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ w))⟩

private theorem widen_record (e : Access (Word w)) (a : Word w) :
    widenRecord (e.record a) = (widenAccess e).record (widen a) := by
  rcases e with ⟨_, _, write⟩
  cases write <;> rfl

/-- Widening all records agrees with executing the widened accesses from widened memory. -/
theorem widen_transcript (m : ℕ → Word w) (es : List (Access (Word w))) :
    (transcript m es).map widenRecord = transcript (widen ∘ m) (es.map widenAccess) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, transcript, ih, widen_record, Function.comp_apply]
    congr 2
    rw [Function.comp_update]
    change Function.update (widen ∘ m) e.address (widen (e.record (m e.address)).after) =
      Function.update (widen ∘ m) e.address ((widenAccess e).record (widen (m e.address))).after
    rw [← widen_record]
    rfl

/-- All four fields of the original record are recovered uniquely from the widened record. -/
theorem widenRecord_injective : Function.Injective (widenRecord (w := w)) := by
  rintro ⟨a, t, b, c⟩ ⟨a', t', b', c'⟩ h
  obtain ⟨rfl, rfl, hb, hc⟩ := Record.mk.inj h
  obtain rfl := widen.injective hb
  obtain rfl := widen.injective hc
  rfl

/-- Widening the path and its guesses preserves the local instruction checks on every probe. -/
theorem matches_widen {es : List (Access (Word w))} {rs : List (Record (Word w))}
    (h : Matches es rs) : Matches (es.map widenAccess) (rs.map widenRecord) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    refine .cons ?_ ih
    exact (congrArg widenRecord h).trans (widen_record _ _)

/-- Access extension preserves the entire sequence of timestamp-address keys. -/
theorem timed_widen_iff (es : List (Access (Word w))) :
    Timed (es.map widenAccess) ↔ Timed es := by
  simp only [Timed, List.map_map]
  rfl

/-- From initially zero memory, validity of a full probe transcript is reflected by extension. -/
theorem widen_transcript_iff (rs : List (Record (Word w))) (es : List (Access (Word w))) :
    rs.map widenRecord = transcript (fun _ => 0) (es.map widenAccess) ↔
      rs = transcript (fun _ => 0) es := by
  have hzero : widen ∘ (fun _ : ℕ => (0 : Word w)) = fun _ => 0 := rfl
  rw [← hzero, ← widen_transcript]
  exact (List.map_injective_iff.mpr widenRecord_injective).eq_iff

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSignedControl.lean
section

/-! # Physical tape controls with signed halts

A finite control may mark any accepting instruction as negative. The literal table records
that sign in the second tape's head at the halt, using the same clock and continuing commands
as the original two-tape interpreter. Distinct branch slots retain their multiplicities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTape

open VPVNP.RAMTape VPVNP.UniversalMachine Turing

variable {Q : Type*} [Fintype Q]

private noncomputable def number (start : Q) : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q start)
    ⟨0, Fintype.card_pos_iff.mpr ⟨start⟩⟩)

/-- Encode a signed halt by writing the sign symbol without moving the work head. -/
noncomputable def signedInstruction (start : Q) (negative : Bool) :
    Command Q → Instruction (Fintype.card Q)
  | .halt b => { instruction start (.halt b) with secondSymbol := if negative then 2 else 0 }
  | cmd => instruction start cmd

private noncomputable def encodeRow (start : Q) (neg : Bool) : Choices Q → Branches (Fintype.card Q)
  | .stop => .stop
  | .one a => .one (signedInstruction start neg a)
  | .two a b => .two (signedInstruction start neg a) (signedInstruction start neg b)

/-- Compile the full signed finite control into a literal two-tape program. -/
noncomputable abbrev table (start : Q) (code : Control Q) (neg : Q → Bool) : Program :=
  ⟨Fintype.card Q, List.ofFn fun i : Fin (Fintype.card Q * 9) =>
    let q := (number start).symm ⟨i.val / 9, by omega⟩
    encodeRow start (neg q) (code q ⟨i.val % 9 / 3, by omega⟩ ⟨i.val % 3, by omega⟩),
    List.length_ofFn⟩

private theorem lookup_signed (start : Q) (code : Control Q) (neg : Q → Bool) (q : Q)
    (t u : Tape Symbol) : branches (table start code neg) (running start q t u) =
      encodeRow start (neg q) (code q t.head u.head) := by
  let j := (number start q).val * 9 + t.head.val * 3 + u.head.val
  have hq := (number start q).isLt
  have hx := t.head.isLt
  have hy := u.head.isLt
  have hj : j < Fintype.card Q * 9 := by dsimp [j]; omega
  have hs : (running start q t u).state.val = (number start q).val + 2 := rfl
  unfold branches
  rw [hs, Nat.add_sub_cancel]
  change ((table start code neg).rows[j]?).getD (Branches.stop) = _
  unfold table
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp only [Option.getD_some, List.getElem_ofFn]
  have h₁ : (⟨j / 9, by omega⟩ : Fin (Fintype.card Q)) = number start q :=
    Fin.ext (by dsimp [j]; omega)
  have h₂ : (⟨j % 9 / 3, by omega⟩ : Symbol) = t.head := Fin.ext (by dsimp [j]; omega)
  have h₃ : (⟨j % 3, by omega⟩ : Symbol) = u.head := Fin.ext (by dsimp [j]; omega)
  simp [h₁, h₂, h₃]

/-- Signed path count starting in a named state of the literal program. -/
noncomputable def value (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : ℤ :=
  signedPaths (table start code neg) ticks (running start q t u)

/-- Contribution of a terminal instruction with its sign. -/
def haltWeight (accept negative : Bool) : ℤ := if accept then if negative then -1 else 1 else 0

/-- Value after carrying out one signed control command. -/
noncomputable def after (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : Command Q → ℤ
  | .halt b => haltWeight b (neg q)
  | .next r x d y e => value start code neg ticks r (updateTape t x d) (updateTape u y e)

private theorem signed_advance (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) (cmd : Command Q) :
    signedPaths (table start code neg) ticks
      (advance (running start q t u) (signedInstruction start (neg q) cmd)) =
      after start code neg ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b <;> cases hn : neg q <;> cases ticks <;>
      simp [signedPaths, signedInstruction, haltOutput, after, haltWeight, advance, instruction,
        updateTape, Tape.write, hn]

/-- A row in the signed physical table has exactly its prescribed signed sum of continuations. -/
theorem value_step (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ) (q : Q)
    (t u : Tape Symbol) : value start code neg (ticks + 1) q t u =
      match code q t.head u.head with
      | .stop => 0
      | .one a => after start code neg ticks q t u a
      | .two a b => after start code neg ticks q t u a + after start code neg ticks q t u b := by
  have hs := running_state_ge_two start q t u
  have h1 : (running start q t u).state.val ≠ 1 := by omega
  have h0 : (running start q t u).state.val ≠ 0 := by omega
  unfold value
  rw [signedPaths.eq_def]
  simp only [h1, h0, ↓reduceIte, lookup_signed]
  cases code q t.head u.head <;> simp only [encodeRow, signed_advance]

/-- Deterministic tape runs preserve every subsequent signed contribution. -/
theorem runs_value {code : Control Q} {n q t u q' x y} (h : Runs code n q t u q' x y)
    (start : Q) (neg : Q → Bool) (fuel : ℕ) :
    value start code neg (fuel + n) q t u = value start code neg fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [Nat.add_succ, value_step, hs]; exact ih

end TeamTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteOutputWriter.lean
section

/-!
# Writing finite-field values in the literal universal machine

An accepting command enters a fixed output routine. It writes the numbered field code
backwards, moving the head to the left. At the final tick it writes the first cell and
halts with the head on that cell. The routine overwrites the entire output word even
when the work tape initially holds arbitrary data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTape

open VPVNP.RAMTape VPVNP.UniversalMachine Turing
open TeamTape (lookup_signed encodeRow)

variable {Q F : Type*} [Fintype Q] [Fintype F] [Field F]

/-- Logical states and the field output writer's descending cell counter. -/
abbrev State (Q F : Type*) [Fintype F] := Q ⊕ (F × Fin (Fintype.card F))

private noncomputable def mark (a : F) (i : ℕ) : Bool :=
  decide (i = (Fintype.equivFin F a).val)

private noncomputable def symbol (a : F) (i : ℕ) : Symbol :=
  if mark a i then 2 else 0

private def lastCell (F : Type*) [Fintype F] [Nonempty F] : Fin (Fintype.card F) :=
  ⟨Fintype.card F - 1, by have := Fintype.card_pos (α := F); omega⟩

private def liftCommand (v : F) (x y : Symbol) : Command Q → Command (State Q F)
  | .halt true => .next (.inr (v, lastCell F)) x 0 y 0
  | .halt false => .halt false
  | .next r a d b e => .next (.inl r) a d b e

private def liftChoices (v : F) (x y : Symbol) : Choices Q → Choices (State Q F)
  | .stop => .stop
  | .one a => .one (liftCommand v x y a)
  | .two a b => .two (liftCommand v x y a) (liftCommand v x y b)

private noncomputable def writerRows (code : Control Q) (weight : Q → F) : Control (State Q F)
  | .inl q, x, y => liftChoices (weight q) x y (code q x y)
  | .inr (v,i), x, _ =>
    if i.val = 0 then .one (.halt true) else
      .one (.next (.inr (v, ⟨i.val - 1, by omega⟩)) x 0 (symbol v i.val) 1)

private noncomputable def finalMark : State Q F → Bool
  | .inl _ => false
  | .inr (v,_) => mark v 0

/-- A literal program for a finite branching control with an arbitrary field weight on each
accepting instruction. Two occupied branch slots always count separately. -/
noncomputable abbrev machine (start : Q) (code : Control Q) (weight : Q → F) : Program :=
  TeamTape.table (.inl start) (writerRows code weight) finalMark

private noncomputable def physical (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) : F :=
  FPath.paths F (machine start code weight) ticks (running (.inl start) q t u)

private noncomputable def nextValue (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) : Command (State Q F) → F
  | .halt true => FPath.decodeWord F fun i =>
      decide (((u.write (if finalMark q then 2 else 0)).right₀.nth i.val).val = 2)
  | .halt false => 0
  | .next r a d b e => physical start code weight ticks r (updateTape t a d) (updateTape u b e)

private theorem next_eq (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) (cmd : Command (State Q F)) :
    FPath.paths F (machine start code weight) ticks
      (advance (running (.inl start) q t u) (TeamTape.signedInstruction (.inl start) (finalMark q) cmd)) =
        nextValue start code weight ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b <;> cases ticks <;>
      simp [FPath.paths, FPath.output, TeamTape.signedInstruction, nextValue, instruction, advance, updateTape, running]

private theorem physical_step (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : State Q F) (t u : Tape Symbol) : physical start code weight (ticks + 1) q t u =
      match writerRows code weight q t.head u.head with
      | .stop => 0
      | .one a => nextValue start code weight ticks q t u a
      | .two a b => nextValue start code weight ticks q t u a + nextValue start code weight ticks q t u b := by
  have h := running_state_ge_two (.inl start) q t u
  have h₁ : (running (.inl start) q t u).state.val ≠ 1 := by omega
  have h₀ : (running (.inl start) q t u).state.val ≠ 0 := by omega
  unfold physical
  rw [FPath.paths.eq_def]
  simp only [h₀, h₁, ite_false, machine, lookup_signed]
  cases writerRows code weight q t.head u.head <;> simp only [encodeRow, next_eq]

omit [Field F] in
private theorem mark_eq_code (v : F) (i : Fin (Fintype.card F)) :
    mark v i.val = FPath.code F v i := by
  simp [mark, FPath.code, Fin.ext_iff]

omit [Field F] in
private theorem bit_symbol (v : F) (k : ℕ) : decide ((symbol v k).val = 2) = mark v k := by
  unfold symbol
  cases mark v k <;> rfl

private theorem written (start : Q) (code : Control Q) (weight : Q → F) (v : F) (i : ℕ)
    (hi : i < Fintype.card F) (t u : Tape Symbol) (ticks : ℕ) (hc : i + 1 ≤ ticks)
    (tail : ∀ k, i+1+k < Fintype.card F → u.right.nth k = symbol v (i+1+k)) :
    physical start code weight ticks (.inr (v, ⟨i, hi⟩)) t u = v := by
  induction i generalizing t u ticks with
  | zero =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [physical_step]
    simp only [writerRows, ite_true, nextValue, finalMark]
    refine Eq.trans ?_ (FPath.decodeWord_code F v)
    congr 1
    funext j
    rw [← mark_eq_code]
    change decide (((u.write (symbol v 0)).right₀.nth j.val).val = 2) = mark v j.val
    rcases j with ⟨k,hk⟩
    cases k with
    | zero => simpa [Tape.right₀, Tape.write] using bit_symbol v 0
    | succ k =>
      have ht : u.right.nth k = symbol v (k+1) := by
        simpa only [Nat.zero_add, Nat.add_comm 1 k] using tail k (by omega)
      simpa only [Tape.right₀, ListBlank.nth_succ, ListBlank.tail_cons, Tape.write, ht] using
        bit_symbol v (k+1)
  | succ i ih =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [physical_step]
    simp only [writerRows, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, nextValue, update_stay]
    apply ih _ _ _ _ (by omega)
    intro k hk
    change ((u.write (symbol v (i+1))).move .left).right.nth k = symbol v (i+1+k)
    cases k with
    | zero => simp [Tape.move, Tape.write]
    | succ k =>
      simpa only [Tape.move, Tape.write, ListBlank.nth_succ, ListBlank.tail_cons,
        Nat.add_succ, Nat.succ_add] using tail k (by omega)

/-- Field-valued path sum of the actual universal machine in a named original state. -/
noncomputable def value (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : F := physical start code weight ticks (.inl q) t u

/-- Continuation value of a logical command. A valid accepting halt returns its field weight. -/
noncomputable def after (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : Command Q → F
  | .halt b => if b then weight q else 0
  | .next r a d b e => value start code weight ticks r (updateTape t a d) (updateTape u b e)

private theorem lift_value (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (h : Fintype.card F ≤ ticks) (q : Q) (t u : Tape Symbol) (cmd : Command Q) :
    nextValue start code weight ticks (.inl q) t u (liftCommand (weight q) t.head u.head cmd) =
      after start code weight ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b with
    | false => rfl
    | true =>
      simp only [liftCommand, nextValue, update_stay, after, ite_true]
      have pos := Fintype.card_pos (α := F)
      exact written start code weight (weight q) _ (lastCell F).isLt t u ticks
        (by dsimp [lastCell]; omega) (fun k hk => by dsimp [lastCell] at hk; omega)

/-- One logical tick has its prescribed weighted continuations as long as the fixed field
output trailer fits the remaining clock. -/
theorem value_step (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ) (q : Q)
    (t u : Tape Symbol) (h : Fintype.card F ≤ ticks) :
    value start code weight (ticks+1) q t u =
      match code q t.head u.head with
      | .stop => 0
      | .one a => after start code weight ticks q t u a
      | .two a b => after start code weight ticks q t u a + after start code weight ticks q t u b := by
  unfold value
  rw [physical_step]
  simp only [writerRows]
  cases code q t.head u.head <;> simp only [liftChoices, lift_value start code weight ticks h]

/-- An ordinary deterministic run retains its exact step count and every subsequent path
weight. This includes runs that leave no time to finish an output. -/
theorem runs_value {code : Control Q} {n q t u q' x y} (h : Runs code n q t u q' x y)
    (start : Q) (weight : Q → F) (fuel : ℕ) :
    value start code weight (fuel+n) q t u = value start code weight fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [Nat.add_succ, value, physical_step]
    simp only [writerRows, hs, liftChoices, liftCommand, nextValue]
    exact ih

/-- Executing the prefixed program inside the finite-field processor reads the entire word,
including its own literal transition table. -/
theorem initial_value (start : Q) (code : Control Q) (weight : Q → F) (payload : Word) :
    let raw := programPrefix (machine start code weight) ++ payload
    FPath.U F raw.get = value start code weight (raw.length^100) start
      (Tape.mk₁ (raw.map fun b => if b then 2 else 1)) (Tape.mk₁ []) := by
  intro raw
  rw [FPath.U_eq_paths, List.ofFn_get]
  simp only [raw, decode_programPrefix, Option.elim_some]
  have he := initial_eq_running (Sum.inl start : State Q F) (writerRows code weight) raw
  change FPath.paths F (machine start code weight)
    (raw.length^100) (initial (compile (Sum.inl start) (writerRows code weight)) raw) = _
  rw [he]
  rfl

end FieldTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueFourier.lean
section

/-!
# Coefficient extraction for the residue matrices

The interpolation formula in §10.2 (page 38) reads a coefficient of a Laurent polynomial
using evaluations on the multiplicative grid of a finite extension. Each exponent lies in
a translated coordinate interval. Only its width matters, including in the Laurent
parameter where the translation can be negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open scoped BigOperators Classical

variable {ι E K : Type*} [Fintype ι] [Field E] [Field K]

/-- Evaluation of one Laurent monomial on a tuple of nonzero field elements. -/
def monomialValue (x : ι → Kˣ) (a : ι → ℤ) : K := ∏ i, (x i : K) ^ (a i)

/-- Evaluation after extending the field of coefficients. Exponents are signed in every
coordinate, so the last coordinate can represent the Laurent parameter. -/
noncomputable def gridValue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (x : ι → Kˣ) : K :=
  ∑ a ∈ v.support, φ (v a) * monomialValue x a

/-- The product of a monomial and an inverse monomial has their exponent difference. -/
theorem monomialValue_mul_neg (x : ι → Kˣ) (a j : ι → ℤ) :
    monomialValue x a * monomialValue x (-j) = monomialValue x (a - j) := by
  unfold monomialValue
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (zpow_add₀ (x i).ne_zero (a i) (-j i)).symm

variable [Fintype K]

/-- An integer power sums to zero on the nonzero field elements unless its exponent is
divisible by the group order. This includes inverse powers. -/
theorem sum_units_zpow (k : ℤ) :
    ∑ x : Kˣ, (x : K) ^ k =
      if (Fintype.card Kˣ : ℤ) ∣ k then (Fintype.card Kˣ : K) else 0 := by
  classical
  let χ : Kˣ →* K :=
    { toFun := fun x => (x : K) ^ k
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_zpow] }
  have trivial : χ = 1 ↔ (Fintype.card Kˣ : ℤ) ∣ k := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have horder : orderOf g = Fintype.card Kˣ :=
        (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
      rw [← horder, orderOf_dvd_iff_zpow_eq_one]
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val]
      exact DFunLike.congr_fun h g
    · intro h
      ext x
      have hd : (orderOf x : ℤ) ∣ k :=
        (Int.natCast_dvd_natCast.mpr orderOf_dvd_card).trans h
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply,
        ← Units.val_zpow_eq_zpow_val, orderOf_dvd_iff_zpow_eq_one.mp hd, Units.val_one]
  change ∑ x : Kˣ, χ x = _
  rw [sum_hom_units, trivial]
  split_ifs <;> simp

/-- Character orthogonality on the product grid. -/
theorem sum_monomialValue (a : ι → ℤ) :
    ∑ x : ι → Kˣ, monomialValue x a =
      if ∀ i, (Fintype.card Kˣ : ℤ) ∣ a i
      then (Fintype.card Kˣ : K) ^ Fintype.card ι else 0 := by
  classical
  change (∑ x : ι → Kˣ, ∏ i, (x i : K) ^ (a i)) = _
  rw [← Fintype.prod_sum (fun (i : ι) (u : Kˣ) => (u : K) ^ a i)]
  simp_rw [sum_units_zpow]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The order of the multiplicative grid is invertible in its field, including in
characteristic two. -/
theorem card_units_ne_zero : (Fintype.card Kˣ : K) ≠ 0 := by
  have h : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Fintype.card_units, Nat.cast_sub h, FiniteField.cast_card_eq_zero, Nat.cast_one,
    zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- Extract a Laurent coefficient from grid values when its exponent is the unique
representative of its residue class in the support. The exponent being queried may
lie outside the support, in which case both sides vanish. -/
theorem coefficient_of_unique_residue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j : ι → ℤ)
    (unique : ∀ a ∈ v.support, (∀ i, (Fintype.card Kˣ : ℤ) ∣ a i - j i) → a = j) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  classical
  let c : K := (Fintype.card Kˣ : K) ^ Fintype.card ι
  have hc : c ≠ 0 := pow_ne_zero _ card_units_ne_zero
  have sum_eq : (∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j)) =
      c * φ (v j) := by
    simp only [gridValue, Finset.sum_mul, mul_assoc, monomialValue_mul_neg]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_monomialValue]
    rw [Finset.sum_eq_single j]
    · simp [c, mul_comm]
    · intro a ha hne
      have h : ¬∀ i, (Fintype.card Kˣ : ℤ) ∣ (a - j) i :=
        fun hdiv => hne (unique a ha hdiv)
      simp only [ite_eq_right_iff.mpr (fun h' => (h h').elim), mul_zero]
    · intro hj
      simp [Finsupp.notMem_support_iff.mp hj]
  rw [sum_eq]
  change φ (v j) = c⁻¹ * (c * φ (v j))
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Page 38's multiplicative interpolation formula for a box of coordinate width less
than the number of nonzero field elements, allowing arbitrary signed translations. -/
theorem coefficient_on_box (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j lo : ι → ℤ) (width : ℕ)
    (hwidth : width < Fintype.card Kˣ)
    (hj : ∀ i, lo i ≤ j i ∧ j i ≤ lo i + width)
    (hv : ∀ a ∈ v.support, ∀ i, lo i ≤ a i ∧ a i ≤ lo i + width) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  apply coefficient_of_unique_residue
  intro a ha hdiv
  funext i
  exact ResidueBox.eq_of_modEq_of_mem_interval (by exact_mod_cast hwidth) (hv a ha i) (hj i)
    (Int.modEq_of_dvd (hdiv i)).symm

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchRecords.lean
section

/-!
# Preorder records for a coefficient query

The table requests of Lemma 2.3 serve directly as the node records. A terminal record
stores its state and variable, while a production record stores its layer, state, split
and two child states. The finite types check the ranges. The tagged alternatives carry
only the fields they use, so there is a unique representation for each record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

/-- The layer of a record is one less than its number of terminal descendants. -/
def depth : GrammarLabel V H n → ℕ
  | .inl _ => 0
  | .inr ⟨d, _⟩ => d.val

/-- The grammar state required at this node. -/
def state : GrammarLabel V H n → H
  | .inl (h, _) => h
  | .inr ⟨_, h, _⟩ => h

/-- A terminal contributes its query variable, and an internal production contributes none. -/
def terminal : GrammarLabel V H n → Option V
  | .inl (_, v) => some v
  | .inr _ => none

/-- Encode an ordered parse in preorder, retaining every table label exactly once. -/
def encode (d : Fin n) (h : H) (p : OrderedParse V H d.val) : List (GrammarLabel V H n) :=
  match d, p with
  | ⟨0, _⟩, .leaf v => [.inl (h, v)]
  | ⟨k+1, hk⟩, .node b i j l r =>
    .inr ⟨⟨k+1, hk⟩, h, b, i, j⟩ ::
      (encode (leftDegree ⟨k+1, hk⟩ b) i l ++ encode (rightDegree ⟨k+1, hk⟩ b) j r)
termination_by d.val
decreasing_by all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- The layer-`k` block contains exactly `2k+1` records, including its root. -/
theorem encode_length (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (encode d h p).length = 2*d.val+1 := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, List.length_cons, List.length_append, ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l,
          ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r]
        dsimp [leftDegree, rightDegree]
        have := b.isLt
        omega

/-- The terminal fields in the block, read with their multiplicities, are the ordered
terminal word of the tree. -/
theorem encode_filterMap_terminal (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (encode d h p).filterMap terminal = p.leaves := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, List.filterMap_cons_none (by rfl), List.filterMap_append,
          ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l, ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r]
        rfl

/-- The parameter exponents are exactly the counts of the corresponding records. -/
theorem encode_histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((encode d h p).map (fun r => Finsupp.single r 1)).sum = histogram d h p := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode, histogram]; simp
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, histogram, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
          ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l, ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r, add_assoc]

/-- A bounded-address read checks the layer and state of one record. -/
def RootAt (rs : List (GrammarLabel V H n)) (u k : ℕ) (h : H) : Prop :=
  ∃ r, rs[u]? = some r ∧ depth r = k ∧ state r = h

/-- A local check requires the entire declared interval to fit and the two child addresses
to carry their prescribed layer and state. A terminal has no child requests. -/
def Local (rs : List (GrammarLabel V H n)) (u : ℕ) (r : GrammarLabel V H n) : Prop :=
  u + 2*depth r < rs.length ∧ match r with
  | .inl _ => True
  | .inr ⟨d, _, b, i, j⟩ =>
      RootAt rs (u+1) b.val i ∧ RootAt rs (u+2*(b.val+1)) (d.val-1-b.val) j

/-- These simultaneous per-record checks constitute the preorder block verifier. -/
def Valid (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : Prop :=
  rs.length = 2*d.val+1 ∧ RootAt rs 0 d.val h ∧ ∀ u r, rs[u]? = some r → Local rs u r

/-- The preorder block starts with the requested state and degree. -/
theorem encode_root (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    RootAt (encode d h p) 0 d.val h := by
  obtain ⟨k, hk⟩ := d
  cases k with
  | zero => cases p; rw [encode]; exact ⟨_, rfl, rfl, rfl⟩
  | succ k => cases p; rw [encode]; exact ⟨_, rfl, rfl, rfl⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchRecordsPacked.lean
section

/-! # Fixed-width fields for the guessed preorder records of Lemma 2.3 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

/-- Two tag bits and six unsigned words suffice for a parse record. The variable of a
terminal is a bit position paired with its selected Boolean value. -/
structure Fields where
  /-- True for a binary production, false for a terminal. -/
  binary : Bool
  /-- Grammar state of this node. -/
  parent : ℕ
  /-- Number of leaves in the subtree minus one. -/
  layer : ℕ
  /-- Number of leaves in the left subtree minus one, used only in a production. -/
  split : ℕ
  /-- State of the left child. -/
  left : ℕ
  /-- State of the right child. -/
  right : ℕ
  /-- Query position used only by a terminal. -/
  pos : ℕ
  /-- Requested bit at the query position. -/
  bit : Bool
  deriving DecidableEq

variable {m g n : ℕ}

/-- Canonical word fields for a table label, setting every unused field to zero. -/
def pack : GrammarLabel (Fin m × Bool) (Fin g) n → Fields
  | .inl (h, v, b) => ⟨false, h.val, 0, 0, 0, 0, v.val, b⟩
  | .inr ⟨d, h, k, i, j⟩ => ⟨true, h.val, d.val, k.val, i.val, j.val, 0, false⟩

/-- Decode a guessed record, rejecting out-of-range fields and nonzero padding. -/
def unpack (m g n : ℕ) (a : Fields) : Option (GrammarLabel (Fin m × Bool) (Fin g) n) :=
  if hh : a.parent < g then
    if a.binary then
      if h : a.layer < n ∧ a.split < a.layer ∧ a.left < g ∧ a.right < g ∧
          a.pos = 0 ∧ a.bit = false then
        some (.inr ⟨⟨a.layer, h.1⟩, ⟨a.parent, hh⟩, ⟨a.split, h.2.1⟩,
          ⟨a.left, h.2.2.1⟩, ⟨a.right, h.2.2.2.1⟩⟩)
      else none
    else
      if h : a.pos < m ∧ a.layer = 0 ∧ a.split = 0 ∧ a.left = 0 ∧ a.right = 0 then
        some (.inl (⟨a.parent, hh⟩, ⟨a.pos, h.1⟩, a.bit))
      else none
  else none

/-- Every table label survives its range and padding checks. -/
theorem unpack_pack (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    unpack m g n (pack t) = some t := by
  rcases t with ⟨h, v, b⟩ | ⟨d, h, k, i, j⟩ <;> simp [pack, unpack]

/-- Every accepted encoding is canonical, including fields that its record type does not use. -/
theorem pack_of_unpack {a : Fields} {t : GrammarLabel (Fin m × Bool) (Fin g) n}
    (ha : unpack m g n a = some t) : pack t = a := by
  cases a with
  | mk tag h d b i j v bit =>
    cases tag <;> simp only [unpack, Bool.false_eq_true, ↓reduceIte] at ha
    all_goals
      split at ha <;> try contradiction
      split at ha <;> try contradiction
      have he := Option.some.inj ha
      subst t
      simp_all [pack]

/-- The range-check accepts a record exactly when its words are those of the decoded label. -/
theorem unpack_eq_some_iff {a : Fields} {t : GrammarLabel (Fin m × Bool) (Fin g) n} :
    unpack m g n a = some t ↔ a = pack t :=
  ⟨fun h => (pack_of_unpack h).symm, fun h => h ▸ unpack_pack t⟩

/-- A common bit width for every numerical field of a preorder record. -/
def recordWidth (m g n : ℕ) : ℕ := Nat.clog 2 (max m (max g n) + 1)

/-- All six words of an accepted record fit in the advertised width. The two remaining
fields are single Boolean bits. -/
theorem fields_fit (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    let a := pack t
    let B := 2 ^ recordWidth m g n
    a.parent < B ∧ a.layer < B ∧ a.split < B ∧ a.left < B ∧ a.right < B ∧ a.pos < B := by
  have bound : max m (max g n) < 2 ^ recordWidth m g n :=
    Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  rcases t with ⟨h, v, b⟩ | ⟨d, h, k, i, j⟩
  · simp only [pack]
    have := h.isLt; have := v.isLt; omega
  · simp only [pack]
    have := h.isLt; have := d.isLt; have := k.isLt; have := i.isLt; have := j.isLt
    omega

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchRecordBits.lean
section

/-! # Bit encodings of preorder records, with canonical fixed-width padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

/-- Two single-bit fields and the bit positions of the six word fields. -/
abbrev BitSlot (w : ℕ) := Bool ⊕ (Fin 6 × Fin w)

/-- The parse verifier guesses this many bits per node. -/
theorem card_bitSlot (w : ℕ) : Fintype.card (BitSlot w) = 2+6*w := by simp [BitSlot]

/-- Read the unsigned fields in their fixed physical order. -/
def Fields.word (a : Fields) : Fin 6 → ℕ := ![a.parent, a.layer, a.split, a.left, a.right, a.pos]

/-- All indexed numerical fields of a canonical record fit the common word. -/
theorem word_lt {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin 6) :
    (pack t).word i < 2 ^ recordWidth m g n := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := fields_fit t
  fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf

/-- All bits of the canonical representation, least significant word bit first. -/
def packBits {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    BitSlot (recordWidth m g n) → Bool
  | .inl false => (pack t).binary
  | .inl true => (pack t).bit
  | .inr (i,j) => RAMSerialization.wordBits _ ⟨(pack t).word i, word_lt t i⟩ j

/-- Decode each fixed-width unsigned word from its bit positions. -/
def fieldsOfBits {w : ℕ} (bs : BitSlot w → Bool) : Fields :=
  let val := fun i => ((RAMSerialization.wordBits w).symm (fun j => bs (.inr (i,j)))).val
  ⟨bs (.inl false), val 0, val 1, val 2, val 3, val 4, val 5, bs (.inl true)⟩

/-- Parsing the words of a canonical bit assignment recovers all of its fields. -/
theorem fieldsOfBits_packBits {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    fieldsOfBits (packBits t) = pack t := by
  simp only [fieldsOfBits, packBits, Equiv.symm_apply_apply]
  rfl

/-- Reading an indexed numerical field recovers its word value. -/
theorem word_fieldsOfBits {w : ℕ} (bs : BitSlot w → Bool) (i : Fin 6) :
    (fieldsOfBits bs).word i =
      ((RAMSerialization.wordBits w).symm (fun j => bs (.inr (i,j)))).val := by
  fin_cases i <;> rfl

/-- A guessed bit assignment is accepted as the given label precisely when it equals
that label's one canonical encoding. Thus guessing the padding adds no multiplicity. -/
theorem unpack_bits_iff {m g n : ℕ} {t : GrammarLabel (Fin m × Bool) (Fin g) n}
    {bs : BitSlot (recordWidth m g n) → Bool} :
    unpack m g n (fieldsOfBits bs) = some t ↔ bs = packBits t := by
  rw [unpack_eq_some_iff]
  constructor
  · intro h
    funext s
    rcases s with tag | ⟨i,j⟩
    · cases tag with
      | false => exact congrArg Fields.binary h
      | true => exact congrArg Fields.bit h
    · have e : (RAMSerialization.wordBits _).symm (fun j => bs (.inr (i,j))) =
          (⟨(pack t).word i, word_lt t i⟩ : Fin (2^recordWidth m g n)) :=
        Fin.ext ((word_fieldsOfBits bs i).symm.trans (congrArg (fun a : Fields => a.word i) h))
      exact ((congrFun ((RAMSerialization.wordBits _).apply_symm_apply
        (fun j => bs (.inr (i,j)))) j).symm).trans (congrFun (congrArg (RAMSerialization.wordBits _) e) j)
  · rintro rfl
    exact fieldsOfBits_packBits t

/-- Distinct table labels have distinct fixed-width bit patterns. -/
theorem packBits_injective {m g n : ℕ} : Function.Injective (packBits (m := m) (g := g) (n := n)) := by
  intro a b he
  have ha := (unpack_bits_iff (t := a) (bs := packBits a)).mpr rfl
  have hb := (unpack_bits_iff (t := b) (bs := packBits a)).mpr he
  exact Option.some.inj (ha.symm.trans hb)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchRecordsCheck.lean
section

/-!
# The child requests and local tests of a preorder block

A verifier checks one interval per row. Its one root read and two reads per production can
all be issued simultaneously: no returned value is used to choose the address of another
read. The payload of a read consists only of the layer and grammar state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {V H : Type*} {n : ℕ}

/-- One addressed layer/state check. A missing table row causes rejection. -/
structure ChildRequest (H : Type*) where
  /-- Row index inside this tree's block. -/
  address : ℕ
  /-- Required layer (number of leaves minus one). -/
  layer : ℕ
  /-- Required grammar state. -/
  parent : H

/-- A production at `u` emits its two child reads. A terminal emits none. -/
def childRequests (u : ℕ) : GrammarLabel V H n → List (ChildRequest H)
  | .inl _ => []
  | .inr ⟨d, _, b, i, j⟩ => [⟨u + 1, b.val, i⟩, ⟨u + 2*(b.val+1), d.val-1-b.val, j⟩]

/-- Reads for a consecutive block of records, beginning at the specified address. -/
def requestsFrom (u : ℕ) : List (GrammarLabel V H n) → List (ChildRequest H)
  | [] => []
  | r :: rs => childRequests u r ++ requestsFrom (u+1) rs

/-- The full batch contains the root read followed by the reads for each production. -/
def allRequests (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : List (ChildRequest H) :=
  ⟨0, d.val, h⟩ :: requestsFrom 0 rs

/-- Check the returned layer and state, rejecting an out-of-range address. -/
def readOK [DecidableEq H] (table : List (GrammarLabel V H n)) (q : ChildRequest H) : Bool :=
  match table[q.address]? with
  | none => false
  | some r => decide (depth r = q.layer ∧ state r = q.parent)

/-- Read acceptance is precisely the root-at-address predicate. -/
theorem readOK_iff [DecidableEq H] (table : List (GrammarLabel V H n)) (q : ChildRequest H) :
    readOK table q = true ↔ RootAt table q.address q.layer q.parent := by
  unfold readOK RootAt
  cases table[q.address]? <;> simp

/-- An internal-node interval must stay inside the block. The same inequality checks
that a terminal's own address is present. -/
def boundsFrom (size u : ℕ) : List (GrammarLabel V H n) → Bool
  | [] => true
  | r :: rs => decide (u + 2*depth r < size) && boundsFrom size (u+1) rs

/-- The range and padding tests on the raw fields occur in `unpack`; on typed labels
only the length, interval checks and returned child labels remain. -/
def check [DecidableEq H] (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : Bool :=
  decide (rs.length = 2*d.val+1) && boundsFrom rs.length 0 rs &&
    (allRequests d h rs).all (readOK rs)

private theorem rowCheck_iff [DecidableEq H] (table : List (GrammarLabel V H n))
    (u : ℕ) (r : GrammarLabel V H n) :
    (u + 2*depth r < table.length ∧ (childRequests u r).all (readOK table) = true) ↔
      Local table u r := by
  rcases r with v | ⟨d, h, b, i, j⟩ <;>
    simp [childRequests, Local, readOK_iff]

private theorem scan_iff [DecidableEq H] (table xs : List (GrammarLabel V H n)) (u : ℕ) :
    (boundsFrom table.length u xs = true ∧ (requestsFrom u xs).all (readOK table) = true) ↔
      ∀ k r, xs[k]? = some r → Local table (u+k) r := by
  induction xs generalizing u with
  | nil => simp [boundsFrom, requestsFrom]
  | cons a xs ih =>
    simp only [boundsFrom, requestsFrom, List.all_append, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hsize, hrest⟩, hread, htail⟩ k r hr
      cases k with
      | zero =>
        have : a = r := Option.some.inj hr
        subst r
        simpa only [Nat.add_zero] using (rowCheck_iff table u a).mp ⟨hsize, hread⟩
      | succ k =>
        have hl := (ih (u+1)).mp ⟨hrest, htail⟩ k r hr
        simpa only [Nat.add_right_comm u 1 k, Nat.add_assoc] using hl
    · intro hall
      have root := (rowCheck_iff table u a).mpr (by simpa using hall 0 a rfl)
      have tail := (ih (u+1)).mpr fun k r hr => by
        simpa only [Nat.add_right_comm u 1 k, Nat.add_assoc] using hall (k+1) r hr
      exact ⟨⟨root.1, tail.1⟩, root.2, tail.2⟩

/-- The executable simultaneous verifier recognizes exactly the valid preorder blocks. -/
theorem check_iff_valid [DecidableEq H] (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) :
    check d h rs = true ↔ Valid d h rs := by
  simp only [check, allRequests, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, readOK_iff,
    Valid]
  have hi := scan_iff rs rs 0
  simp only [Nat.zero_add] at hi
  exact ⟨fun ⟨⟨hlen, hbounds⟩, hroot, hreads⟩ =>
    ⟨hlen, hroot, hi.mp ⟨hbounds, hreads⟩⟩, fun ⟨hlen, hroot, hvalid⟩ =>
    ⟨⟨hlen, (hi.mpr hvalid).1⟩, hroot, (hi.mpr hvalid).2⟩⟩

/-- Every production emits exactly two child addresses, and hence the whole batch has
at most two reads per input record. -/
theorem requestsFrom_length_le (u : ℕ) (rs : List (GrammarLabel V H n)) :
    (requestsFrom u rs).length ≤ 2*rs.length := by
  induction rs generalizing u with
  | nil => simp [requestsFrom]
  | cons r rs ih =>
    have h := ih (u+1)
    rcases r with t | ⟨d, h, b, i, j⟩ <;> simp [requestsFrom, childRequests] <;> omega

/-- The root and all child reads together use at most `1+2r` requests on an `r`-row block. -/
theorem allRequests_length_le (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) :
    (allRequests d h rs).length ≤ 1 + 2*rs.length := by
  have := requestsFrom_length_le 0 rs
  simp only [allRequests, List.length_cons]
  omega

/-- All computed child addresses fit below `4n` when the current row is within a
`2n-1`-row block. This also bounds addresses from malformed guesses prior to lookup. -/
theorem child_address_lt (r : GrammarLabel V H n) {u : ℕ} (hu : u < 2*n-1)
    {q : ChildRequest H} (hq : q ∈ childRequests u r) : q.address < 4*n := by
  rcases r with t | ⟨d, h, b, i, j⟩
  · simp [childRequests] at hq
  · simp only [childRequests, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp <;> have := d.isLt <;> have := b.isLt <;> omega

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchChildValidity.lean
section

/-! # Finite-index interface for the batched child lookups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {V H : Type*} {n J : ℕ}

/-- An addressed read of a finite table succeeds precisely when a physical row with the
given index and label exists. This includes rejection beyond the last row. -/
theorem rootAt_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u k : ℕ) (h : H) :
    RootAt (List.ofFn rs) u k h ↔
      ∃ t : Fin J, t.val = u ∧ depth (rs t) = k ∧ state (rs t) = h := by
  constructor
  · rintro ⟨a, ha, hd, hs⟩
    obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp ha
    let t : Fin J := ⟨u, by simpa using hu⟩
    have he' : rs t = a := by simpa only [List.getElem_ofFn] using he
    exact ⟨t, rfl, he' ▸ hd, he' ▸ hs⟩
  · rintro ⟨t, rfl, hd, hs⟩
    refine ⟨rs t, ?_, hd, hs⟩
    exact List.getElem?_eq_some_iff.mpr ⟨by simp, by simp⟩

private theorem local_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u : Fin J) :
    Local (List.ofFn rs) u.val (rs u) ↔ u.val+2*depth (rs u) < J ∧
      ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin J, t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  rcases hr : rs u with v | ⟨d,h,b,i,j⟩ <;>
    simp only [Local, List.length_ofFn, childRequests, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, and_true, forall_eq_or_imp, forall_eq, rootAt_ofFn_iff]
  simp

/-- The abstract preorder verifier on a fixed-length physical block is equivalent to the
pointwise format/interval/root checks and the batched lookup relation. -/
theorem valid_ofFn_iff (d : Fin n) (h : H) (rs : Fin (2*d.val+1) → GrammarLabel V H n) :
    Valid d h (List.ofFn rs) ↔
      (∀ u : Fin (2*d.val+1), u.val + 2*depth (rs u) < 2*d.val+1 ∧
        (u.val = 0 → depth (rs u) = d.val ∧ state (rs u) = h)) ∧
      ∀ u : Fin (2*d.val+1), ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin (2*d.val+1), t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  have hlocal : (∀ u r, (List.ofFn rs)[u]? = some r → Local (List.ofFn rs) u r) ↔
      ∀ u : Fin (2*d.val+1), Local (List.ofFn rs) u.val (rs u) := by
    constructor
    · intro all u
      exact all _ _ (List.getElem?_eq_some_iff.mpr
        ⟨by simpa only [List.length_ofFn] using u.isLt, by simp only [List.getElem_ofFn]⟩)
    · intro all u r hr
      obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp hr
      let i : Fin (2*d.val+1) := ⟨u, by simpa using hu⟩
      have hi : rs i = r := by simpa only [List.getElem_ofFn] using he
      exact hi ▸ all i
  simp only [Valid, List.length_ofFn, true_and, hlocal, rootAt_ofFn_iff, local_ofFn_iff]
  constructor
  · rintro ⟨⟨root, hroot, hd, hs⟩, all⟩
    refine ⟨fun u => ⟨(all u).1, fun hu => ?_⟩, fun u => (all u).2⟩
    have he : u = root := Fin.ext (hu.trans hroot.symm)
    exact he ▸ ⟨hd, hs⟩
  · rintro ⟨rows, children⟩
    let z : Fin (2*d.val+1) := ⟨0, Nat.succ_pos _⟩
    exact ⟨⟨z, rfl, (rows z).2 rfl⟩, fun u => ⟨(rows u).1, children u⟩⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchRecordsDecode.lean
section

/-! # Unique decoding of a locally checked preorder certificate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

/-- Preorder records determine the tree: the split fixes the exact length of each child block. -/
theorem encode_injective (d : Fin n) (h : H) : Function.Injective (encode (V := V) d h) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      intro p q e
      cases p with
      | leaf v =>
        cases q with
        | leaf w =>
          rw [encode, encode] at e
          simpa using e
    | succ k =>
      intro p q e
      cases p with
      | node b i j l r =>
        cases q with
        | node b' i' j' l' r' =>
          rw [encode, encode] at e
          obtain ⟨he, ht⟩ := List.cons.inj e
          have es : (i, b, j) = (i', b', j') := by
            have hp := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
            simpa using congrArg (fun x => (x.2.2.1, x.2.1, x.2.2.2)) hp
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj es |>.imp_right Prod.mk.inj
          let d : Fin n := ⟨k+1,hk⟩
          obtain ⟨hl, hr⟩ := List.append_inj ht
            ((encode_length (leftDegree d b) i l).trans (encode_length (leftDegree d b) i l').symm)
          have el := ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i hl
          have er := ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j hr
          cases el
          cases er
          rfl

private theorem decode_at (rs : List (GrammarLabel V H n))
    (loc : ∀ u r, rs[u]? = some r → Local rs u r) (d : Fin n) (h : H) (u : ℕ)
    (root : RootAt rs u d.val h) :
    ∃ p : OrderedParse V H d.val, ∀ t < (encode d h p).length,
      rs[u+t]? = (encode d h p)[t]? := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h u with
  | h d ih =>
    obtain ⟨record, hread, hd, hs⟩ := root
    rcases record with ⟨a, v⟩ | ⟨e, a, b, i, j⟩
    · obtain ⟨k,hk⟩ := d
      change 0 = k at hd
      subst k
      change a = h at hs
      subst a
      refine ⟨.leaf v, ?_⟩
      rw [encode]
      intro t ht
      have : t = 0 := by simpa using ht
      subst t
      simpa using hread
    · have de : e = d := Fin.ext hd
      subst e
      change a = h at hs
      subst a
      obtain ⟨k, hk⟩ := d
      cases k with
      | zero => exact Fin.elim0 b
      | succ k =>
        let d : Fin n := ⟨k+1,hk⟩
        have check := loc _ _ hread
        obtain ⟨l, hl⟩ := ih _ (leftDegree_lt d b) i (u+1) check.2.1
        obtain ⟨r, hr⟩ := ih _ (rightDegree_lt d b) j (u+2*(b.val+1)) check.2.2
        refine ⟨.node b i j l r, ?_⟩
        rw [encode.eq_2 h k hk b i j l r]
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        let row : GrammarLabel V H n := .inr ⟨d, h, b, i, j⟩
        change ∀ t < (row :: (L ++ R)).length, rs[u+t]? = (row :: (L ++ R))[t]?
        have hL : L.length = 2*b.val+1 := encode_length ..
        intro t ht
        cases t with
        | zero => simpa using hread
        | succ t =>
          rw [List.getElem?_cons_succ]
          by_cases small : t < L.length
          · rw [List.getElem?_append_left small, show u + (t+1) = (u+1) + t by omega]
            exact hl t small
          · rw [List.getElem?_append_right (Nat.le_of_not_gt small)]
            have bound : t-L.length < R.length := by
              simp only [List.length_cons, List.length_append] at ht
              omega
            rw [show u + (t+1) = (u + 2*(b.val+1)) + (t-L.length) by omega]
            exact hr _ bound

/-- A locally valid block encodes exactly one ordered parse of the prescribed layer and state. -/
theorem existsUnique_encode_of_valid {d : Fin n} {h : H} {rs : List (GrammarLabel V H n)}
    (valid : Valid d h rs) : ∃! p : OrderedParse V H d.val, encode d h p = rs := by
  obtain ⟨p, hp⟩ := decode_at rs valid.2.2 d h 0 valid.2.1
  have e : encode d h p = rs := by
    apply List.ext_getElem
    · exact (encode_length ..).trans valid.1.symm
    · intro i hi hi'
      have hi_eq := hp i hi
      simpa only [Nat.zero_add, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.some.injEq] using hi_eq.symm
  exact ⟨p, e, fun q hq => encode_injective d h (hq.trans e.symm)⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchRecordsValid.lean
section

/-! # Soundness of the preorder encoding for the simultaneous child checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

private def Slice {α : Type*} (xs ys : List α) (offset : ℕ) : Prop :=
  offset + xs.length ≤ ys.length ∧ ∀ i < xs.length, ys[offset+i]? = xs[i]?

private theorem slice_left {α : Type*} (a : α) (xs ys : List α) :
    Slice xs (a :: (xs ++ ys)) 1 := by
  constructor
  · simp; omega
  · intro i hi
    rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left hi]

private theorem slice_right {α : Type*} (a : α) (xs ys : List α) :
    Slice ys (a :: (xs ++ ys)) (xs.length+1) := by
  constructor
  · simp; omega
  · intro i _
    rw [show xs.length + 1 + i = (xs.length + i) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem root_shift {xs ys : List (GrammarLabel V H n)} {v u k : ℕ} {h : H}
    (hs : Slice xs ys v) (hx : RootAt xs u k h) : RootAt ys (v+u) k h := by
  obtain ⟨r, hread, hdepth, hstate⟩ := hx
  exact ⟨r, (hs.2 u (List.getElem?_eq_some_iff.mp hread).choose).trans hread, hdepth, hstate⟩

private theorem local_shift {xs ys : List (GrammarLabel V H n)} {v u : ℕ} {r : GrammarLabel V H n}
    (hs : Slice xs ys v) (hx : Local xs u r) : Local ys (v+u) r := by
  refine ⟨by have := hx.1; have := hs.1; omega, ?_⟩
  rcases r with r | ⟨d, h, b, i, j⟩
  · trivial
  · exact ⟨by simpa only [Nat.add_assoc] using root_shift hs hx.2.1,
           by simpa only [Nat.add_assoc] using root_shift hs hx.2.2⟩

/-- Every preorder certificate emitted by an ordered tree passes all interval, label,
and child-address checks simultaneously. -/
theorem encode_valid (d : Fin n) (h : H) (p : OrderedParse V H d.val) : Valid d h (encode d h p) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    refine ⟨encode_length .., encode_root .., ?_⟩
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [encode]
        intro u r hr
        obtain ⟨hu, hval⟩ := List.getElem?_eq_some_iff.mp hr
        have : u = 0 := by simpa using hu
        subst u; subst r
        exact ⟨by simp [depth], trivial⟩
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k+1,hk⟩
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        let row : GrammarLabel V H n := .inr ⟨d,h,b,i,j⟩
        have hl := ih _ (leftDegree_lt d b) i l
        have hr := ih _ (rightDegree_lt d b) j r
        have hlLen : L.length = 2*b.val+1 := hl.1
        have hrLen : R.length = 2*(k-b.val)+1 := hr.1
        have sl := slice_left row L R
        have sr := slice_right row L R
        rw [encode]
        change ∀ u t, (row :: (L ++ R))[u]? = some t → Local (row :: (L ++ R)) u t
        intro u t ht
        cases u with
        | zero =>
          have ht' : row = t := Option.some.inj ht
          subst t
          refine ⟨?_, ?_, ?_⟩
          · simp only [row, depth, d, List.length_cons, List.length_append, hlLen, hrLen]
            have := b.isLt; omega
          · have hh := root_shift sl hl.2.1
            exact hh
          · have e : 0+2*(b.val+1) = (L.length+1)+0 := by omega
            rw [e]
            exact root_shift sr hr.2.1
        | succ u =>
          by_cases hu : u < L.length
          · have eq : L[u]? = some t := by
              simpa only [List.getElem?_cons_succ, List.getElem?_append_left hu] using ht
            simpa only [Nat.add_comm 1 u] using local_shift sl (hl.2.2 u t eq)
          · have hu' : L.length ≤ u := by omega
            have eq : R[u-L.length]? = some t := by
              simpa only [List.getElem?_cons_succ, List.getElem?_append_right hu'] using ht
            have e : u+1 = (L.length+1)+(u-L.length) := by omega
            rw [e]
            exact local_shift sr (hr.2.2 _ t eq)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

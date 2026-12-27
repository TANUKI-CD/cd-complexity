-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TeamBurstCallbackReplay
import OAI.Computability.VPVNP.MonicGraphRelation
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.Data.List.Forall2
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.DiagonalResidueRAM
import OAI.Computability.BorderVNP.PackedScanSpec

-- OAI/Computability/BorderVNP/TeamBurstProbeGeometry.lean
section

/-! # The consecutive memory and private-input fields of a team burst

The endpoint of the half-open interval may be exactly the word modulus. Every emitted
record still has its natural address and global tick. The wrap of the final cursor takes
place after the last probe. The bits delivered to the private machine are its actual input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP BurstRAM RAMSerialization
open TeamBurstProbeStep (next)
variable {w : ℕ}

/-- The low-bit-first physical private argument has the encoding read by the native call. -/
theorem bytes_eq_inputBits (vs : List (Word w)) : bytes vs = TeamPrivateCall.inputBits vs := by
  simp only [bytes, TeamPrivateCall.inputBits, LiveHeader.testBit_wordBits]
  rfl

/-- Physical address and tick counters advance modulo the full word range. -/
theorem advance_val (k : ℕ) (a : Word w) : (advance k a).val = (a.val+k) % 2^w := by
  induction k with
  | zero => exact (Nat.mod_eq_of_lt a.isLt).symm
  | succ k ih =>
    change ((advance k a).val+1) % 2^w = (a.val+(k+1)) % 2^w
    rw [ih,Nat.mod_add_mod, Nat.add_assoc]

/-- Before the endpoint every physical counter agrees with its natural offset. -/
theorem advance_val_of_lt (a : Word w) (k : ℕ) (h : a.val+k < 2^w) :
    (advance k a).val = a.val+k := (advance_val k a).trans (Nat.mod_eq_of_lt h)

/-- The logical four-field reads emitted by a burst with the indicated old-word choices. -/
def claimed (address tick : ℕ) : List (Word w) → List (TeamRecords.Record (Word w))
  | [] => []
  | v :: vs => ⟨address,tick,v,v⟩ :: claimed (address+1) (tick+1) vs

/-- The old words are exactly the free fields of the paper's consecutive read accesses. -/
theorem claimed_matches (a t : ℕ) (vs : List (Word w)) :
    TeamRecords.Matches (TeamRecords.readBurst a t vs.length) (claimed a t vs) := by
  induction vs generalizing a t with
  | nil => exact .nil
  | cons _ vs ih => exact .cons rfl (ih _ _)

/-- Decoding every physical slot yields precisely the canonical widened pair expansion
of the paper's read records, even when the last read is at the greatest word address. -/
theorem records_decode (a t : Word w) (vs : List (Word w))
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (records a t vs).map WordRecord.record =
      ((claimed a.val t.val vs).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih =>
    have first : (TeamBurstProbeStep.pair a t v).map WordRecord.record =
        TeamRecords.pair (TeamProbeEmit.widenRecord ⟨a.val,t.val,v,v⟩) := rfl
    simp only [records, List.map_append, claimed, List.map_cons, List.flatMap_cons, first]
    congr 1
    by_cases e : vs = []
    · subst vs; rfl
    have pos := List.length_pos_iff.mpr e
    simp only [List.length_cons] at ha ht
    have a' : (next a).val = a.val+1 := Nat.mod_eq_of_lt (by omega)
    have t' : (next t).val = t.val+1 := Nat.mod_eq_of_lt (by omega)
    have rest := ih (next a) (next t) (by rw [a']; omega) (by rw [t']; omega)
    simpa only [a',t'] using rest

/-- Replacing the guesses with actual memory yields the canonical shared-memory transcript. -/
theorem claimed_true (m : ℕ → Word w) (a t q : ℕ) :
    claimed a t (List.ofFn fun i : Fin q => m (a+i.val)) =
      TeamRecords.transcript m (TeamRecords.readBurst a t q) := by
  rw [← List.append_nil (TeamRecords.readBurst (Word := Word w) a t q),
    TeamRecords.transcript_readBurst]
  simp only [TeamRecords.transcript,List.append_nil]
  induction q generalizing a t with
  | zero => rfl
  | succ q ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [claimed,Fin.val_zero,Nat.add_zero,Fin.val_succ,List.cons.injEq,true_and]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (a+1) (t+1)

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamEventRecords.lean
section

/-! # From physical callback rows to the chronological team transcript

The register interpreter chooses a list of old words for each event. Zipping this list
with its prescribed memory accesses reconstructs the four logical fields tested by the
global sorter. The same reconstruction applies across all instruction and block boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamEventRecords

open VPVNP RAMSerialization TeamRAM
open BurstRAM (Word Memory)
variable {w : ℕ}

/-- Reconstruct the four fields at an instruction from its chosen previous words. -/
def eventFields (t : ℕ) (e : Event w) : List (TeamRecords.Record (Word w)) :=
  List.zipWith TeamRecords.Access.record (e.action.accesses t) e.old

/-- Chronological concatenation of the fields produced at each charged instruction. -/
def historyFields : ℕ → List (Event w) → List (TeamRecords.Record (Word w))
  | _, [] => []
  | t, e :: es => eventFields t e ++ historyFields (t+(1+e.action.extra)) es

private theorem zip_old {α : Type*} (as : List (TeamRecords.Access α)) (vs : List α)
    (h : as.length = vs.length) :
    (as.zipWith TeamRecords.Access.record vs).map TeamRecords.Record.before = vs ∧
      TeamRecords.Matches as (as.zipWith TeamRecords.Access.record vs) := by
  induction as generalizing vs with
  | nil => have he := List.length_eq_zero_iff.mp h.symm; subst vs; exact ⟨rfl,.nil⟩
  | cons a as ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      obtain ⟨ho,hm⟩ := ih vs (Nat.succ.inj h)
      exact ⟨congrArg (v :: ·) ho,.cons rfl hm⟩

/-- The number of probes specified by an action is independent of its starting clock. -/
theorem access_length (act : TeamTranscript.Action (Word w)) (t : ℕ) :
    (act.accesses t).length = match act with
      | .ordinary none => 0
      | .ordinary (some _) => 1
      | .burst _ q => q := by
  cases act with
  | ordinary v => cases v <;> rfl
  | burst a q =>
    change (TeamRecords.readBurst (Word := Word w) a t q).length = q
    induction q generalizing a t with
    | zero => rfl
    | succ q ih => exact congrArg (·+1) (ih (t+1) (a+1))

/-- Each locally executed instruction supplies exactly one previous word per access. -/
theorem arity_of_advance {S : Type*} (i : Instr w S) (e : Event w) (next : S)
    (act : i.action = some e.action) (go : i.advance e.choices e.old = some (next,e.sign))
    (t : ℕ) : (e.action.accesses t).length = e.old.length := by
  rcases e with ⟨ac,vs,bs,sg⟩
  cases i with
  | accept | reject => contradiction
  | call a q run nxt =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some ac at act
    split at act <;> try contradiction
    cases act
    change (if vs.length = q then (run vs bs).map _ else none) = some _ at go
    split at go <;> try contradiction
    rw [access_length]; exact ‹vs.length=q›.symm
  | localStep nxt sign | choose nxt | load a nxt | store a v nxt =>
    cases act
    cases vs with
    | nil => cases bs <;> first | rfl | contradiction
    | cons v vs =>
      cases bs with
      | nil => cases vs <;> first | rfl | contradiction
      | cons b bs => cases bs <;> cases vs <;> first | rfl | contradiction

/-- Local register replay has the exact per-event word counts, including signed calls. -/
theorem arity_of_local {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (h : Local P s es) : ∀ e ∈ es, ∀ t, (e.action.accesses t).length = e.old.length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    obtain ⟨act,next,go,rest⟩ := h
    intro f hf t
    rcases List.mem_cons.mp hf with rfl | hf
    · exact arity_of_advance _ _ _ act go t
    · exact ih rest _ hf t

/-- A physically reconstructed history satisfies both local field matching and the exact
segmentation and old-word readout required by the native RAM path predicate. -/
theorem history_spec (t : ℕ) (es : List (Event w))
    (arity : ∀ e ∈ es, ∀ i, (e.action.accesses i).length = e.old.length) :
    TeamRecords.Matches (TeamTranscript.probes Event.action t es) (historyFields t es) ∧
      Claims t es (historyFields t es) := by
  induction es generalizing t with
  | nil => exact ⟨.nil,rfl⟩
  | cons e es ih =>
    have hs := arity e (.head _) t
    obtain ⟨fields,matchHead⟩ := zip_old (e.action.accesses t) e.old hs
    obtain ⟨matchTail,claimsTail⟩ := ih (t+(1+e.action.extra))
      (fun x hx => arity x (List.mem_cons_of_mem _ hx))
    have hlen : (eventFields t e).length = (e.action.accesses t).length := matchHead.length_eq.symm
    refine ⟨List.rel_append matchHead matchTail, ?_⟩
    simpa only [Claims,historyFields,←hlen,List.take_left,List.drop_left] using And.intro (show (eventFields t e).map TeamRecords.Record.before = e.old from fields) claimsTail

private theorem zip_eq_of_matches {α : Type*} {as : List (TeamRecords.Access α)} {rs : List (TeamRecords.Record α)}
    (h : TeamRecords.Matches as rs) :
    as.zipWith TeamRecords.Access.record (rs.map TeamRecords.Record.before) = rs := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h.symm ih

/-- The matched, segmented chronological fields are uniquely reconstructed from the
actual instruction events, with no freedom in any sorting payload. -/
theorem history_eq_of_claims (t : ℕ) (es : List (Event w)) (rs : List (TeamRecords.Record (Word w)))
    (matchRows : TeamRecords.Matches (TeamTranscript.probes Event.action t es) rs)
    (claims : Claims t es rs) : historyFields t es = rs := by
  induction es generalizing t rs with
  | nil => exact claims.symm
  | cons e es ih =>
    let n := (e.action.accesses t).length
    obtain ⟨fields,rest⟩ := claims
    have h := List.forall₂_take n matchRows
    have h' := List.forall₂_drop n matchRows
    simp only [TeamTranscript.probes,n,List.take_left] at h
    simp only [TeamTranscript.probes,n,List.drop_left] at h'
    have one : eventFields t e = rs.take n := by
      unfold eventFields
      rw [← fields]
      exact zip_eq_of_matches h
    rw [historyFields,one,ih _ _ h' rest,List.take_append_drop]

/-- Exact chronological memory correctness of the reconstructed event fields. -/
theorem history_eq_transcript_iff {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (localRun : Local P s es) (m : Memory w) (t : ℕ) :
    historyFields t es = TeamRecords.transcript m (TeamTranscript.probes Event.action t es) ↔ Correct m es := by
  have hc := (history_spec t es (arity_of_local localRun)).2
  rw [← claims_transcript_iff m t es]
  exact ⟨fun h => h ▸ hc, history_eq_of_claims t es _ (TeamRecords.matches_transcript ..)⟩

/-- Consecutive blocks reassemble at their charged global times, even if either block is
empty. The result is independent of where the legal handoffs were placed. -/
theorem history_append (t : ℕ) (xs ys : List (Event w)) :
    historyFields t (xs++ys) = historyFields t xs ++
      historyFields (t + RAMBuckets.cost (fun e => e.action.extra) xs) ys := by
  induction xs generalizing t with
  | nil => simp [historyFields,RAMBuckets.cost]
  | cons e es ih =>
    simp only [List.cons_append,historyFields,ih,RAMBuckets.cost,List.append_assoc]
    simp only [Nat.add_assoc]

/-- The logical burst fields are exactly the ones encoded by the physical iterator. -/
theorem burst_fields (a t : ℕ) (vs : List (Word w)) (bs : List Bool) (sg : Sign) :
    eventFields t ⟨.burst a vs.length,vs,bs,sg⟩ = TeamBurstProbe.claimed a t vs := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih => exact congrArg (⟨a,t,v,v⟩ :: ·) (ih (a+1) (t+1))

/-- Both real sorting slots produced by the physical ordinary load/store implement its
logical event, including the checked previous word on an overwrite. -/
theorem ordinary_decode {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    ((TeamMemoryCallback.pair op reg t old).map WordRecord.record) =
      ((eventFields t.val ⟨act,[old],bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  cases op <;> rfl

/-- The physical consecutive-read slots and the ordinary slots use precisely the same
reconstruction from event fields, with the common widened sorter representation. -/
theorem burst_decode (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (TeamBurstProbe.records a t vs).map WordRecord.record =
      ((eventFields t.val ⟨.burst a.val vs.length,vs,bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  rw [burst_fields]
  exact TeamBurstProbe.records_decode _ _ _ ha ht

/-- The physical read/write fields seen after deserializing the sorter's paired slots. -/
def physicalFields (t : ℕ) (e : Event w) : List (RAMMemory.Record (Word (w+1))) :=
  ((eventFields t e).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair

private def pack (x : RAMMemory.Record (Word w)) : WordRecord w :=
  ⟨x.kind, Fin.ofNat (2^w) x.address, x.value, Fin.ofNat (2^w) x.startCost, Fin.ofNat (2^w) x.ordinal⟩

private theorem pack_record (r : WordRecord w) : pack r.record = r := by
  obtain ⟨k,a,v,t,i⟩ := r
  have bounded (x : Word w) : Fin.ofNat (2^w) x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp only [pack,WordRecord.record,bounded]

/-- Typed sorter slots reconstructed from the physical fields. On every admitted memory
callback these are exactly the emitted words. -/
def physicalSlots (t : ℕ) (e : Event w) : List (WordRecord (w+1)) :=
  (physicalFields t e).map pack

/-- All physical slots appended by a local block at its charged starting tick. -/
def historySlots : ℕ → List (Event w) → List (WordRecord (w+1))
  | _, [] => []
  | t, e :: es => physicalSlots t e ++ historySlots (t+(1+e.action.extra)) es

/-- A verified decode determines the complete typed buffer append, without extra framing
or bounds hypotheses. -/
theorem physicalSlots_of_decode (t : ℕ) (e : Event w) (slots : List (WordRecord (w+1)))
    (h : slots.map WordRecord.record = physicalFields t e) : physicalSlots t e = slots := by
  rw [physicalSlots,← h,List.map_map]
  simp only [Function.comp_def,pack_record]
  exact List.map_id slots

/-- The staged ordinary callback appends exactly these typed words. -/
theorem ordinary_slots {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    TeamMemoryCallback.pair op reg t old = physicalSlots t.val ⟨act,[old],bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (ordinary_decode ..)).symm

/-- The mounted private-input loop appends the corresponding typed consecutive rows. -/
theorem burst_slots (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    TeamBurstProbe.records a t vs = physicalSlots t.val ⟨.burst a.val vs.length,vs,bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (burst_decode a t vs bs sg ha ht)).symm

end TeamEventRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyRows.lean
section

/-! # Chronology of the interleaved physical team rows

Each real sorter block starts with the local literal and exterior input, followed by
that processor's successive ordinary and burst probes. The complete rows are a
permutation of the logical chronology, with every physical phase and payload fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord)
variable {w r : ℕ}

/-- Charged time offset of a real site's first instruction, before adding the initial tick. -/
def blockOffset (blocks : Fin r → List (Event w)) (j : Fin r) : ℕ :=
  RAMBuckets.cost (fun e => e.action.extra) ((List.ofFn blocks).take j.val).flatten

/-- Typed slots appended by the real instruction interpreter. -/
abbrev historySlots {w : ℕ} := @TeamEventRecords.historySlots w

/-- Local chronological four-word fields in the real buffer's interleaved order. -/
def rowFields (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    (historyFields (1+blockOffset blocks j) (blocks j)).map widenRecord

/-- Typed slots entering the real processor's final memory pass. -/
def realRows (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (WordRecord (w+1)) :=
  TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    historySlots (1+blockOffset blocks j) (blocks j)

/-- Logical chronology, with all initializations preceding the whole block trace. -/
def chronology (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) 0 (List.ofFn input).flatten ++
    (historyFields 1 (List.ofFn blocks).flatten).map widenRecord

private theorem probes_append (k a : ℕ) (xs ys : List Bool) :
    TeamTapeInputEmit.probes k a (xs++ys) = TeamTapeInputEmit.probes k a xs ++
      TeamTapeInputEmit.probes k (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons x xs ih =>
    simp only [List.cons_append,TeamTapeInputEmit.probes,ih,List.length_cons]
    rw [show a+1+xs.length = a+(xs.length+1) by omega]

private theorem flatten_input (k a : ℕ) (input : Fin r → List Bool) :
    (List.ofFn fun j => TeamTapeInputEmit.probes k (a+TeamTapeInputEmit.rowStart input j) (input j)).flatten =
      TeamTapeInputEmit.probes k a (List.ofFn input).flatten := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, probes_append]
    simp only [TeamTapeInputEmit.rowStart, Fin.val_zero, List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero]
    congr 1
    rw [← ih (a+(input 0).length) (fun i => input i.succ)]
    simp [TeamTapeInputEmit.rowStart,List.ofFn_succ,Nat.add_assoc]

private theorem flatten_blocks (t : ℕ) (blocks : Fin r → List (Event w)) :
    (List.ofFn fun j => historyFields (t+blockOffset blocks j) (blocks j)).flatten =
      historyFields t (List.ofFn blocks).flatten := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, history_append]
    simp only [blockOffset,Fin.val_zero,List.take_zero,List.flatten_nil,RAMBuckets.cost,Nat.add_zero]
    congr 1
    rw [← ih (t+RAMBuckets.cost (fun e => e.action.extra) (blocks 0)) (fun i => blocks i.succ)]
    simp [blockOffset,List.ofFn_succ,Nat.add_assoc]

private theorem interleave {α : Type*} (xs ys : Fin r → List α) :
    ((List.ofFn xs).flatten++(List.ofFn ys).flatten).Perm
      (List.ofFn fun j => xs j++ys j).flatten := by
  have h := List.flatMap_append_perm (List.ofFn (id : Fin r → Fin r)) xs ys
  simpa only [List.flatMap_def,List.map_ofFn,Function.comp_id,Function.comp_def,id_eq] using h

/-- Reading all real rows changes only the placement of the time-zero records. -/
theorem chronology_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    (chronology input blocks).Perm (List.ofFn (rowFields input blocks)).flatten := by
  have init := flatten_input (w+1) 0 input
  simp only [Nat.zero_add] at init
  have events := congrArg (List.map (TeamProbeEmit.widenRecord (w := w))) (flatten_blocks 1 blocks)
  simp only [List.map_flatten,List.map_ofFn,Function.comp_def] at events
  unfold chronology
  rw [← init,←events]
  exact interleave _ _

private theorem physicalSlots_decode (t : ℕ) (e : Event w)
    (hf : ∀ z ∈ (eventFields t e).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (physicalSlots t e).map WordRecord.record = physicalFields t e := by
  have he := TeamTapeSorting.packRow_decode ((eventFields t e).map widenRecord) hf
  rw [physicalSlots_of_decode t e _ he]
  exact he

/-- The actual bit-level block emission decodes to all and only its widened logical fields. -/
theorem historySlots_decode (t : ℕ) (es : List (Event w))
    (hf : ∀ z ∈ (historyFields t es).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (historySlots t es).map WordRecord.record =
      ((historyFields t es).map widenRecord).flatMap TeamRecords.pair := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,List.map_append,List.flatMap_append]
    have hs := physicalSlots_decode t e (fun z hz => hf z (by simpa [historyFields] using Or.inl hz))
    have ht := ih (t+(1+e.action.extra)) (fun z hz => hf z (by simpa [historyFields] using Or.inr hz))
    rw [hs,ht,physicalFields]

/-- Under the word bounds each real processor's typed buffer is exactly the canonical
pair encoding of its interleaved row. -/
theorem realRows_eq_packRow (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (size : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z) :
    realRows input blocks j = TeamTapeSorting.packRow (rowFields input blocks j) hf := by
  apply (List.map_injective_iff.mpr WordRecord.record_injective)
  rw [TeamTapeSorting.packRow_decode,realRows,List.map_append,TeamTapeInputEmit.records_decode _ size,
    historySlots_decode _ _ (fun z hz => hf z (List.mem_append_right _ hz))]
  simp only [rowFields,List.flatMap_append]

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyBounds.lean
section

/-! # Word bounds and slot capacity of the interleaved processor rows

The interval check permits a burst ending exactly at the word modulus. Each accessed
address still lies strictly below that endpoint. A chronological instruction consumes
one tick plus its burst length. Every input bit and every actual probe emits two slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamRAM TeamEventRecords
open BurstRAM (Word)
variable {w r : ℕ} {S : Type*}

private theorem burstBounds (a t q : ℕ) (vs : List (Word w))
    (ha : a+q ≤ 2^w) (ht : t+q ≤ 2^w) :
    ∀ z ∈ (TeamRecords.readBurst a t q).zipWith TeamRecords.Access.record vs,
      z.address < 2^w ∧ z.tick < 2^w := by
  induction q generalizing a t vs with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨by change a < _; omega, by change t < _; omega⟩
      · exact ih (a+1) (t+1) vs (by omega) (by omega) _ h

private theorem fetchedBounds (i : Instr w S) (e : Event w) (t : ℕ)
    (fetch : i.action = some e.action) (time : t+(1+e.action.extra) ≤ 2^w) :
    ∀ z ∈ eventFields t e, z.address < 2^w ∧ z.tick < 2^w := by
  obtain ⟨act,vs,bs,sg⟩ := e
  cases i with
  | accept | reject => contradiction
  | localStep n v | choose n =>
    cases fetch
    simp [eventFields,TeamTranscript.Action.accesses]
  | load a n | store a v n =>
    cases fetch
    have htime : t < 2^w := by change t+(1+0) ≤ 2^w at time; omega
    cases vs <;> simp [eventFields,TeamTranscript.Action.accesses,TeamRecords.Access.record,a.isLt,htime]
  | call a q fn n =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some act at fetch
    split at fetch <;> try contradiction
    cases fetch
    change t+(1+q) ≤ 2^w at time
    exact burstBounds a.val t q vs ‹a.val+q ≤ 2^w› (by omega)

/-- Addresses and ticks of every locally admitted execution are represented without
wraparound, including the last word of a burst reaching the top of address space. -/
theorem historyFields_bounds {P : S → Instr w S} {start : S} {t : ℕ} {es : List (Event w)}
    (localRun : Local P start es) (budget : t+RAMBuckets.cost (fun e => e.action.extra) es ≤ 2^w) :
    ∀ z ∈ historyFields t es, z.address < 2^w ∧ z.tick < 2^w := by
  induction es generalizing start t with
  | nil => simp [historyFields]
  | cons e es ih =>
    obtain ⟨fetch,next,_,rest⟩ := localRun
    change t+((1+e.action.extra)+RAMBuckets.cost _ es) ≤ 2^w at budget
    intro z hz
    rcases List.mem_append.mp hz with head | tail
    · exact fetchedBounds (P start) e t fetch (by omega) _ head
    · exact ih rest (t := t+(1+e.action.extra)) (by omega) _ tail

private theorem inputFits (a : ℕ) (bs : List Bool) (bound : a+bs.length ≤ 2^w) :
    ∀ z ∈ TeamTapeInputEmit.probes (w+1) a bs, TeamTapeSorting.ProbeFits z := by
  induction bs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons b bs ih =>
    simp only [List.length_cons] at bound
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨TeamTapeSorting.doubledAddress_fits (by omega : a < 2^w), Nat.two_pow_pos _⟩
    · exact ih (a+1) (by omega) _ hz

/-- In any real row, the phase ordinal, address and time all fit the widened word.
The hypothesis on the RAM path applies to the joined blocks at their global tick. -/
theorem rowFields_fit {P : S → Instr w S} {start : S} (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) (localRun : Local P start (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun e => e.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w) (j : Fin r) :
    ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z := by
  intro z hz
  have hz' := (chronology_perm input blocks).mem_iff.mpr
    (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩)
  rcases List.mem_append.mp hz' with hi | he
  · exact inputFits 0 _ (by simpa using header) _ hi
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,ht⟩ := historyFields_bounds localRun time v hv
    exact TeamProbeEmit.probeFits_widenRecord v ha ht

/-- The last bit of each physical input segment stays inside the global header. -/
theorem row_input_size (input : Fin r → List Bool) (header : (List.ofFn input).flatten.length ≤ 2^w)
    (j : Fin r) : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1) := by
  let xs := List.ofFn input
  have cut := congrArg (fun ys : List (List Bool) => ys.flatten.length)
    (List.take_append_drop (j.val+1) xs)
  rw [List.flatten_append, List.length_append,
    List.take_succ_eq_append_getElem (by simp [xs]),
    List.flatten_append,List.length_append] at cut
  simp only [xs, List.flatten_cons, List.flatten_nil,List.append_nil,List.getElem_ofFn] at cut
  change (TeamTapeInputEmit.rowStart input j + (input j).length) +
    (xs.drop (j.val+1)).flatten.length = xs.flatten.length at cut
  change xs.flatten.length ≤ 2^w at header
  rw [pow_succ]
  omega

private theorem historyFields_length (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ (TeamTranscript.probes Event.action t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historyFields,TeamTranscript.probes,List.length_append,eventFields,List.length_zipWith]
    exact Nat.add_le_add (Nat.min_le_left ..) (ih _)

/-- One locally charged tick accounts for at most one four-field logical probe. -/
theorem historyFields_length_le (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ RAMBuckets.cost (fun e => e.action.extra) es :=
  (historyFields_length t es).trans (TeamTranscript.probes_spec Event.action t es).1

private theorem pairs_length (xs : List (TeamRecords.Record (Word w))) :
    (xs.flatMap TeamRecords.pair).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    change 2+2*xs.length = 2*(xs.length+1); omega

/-- The concrete sorter occupies exactly two slots for each emitted event record. -/
theorem historySlots_length (t : ℕ) (es : List (Event w)) :
    (historySlots t es).length = 2*(historyFields t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,physicalSlots,physicalFields,List.length_append,
      List.length_map,pairs_length,ih,Nat.mul_add]

/-- Input and instruction slots together fit a physical block of eight slots per
logical block tick when the input segment has at most three bits per tick. -/
theorem realRows_length_le (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (H : ℕ) (header : (input j).length ≤ 3*H)
    (cost : RAMBuckets.cost (fun e => e.action.extra) (blocks j) ≤ H) :
    (realRows input blocks j).length ≤ 8*H := by
  simp only [realRows,List.length_append,TeamTapeInputEmit.length_records,historySlots_length]
  have := (historyFields_length_le (1+blockOffset blocks j) (blocks j)).trans cost
  omega

private theorem input_length (k a : ℕ) (bs : List Bool) :
    (TeamTapeInputEmit.probes k a bs).length = bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact congrArg (·+1) (ih _)

/-- The same physical capacity in the logical-row interface of the sorter. -/
theorem rowFields_length_le (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (H : ℕ) (header : (input j).length ≤ 3*H)
    (cost : RAMBuckets.cost (fun e => e.action.extra) (blocks j) ≤ H) :
    (rowFields input blocks j).length ≤ 4*H := by
  simp only [rowFields,List.length_append,input_length,List.length_map]
  exact Nat.add_le_add header ((historyFields_length_le _ _).trans cost) |>.trans (by omega)

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyMemory.lean
section

/-! # Native memory correctness of the actual per-site sorting rows

The full bit-level input is concatenated once in real-processor order. Initial writes
use time zero, and all later guesses are checked against that same mutable memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord widenAccess)
open TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
variable {w r k e : ℕ}

/-- All input words in chronological address order, including each processor's program
prefix and exterior pins. -/
def inputMemory (w : ℕ) (input : Fin r → List Bool) : Memory w :=
  let bits := (List.ofFn input).flatten
  RAMMemory.initialMemory bits.length (TeamTapeInputEmit.headerWord w bits)

/-- Actual native access sequence, zero-extended onto the doubled-phase sorter. -/
def actions (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Access (Word (w+1))) :=
  let bits := (List.ofFn input).flatten
  (TeamTranscript.accesses Event.action bits.length (TeamTapeInputEmit.headerWord w bits)
    (List.ofFn blocks).flatten).map widenAccess

private theorem widen_probes (hw : 0 < w) (a : ℕ) (bits : List Bool) :
    (TeamTapeInputEmit.probes w a bits).map widenRecord = TeamTapeInputEmit.probes (w+1) a bits := by
  have hh : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have one (b : Bool) : widen (TeamTapeInputEmit.word w b.toNat) = TeamTapeInputEmit.word (w+1) b.toNat := by
    apply Fin.ext
    change b.toNat % 2^w = b.toNat % 2^(w+1)
    rw [Nat.mod_eq_of_lt (by have := b.toNat_le; omega), Nat.mod_eq_of_lt (by have := b.toNat_le; rw [pow_succ]; omega)]
  induction bits generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [TeamTapeInputEmit.probes,List.map_cons,ih]
    exact congrArg (· :: TeamTapeInputEmit.probes (w+1) (a+1) bs)
      (show widenRecord (TeamTapeInputEmit.probe w a b) = TeamTapeInputEmit.probe (w+1) a b from
        by exact congrArg (TeamRecords.Record.mk a 0 (0 : Word (w+1))) (one b))

private theorem chronological (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    chronology input blocks =
      ((TeamTapeInputEmit.probes w 0 (List.ofFn input).flatten) ++ historyFields 1 (List.ofFn blocks).flatten).map widenRecord := by
  simp only [chronology,List.map_append,widen_probes hw]

/-- Every emitted field is an admissible claim for its own native access. The times of
the claims are exactly the ordered logical times, including all time-zero writes. -/
theorem chronology_spec {S : Type*} (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten) :
    TeamRecords.Matches (actions input blocks) (chronology input blocks) ∧ TeamRecords.Timed (actions input blocks) := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw, actions]
  refine ⟨TeamProbeEmit.matches_widen ?_,(TeamProbeEmit.timed_widen_iff _).mpr (TeamTranscript.accesses_timed ..)⟩
  change TeamRecords.Matches (TeamRecords.initialization bits.length h ++ TeamTranscript.probes Event.action 1 es) _
  rw [TeamTapeInputEmit.probes_initialization]
  exact List.rel_append (TeamRecords.matches_transcript ..) (history_spec 1 es (arity_of_local loc)).1

/-- A full widened transcript agrees with the proposed physical fields exactly when
the register path used the actual RAM words initialized by the real raw input. -/
theorem chronology_eq_transcript_iff {S : Type*} (hw : 0 < w) (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) {P : S → Instr w S} {s : S}
    (loc : Local P s (List.ofFn blocks).flatten) :
    chronology input blocks = TeamRecords.transcript (fun _ => 0) (actions input blocks) ↔
      Correct (inputMemory w input) (List.ofFn blocks).flatten := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw,actions,TeamProbeEmit.widen_transcript_iff,TeamTranscript.accesses,
    TeamTapeInputEmit.probes_initialization,TeamRecords.transcript_initialization]
  have start := TeamRecords.transcript_initialization bits.length h []
  simp only [List.append_nil,TeamRecords.transcript] at start
  rw [start,List.append_right_inj]
  exact history_eq_transcript_iff loc _ _

/-- The complete interior bit assignment is unique for each locally valid path on
true memory and a fixed handoff chain. This uses the actual initialized and appended
physical rows, and all virtual sort blocks are checked on their real owners. -/
theorem unique_links_iff_native {S : Type*} (hr : 0 < r) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1)) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k)
    (hi : ∀ j, 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ j, ∀ z ∈ rowFields input blocks j, ProbeFits z)
    (hfit : ∀ j, 2*(rowFields input blocks j).length ≤ 4*2^e)
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten) :
    let x := rowInput e (padRows (realRows input blocks))
    (∃! links : Edge r k w e (w+1) → Bool,
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
        ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      execute P s (inputMemory w input) ((List.ofFn blocks).flatten.map Event.choices) = some (List.ofFn blocks).flatten := by
  have positive : 0 < w := by omega
  have he : realRows input blocks = fun j => packRow (rowFields input blocks j) (hf j) := by
    funext j; exact realRows_eq_packRow _ _ _ (hi j) (hf j)
  obtain ⟨hm,ht⟩ := chronology_spec positive input blocks loc
  dsimp only
  have h := unique_interior_iff hr hw hc frames _ hf hfit hm ht (chronology_perm input blocks)
  dsimp only at h
  rw [he,h,
    chronology_eq_transcript_iff positive input blocks loc,execute_iff]
  exact ⟨fun correct => ⟨loc,correct,rfl⟩, fun h => h.2.1⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyInterior.lean
section

/-! # Individual raw assignments of the team interior

All physical successor, sort-send and boundary bits of a locally replayed block trace
are tested on their real owners. The individual assignment passes exactly when it is
the native one and the trace uses true RAM memory at every guessed word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word Memory)
variable {w r k e : ℕ}

/-- The actual globally addressed physical sorting array of the emitted processor rows. -/
def array (e : ℕ) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :=
  rowInput e (padRows (realRows input blocks))

private theorem occupied_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (hi : ∀ j, 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ j, ∀ z ∈ rowFields input blocks j, ProbeFits z)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    ((chronology input blocks).flatMap TeamRecords.pair).Perm
      (occupied ((2+e)+Nat.clog 2 r) (array e input blocks)) := by
  have cap (v) : (padRows (realRows input blocks) v).length ≤ 4*2^e := by
    by_cases h : v.val < r
    · simpa [padRows,h] using size ⟨v.val,h⟩
    · simp [padRows,h]
  have decode (j) : (realRows input blocks j).map WordRecord.record =
      (rowFields input blocks j).flatMap TeamRecords.pair := by
    rw [realRows_eq_packRow _ _ j (hi j) (hf j),packRow_decode]
  rw [array,occupied_rowInput _ cap,flatten_padRows,List.map_flatten]
  have flat : ((List.ofFn (rowFields input blocks)).flatten.flatMap TeamRecords.pair) =
      ((List.ofFn (realRows input blocks)).map (List.map WordRecord.record)).flatten := by
    simp only [List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,decode,List.flatten_flatten]
  rw [←flat]
  exact (chronology_perm input blocks).flatMap fun _ _ => .refl _

/-- The predicate tested at all real owners for the physically shared edges of one
team, including the possible second virtual block. -/
def OwnerChecks (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool) : Prop :=
  (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
    ∀ j, ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j)

/-- For an arbitrary assignment, the real owner checks determine *every* interior
bit and recover precisely the true native computation. The bounds are on the original
word clock and the actual inputs and emitted buffers. -/
theorem ownerChecks_iff_execute {S : Type*} (hr : 0 < r) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1)) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool)
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun z => z.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    OwnerChecks hw hc input blocks frames links ↔
      links = canonicalLinks hw frames (array e input blocks) ∧
      execute P s (inputMemory w input) ((List.ofFn blocks).flatten.map Event.choices) = some (List.ofFn blocks).flatten := by
  have positive : 0 < w := by omega
  obtain ⟨hm,ht⟩ := chronology_spec positive input blocks loc
  have perm := occupied_perm input blocks (row_input_size input header)
    (rowFields_fit input blocks loc time header) size
  rw [OwnerChecks,valid_links_iff hr hw hc frames _ hm ht perm links,
    chronology_eq_transcript_iff positive input blocks loc,execute_iff]
  tauto

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteEvents.lean
section

/-! # Exact choice streams for the signed processor's instruction events

The physical processor guesses a previous word from high bit to low bit. It consumes
all consecutive old words before taking an instruction or private routine's own
choices. The decoder below realizes this order, including for zero-length bursts
and zero-weight private halts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteEvents

open VPVNP RAMTape BurstRAM TeamSiteChoices TeamPrivateTape

variable {Q Γ : Type} {w p r a m g d : ℕ}

/-- Whether a finite list is the initial segment consumed from the given supply. -/
def Prefix (s : Supply) (bs : List Bool) : Prop := takeBits s bs.length = bs

theorem prefix_nil (s : Supply) : Prefix s [] := rfl

@[simp] theorem prefix_cons_iff (s : Supply) (b : Bool) (bs : List Bool) :
    Prefix s (b::bs) ↔ s 0 = b ∧ Prefix (drop s 1) bs := by
  simp only [Prefix, List.length_cons, prefix_succ, List.cons.injEq]

/-- Split the branch supply at the end of an encoded segment. -/
theorem prefix_append (s : Supply) (x y : List Bool) :
    Prefix s (x ++ y) ↔ Prefix s x ∧ Prefix (drop s x.length) y := by
  simp only [Prefix, List.length_append, prefix_add]
  exact ⟨fun h => List.append_inj h (prefix_length s _), fun ⟨hx,hy⟩ => congrArg₂ List.append hx hy⟩

/-- Decode one fixed-width word in the actual order of the nondeterministic rows. -/
def readWord (w : ℕ) (s : Supply) : Word w :=
  ⟨TapeWord.value (takeBits s w).reverse, by
    simpa only [List.length_reverse, prefix_length] using TapeWord.value_lt (takeBits s w).reverse⟩

@[simp] theorem readWord_bits (s : Supply) :
    (wordBits (readWord w s)).reverse = takeBits s w := by
  have eq : wordBits (readWord w s) = (takeBits s w).reverse := TapeWord.eq_of_length_value
    (by simp) (TapeWord.value_wordBits _)
  simp [eq]

/-- Decode a consecutive sequence of probe guesses, including the empty sequence. -/
def readWords (w : ℕ) : ℕ → Supply → List (Word w)
  | 0, _ => []
  | q+1, s => readWord w s :: readWords w q (drop s w)

@[simp] theorem readWords_length (s : Supply) (q : ℕ) : (readWords w q s).length = q := by
  induction q generalizing s <;> simp [readWords, *]

/-- Each word occupies exactly its advertised width on the physical branch stream. -/
theorem choices_length (vs : List (Word w)) : (TeamBurstProbe.choices vs).length = vs.length*w := by
  induction vs with
  | nil => simp [TeamBurstProbe.choices]
  | cons v vs ih =>
    change ((wordBits v).reverse ++ TeamBurstProbe.choices vs).length = (vs.length+1)*w
    simp only [List.length_append, List.length_reverse, length_wordBits, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Reading words consumes exactly the physical guess prefix. -/
theorem readWords_prefix (s : Supply) (q : ℕ) : Prefix s (TeamBurstProbe.choices (readWords w q s)) := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    rw [readWords, TeamBurstProbe.choices, List.flatMap_cons, prefix_append]
    constructor
    · simp only [Prefix, readWord_bits, prefix_length]
    · change Prefix (drop s (wordBits (readWord w s)).reverse.length) (TeamBurstProbe.choices _)
      simpa only [List.length_reverse, length_wordBits] using ih (drop s w)

/-- A well-sized list of claimed words is uniquely determined by its encoded prefix. -/
theorem readWords_eq (s : Supply) (vs : List (Word w)) (h : Prefix s (TeamBurstProbe.choices vs)) :
    readWords w vs.length s = vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head, tail⟩ := (prefix_append s (wordBits v).reverse (TeamBurstProbe.choices vs)).mp h
    have bits : (wordBits (readWord w s)).reverse = (wordBits v).reverse := by
      simpa only [readWord_bits, Prefix, List.length_reverse, length_wordBits] using head
    have eq : readWord w s = v := by
      apply Fin.ext
      simpa only [List.reverse_reverse, TapeWord.value_wordBits] using
        congrArg TapeWord.value (congrArg List.reverse bits)
    rw [List.length_cons, readWords, eq, ih (drop s w) (by simpa only [List.length_reverse, length_wordBits] using tail)]

/-- Run a private table on a supply, collecting only the bits at actual choice rows. -/
def readPrivate (P : Table Q d) : ℕ → Q → (Fin d → Track) → Supply →
    Option (List Bool × Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | fuel+1, q, t, s => match P q (heads t) with
    | .halt accept neg => some ([], if accept then some neg else none, t)
    | .one c => readPrivate P fuel c.next (c.apply t) s
    | .two l r =>
      let b := s 0
      let c := if b then r else l
      (readPrivate P fuel c.next (c.apply t) (drop s 1)).map (fun z => (b :: z.1, z.2))

/-- The supply evaluator follows exactly the finite native path, with no surplus
or missing choice allowed. This also covers rejecting private halts. -/
theorem readPrivate_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (s : Supply) (bs : List Bool) (out : Option Bool) (u : Fin d → Track) :
    readPrivate P fuel q t s = some (bs,out,u) ↔
      TeamPrivateCall.evaluate P fuel q t bs = some (out,u) ∧ Prefix s bs := by
  induction fuel generalizing q t bs s with
  | zero => simp [readPrivate, TeamPrivateCall.evaluate]
  | succ fuel ih =>
    cases h : P q (heads t) with
    | halt acc neg =>
      cases bs <;> simp [readPrivate, TeamPrivateCall.evaluate, h, prefix_nil]
    | one c => simpa [readPrivate, TeamPrivateCall.evaluate, h] using ih c.next (c.apply t) s bs
    | two l r =>
      cases bs with
      | nil => simp [readPrivate, TeamPrivateCall.evaluate, h, Option.map_eq_some_iff]
      | cons b bs =>
        by_cases hb : s 0 = b
        · simp only [readPrivate, TeamPrivateCall.evaluate, h, hb, prefix_cons_iff, true_and]
          rw [Option.map_eq_some_iff]
          constructor
          · rintro ⟨⟨cs,z,v⟩, he, heq⟩
            obtain ⟨rfl,rfl,rfl⟩ : cs = bs ∧ z = out ∧ v = u := by simpa using heq
            exact (ih ..).mp he
          · intro he; exact ⟨(bs,out,u), (ih ..).mpr he, rfl⟩
        · simp [readPrivate, TeamPrivateCall.evaluate, h, hb, Option.map_eq_some_iff]

/-- The native signed macros appearing in the instruction model. -/
noncomputable def macros (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ) : TeamOpcode.Macros w a :=
  fun j => (lib j).eval fuel

/-- Instruction-level branch prefix after reading every guessed word. -/
noncomputable def branches (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) : Option (List Bool) :=
  match out with
  | .native (.choose ..) => some [s 0]
  | .call j .. =>
    let M := lib j
    (readPrivate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) s).map Prod.fst
  | _ => some []

/-- Number of old-word guesses required by a fetched action. -/
def probes : TeamTranscript.Action (Word w) → ℕ
  | .ordinary none => 0
  | .ordinary (some _) => 1
  | .burst _ q => q

/-- A generated event and its successor architectural state. -/
structure Next (w p r : ℕ) where
  /-- Full external action, claimed previous words, native choices and returned sign. -/
  event : TeamRAM.Event w
  /-- Architectural continuation selected by this instruction. -/
  state : TeamOpcode.State w p r

/-- Concatenate the processor's word-guess choices and the instruction's native choices. -/
def Next.bits (z : Next w p r) := TeamBurstProbe.choices z.event.old ++ z.event.choices

/-- Decode the actual signed RAM event on a branch supply. The cap and address range
are checked before any guess. Native halts and invalid instructions have no event. -/
noncomputable def generate (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) : Option (Next w p r) := do
  let i := out.action (macros lib fuel) bank
  let act ← i.action
  guard (act.extra ≤ cap)
  let vs := readWords w (probes act) s
  let bs ← branches lib fuel out vs (drop s (probes act * w))
  let (next, sign) ← i.advance bs vs
  return ⟨⟨act, vs, bs, sign⟩, next⟩


/-- The external action fixes the number of old words of every enabled transition. -/
theorem old_length {S : Type*} {i : TeamRAM.Instr w S} {act bs vs t sg}
    (action : i.action = some act) (adv : i.advance bs vs = some (t, sg)) :
    vs.length = probes act := by
  cases i with
  | accept | reject => contradiction
  | localStep | choose | load | store =>
    obtain rfl := Option.some.inj action
    rcases vs with _ | ⟨v, _ | ⟨u,vs⟩⟩ <;> rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩ <;>
      first | rfl | contradiction
  | call addr q run next =>
    by_cases h : addr.val+q ≤ 2^w
    · obtain rfl : TeamTranscript.Action.burst addr.val q = act := by simpa [TeamRAM.Instr.action,h] using action
      by_contra hq
      change vs.length ≠ q at hq
      simp [TeamRAM.Instr.advance, hq] at adv
    · simp [TeamRAM.Instr.action,h] at action

private theorem private_branches_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (j : Fin a) (addr len : Fin r) (pc : Fin p) (vs : List (Word w)) (s : Supply) (bs : List Bool) :
    branches lib fuel (.call j addr len pc) vs s = some bs ↔
      (∃ sign, (lib j).eval fuel vs bs = some sign) ∧ Prefix s bs := by
  change ((readPrivate _ _ _ _ _).map Prod.fst = some _) ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨cs,out,u⟩, hr, rfl⟩
    obtain ⟨he,hp⟩ := (readPrivate_iff ..).mp hr
    exact ⟨⟨TeamPrivateCall.sign out, by simp [TeamSite.Macro.eval,he]⟩,hp⟩
  · rintro ⟨⟨sign, he⟩, hp⟩
    obtain ⟨⟨out,u⟩,hr,_⟩ := Option.map_eq_some_iff.mp he
    exact ⟨(bs,out,u), (readPrivate_iff ..).mpr ⟨hr,hp⟩,rfl⟩

private theorem branches_prefix (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) (bs : List Bool)
    (h : branches lib fuel out vs s = some bs) : Prefix s bs := by
  cases out with
  | sign => obtain rfl := Option.some.inj h; rfl
  | call j addr len pc => exact ((private_branches_iff ..).mp h).2
  | native cb =>
    cases cb <;> obtain rfl := Option.some.inj h <;> rfl

private theorem branches_of_advance (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (vs : List (Word w))
    (s : Supply) (bs : List Bool) {t sg}
    (ha : (out.action (macros lib fuel) bank).advance bs vs = some (t,sg))
    (hp : Prefix s bs) : branches lib fuel out vs s = some bs := by
  cases out with
  | call j addr len pc =>
    apply (private_branches_iff ..).mpr
    change (if vs.length = _ then ((lib j).eval fuel vs bs).map _ else none) = some (t,sg) at ha
    split at ha
    · obtain ⟨z,he,_⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨⟨z,he⟩,hp⟩
    · contradiction
  | sign =>
    cases bs <;> first | rfl | contradiction
  | native cb =>
    cases cb with
    | choose =>
      rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩
      · contradiction
      · change some [s 0] = some [b]
        rw [(prefix_cons_iff ..).mp hp |>.1]
      · contradiction
    | next | read | write | accept | reject | returnState =>
      cases bs <;> first | rfl | contradiction

/-- A successful event follows the fetched transition and the exact physical choice
prefix. Conversely each event with those properties is the decoder's unique result. -/
theorem generate_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) (z : Next w p r) :
    generate lib fuel cap bank out s = some z ↔
      (out.action (macros lib fuel) bank).action = some z.event.action ∧
      (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ cap ∧ Prefix s z.bits := by
  constructor
  · intro hg
    simp only [generate, bind, Option.bind_eq_some_iff] at hg
    obtain ⟨act,ha,u,guardOk,bs,hb,⟨t,sg⟩,hn,hz⟩ := hg
    have hc : act.extra ≤ cap := by by_contra h; simp [h] at guardOk
    obtain rfl := Option.some.inj hz
    refine ⟨ha,hn,hc,(prefix_append ..).mpr ⟨readWords_prefix ..,?_⟩⟩
    simpa only [choices_length, readWords_length] using branches_prefix lib fuel out _ _ bs hb
  · rintro ⟨ha,hn,hc,hp⟩
    obtain ⟨hw,hb⟩ := (prefix_append ..).mp hp
    have hl := old_length ha hn
    have hv : readWords w (probes z.event.action) s = z.event.old := hl ▸ readWords_eq s z.event.old hw
    have hb' := branches_of_advance lib fuel bank out z.event.old
      (drop s (probes z.event.action * w)) z.event.choices hn (by simpa only [choices_length, hl] using hb)
    rcases z with ⟨⟨act,vs,bs,sg⟩,t⟩
    simp only at ha hn hc hv hb'
    simp [generate, ha, hc, hv, hb', hn]

/-- Any locally valid event within the burst cap can be replayed with its own finite
choice list as a prefix; the extension contributes no extra choices. -/
theorem generate_extend (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (z : Next w p r)
    (act : (out.action (macros lib fuel) bank).action = some z.event.action)
    (adv : (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign))
    (bounded : z.event.action.extra ≤ cap) :
    generate lib fuel cap bank out (extend z.bits) = some z :=
  (generate_iff ..).mpr ⟨act,adv,bounded,prefix_extend _⟩


/-- For an admissibly clocked private machine, a call produces an event on every
supply exactly when both its size and its address interval pass the physical checks. -/
theorem call_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (j : Fin a) (addr len : Fin r) (pc : Fin p) (s : Supply)
    (bound : (bank.reg len).val ≤ cap → (bank.reg addr).val + (bank.reg len).val ≤ 2^w →
      (lib j).bounded fuel (readWords w (bank.reg len).val s)) :
    (generate lib fuel cap bank (.call j addr len pc) s).isSome ↔
      (bank.reg len).val ≤ cap ∧ (bank.reg addr).val + (bank.reg len).val ≤ 2^w := by
  let q := (bank.reg len).val
  let x := (bank.reg addr).val
  let vs := readWords w q s
  let rest := drop s (q*w)
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨ha,_,hc,_⟩ := (generate_iff ..).mp hz
    change (if x+q ≤ 2^w then some (.burst x q) else none) = some z.event.action at ha
    split at ha
    · rename_i valid
      rw [← Option.some.inj ha] at hc
      exact ⟨hc,valid⟩
    · contradiction
  · rintro ⟨hq,hx⟩
    obtain ⟨b,n,_,_,out,u,_,he⟩ := (lib j).prefix_run vs (bound hq hx) rest
    let bs := takeBits rest b
    let sg := TeamPrivateCall.sign out
    let event : TeamRAM.Event w := ⟨.burst x q,vs,bs,sg⟩
    refine ⟨⟨event, ⟨pc, bank.reg⟩⟩,(generate_iff ..).mpr ⟨?_,?_,hq,?_⟩⟩
    · change (if x+q ≤ 2^w then some (TeamTranscript.Action.burst (Word := Word w) x q) else none) = some (.burst x q)
      exact ite_eq_left hx
    · change (if vs.length = q then ((lib j).eval fuel vs bs).map _ else none) = _
      simp only [show vs.length = q from readWords_length .., ↓reduceIte]
      rw [show (lib j).eval fuel vs bs = some sg from he]; rfl
    · apply (prefix_append ..).mpr
      refine ⟨readWords_prefix ..,?_⟩
      change Prefix (drop s (TeamBurstProbe.choices vs).length) bs
      simp only [Prefix, bs, prefix_length, choices_length, vs, readWords_length, rest]

/-- An ordinary instruction produces an event precisely when it admits an external action;
invalid and terminal callbacks consume no event choices. -/
theorem native_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (cb : ISA.Callback p r) (s : Supply) :
    (generate lib fuel cap bank (.native cb) s).isSome ↔
      ((TeamOpcode.Exit.native cb).action (macros lib fuel) bank).action.isSome := by
  cases cb <;> simp [generate, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
    TeamRAM.Instr.action, TeamRAM.Instr.advance, TeamTranscript.Action.extra, probes, readWords, branches]

/-- Any reachable clocked macro gets an event whenever the fetched action exists and
its extra charge fits the cap. The test applies equally to every supplied choice stream. -/
theorem generate_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply)
    (bound : ∀ j vs, vs.length ≤ cap → (lib j).bounded fuel (vs : List (Word w))) :
    (generate lib fuel cap bank out s).isSome ↔
      ∃ act, (out.action (macros lib fuel) bank).action = some act ∧ act.extra ≤ cap := by
  cases out with
  | call j addr len pc =>
    rw [call_isSome_iff lib fuel cap bank j addr len pc s (fun h _ => bound _ _ (by simpa using h))]
    by_cases h : (bank.reg addr).val + (bank.reg len).val ≤ 2^w <;>
      simp [TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamTranscript.Action.extra,h]
  | sign =>
    simp [generate, TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamRAM.Instr.advance,
      TeamTranscript.Action.extra, probes, readWords, branches]
  | native cb =>
    rw [native_isSome_iff]
    cases cb <;> simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
      TeamRAM.Instr.action, TeamTranscript.Action.extra]

end TeamSiteEvents

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteWitness.lean
section

/-! # Recovering the unique finite choice prefix from a physical terminal witness

The RAM can be followed on any infinite branch supply. The deterministic replay
of a finite site witness is unaffected by appending unused choices. Two terminal
witnesses which start on prefixes of the same supply therefore have exactly the
same consumed bits, physical time, control and final stacks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteWitness

open VPVNP.RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (terminal_unique)

variable {K Q : Type} [DecidableEq K]

/-- Extending a choice list changes neither the instruction sequence nor any stack,
and the added bits all survive into the returned suffix. -/
theorem append_choices {C : StackCode K Q} {n q choices s t rest out}
    (h : StackRuns (replay C) n (q,choices) s (t,rest) out) (xs : List Bool) :
    StackRuns (replay C) n (q,choices++xs) s (t,rest++xs) out := by
  let labels (z : Q × List Bool) := (z.1, z.2++xs)
  have lifted := h.lift id Function.injective_id labels s (target := replay C) (by
    rintro ⟨q,bs⟩ hc
    rw [replay, replay]
    cases row : C q with
    | choose l r =>
      cases bs with
      | nil => simp [replay,row] at hc
      | cons b tail => simp only [labels,List.cons_append,StackOp.rename]
    | _ => simp [labels,StackOp.rename,Function.comp_def])
  have eq (v : Stacks K) : installStacks id s v = v := funext fun u => installStacks_at Function.injective_id ..
  simpa only [labels,eq] using lifted

private theorem extension (u : Supply) (xs : List Bool) (hp : Prefix u xs) {n : ℕ} (hn : xs.length ≤ n) :
    xs ++ takeBits (drop u xs.length) (n-xs.length) = takeBits u n := by
  rw [← show takeBits u xs.length = xs from hp, prefix_length, ← prefix_add]
  congr 1; omega

/-- Successful or rejecting genuine halts reached on one infinite choice supply consume
the same finite prefix. The outputs, actual elapsed time and entire banks agree. -/
theorem prefix_unique {C : StackCode K Q} (supply : Supply) {x y : List Bool}
    (hx : Prefix supply x) (hy : Prefix supply y) {q s q₁ s₁ q₂ s₂ m n a b}
    (rx : StackRuns (replay C) m (q,x) s (q₁,[]) s₁)
    (ry : StackRuns (replay C) n (q,y) s (q₂,[]) s₂) (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) :
    x = y ∧ m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  let N := max x.length y.length
  let xx := takeBits (drop supply x.length) (N-x.length)
  let yy := takeBits (drop supply y.length) (N-y.length)
  have one := append_choices rx xx
  have two := append_choices ry yy
  rw [show x++xx = takeBits supply N from extension supply x hx (le_max_left ..)] at one
  rw [show y++yy = takeBits supply N from extension supply y hy (le_max_right ..)] at two
  have halt₁ : replay C (q₁, []++xx) = .halt a := by simp [replay, h₁, StackOp.rename]
  have halt₂ : replay C (q₂, []++yy) = .halt b := by simp [replay, h₂, StackOp.rename]
  obtain ⟨time, labels, bank⟩ := terminal_unique one two halt₁ halt₂
  obtain ⟨controls,suffix⟩ := Prod.mk.inj labels
  have hl := congrArg List.length suffix
  simp only [List.nil_append,xx,yy,prefix_length] at hl
  have len : x.length = y.length := by have h := le_max_left x.length y.length; have h' := le_max_right x.length y.length; dsimp [N] at hl; omega
  exact ⟨hx.symm.trans (len ▸ hy), time, controls, bank⟩

end TeamSiteWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteSupplyGuard.lean
section

/-! # Terminal and callback cases of the processor guard

The pre-instruction countdown examines the same burst length used by the
prepared opcode. After it has admitted that opcode, every bounded native
private routine has a branch on every supply. The only rejecting callbacks
are a native rejection or a private interval exceeding the word address space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- Typed exit produced by the real processor's pre-instruction guard. -/
abbrev exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :=
  (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).1

/-- Decode the event belonging to the prepared callback. -/
noncomputable def decode (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r)
    (c : Window w) (supply : Supply) :=
  let prep := TeamOpcode.prepare P pub s
  generate lib fuel c.cap.val prep.2 prep.1 supply

/-- Whenever dispatch selects an actual private callback, the pre-instruction
guard charged exactly the length in that callback's live register bank. -/
theorem preparedBurst (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) {j : Fin a} {addr len : Fin r} {next : Fin p}
    (out : (TeamOpcode.prepare P pub s).1 = .call j addr len next) :
    (TeamOpcode.prepare P pub s).2.reg len = opcodeBurst P s := by
  cases tag : P.tag s.pc with
  | sign => simp [TeamOpcode.prepare,tag] at out
  | native =>
    by_cases ok : TeamOpcode.enabled (P.base.code s.pc) s = true <;> simp [TeamOpcode.prepare,tag,ok] at out
  | call i ad le pc =>
    simp only [TeamOpcode.prepare,tag,TeamOpcode.Exit.call.injEq] at out
    rcases out with ⟨rfl,rfl,rfl,rfl⟩
    simp [TeamOpcode.prepare,tag,opcodeBurst,TeamOpcode.State.logged]
  | callReg idReg ad le pc =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val with
    | none => simp [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit] at out
    | some i =>
      simp only [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit,Option.elim_some,
        TeamOpcode.Exit.call.injEq] at out
      rcases out with ⟨rfl,rfl,rfl,rfl⟩
      simp [TeamOpcode.prepare,tag,opcodeBurst,TeamOpcode.State.logged]

/-- The pre-instruction guard and the prepared opcode read the same burst length. -/
theorem kind_burst (P : TeamOpcode.Program p r k a) (s : TeamOpcode.State w p r) :
    (match TeamLocalClock.Loop.kind P s.pc with
      | .burst len => s.reg len
      | _ => 0) = opcodeBurst P s := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamLocalClock.Loop.kind, tag, opcodeBurst]
  | native => cases h : P.base.code s.pc <;> simp [TeamLocalClock.Loop.kind,tag,h,opcodeBurst]

private theorem guarded_callback (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (q : Word w) (out : TeamOpcode.Exit p r a) :
    (TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed q c.cap).1 = .callback out ↔
      out = (TeamOpcode.prepare P pub s).1 ∧ c.Fits q.val := by
  rw [show c.Fits q.val ↔ decision c.block.val c.global.val q.val = .execute from (decision_execute_iff ..).symm]
  cases h : decision c.block.val c.global.val q.val <;> simp [TeamLocalClock.Loop.afterGuard,h,eq_comm]

/-- A callback can only appear after executing its entire local and global charge.
Its prepared exit and read limit match the live table and its source registers. -/
theorem callback_info (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (out : TeamOpcode.Exit p r a)
    (h : exit P pub s c = .callback out) :
    out = (TeamOpcode.prepare P pub s).1 ∧ c.Fits (opcodeBurst P s).val ∧ (opcodeBurst P s).val ≤ c.cap.val := by
  have eq := kind_burst P s
  cases hk : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [exit, TeamLocalClock.Loop.result,hk] at h
  | ordinary =>
    simp only [hk] at eq
    rw [← eq]
    have hd := (guarded_callback P pub s c 0 out).mp (by simpa only [exit, TeamLocalClock.Loop.result,hk] using h)
    exact ⟨hd.1,hd.2,Nat.zero_le _⟩
  | burst len =>
    simp only [hk] at eq
    by_cases hc : s.reg len ≤ c.cap
    · have hd := (guarded_callback P pub s c (s.reg len) out).mp (by
        simpa only [exit, TeamLocalClock.Loop.result,hk,hc,↓reduceIte] using h)
      rw [← eq]
      exact ⟨hd.1,hd.2,hc⟩
    · simp [exit, TeamLocalClock.Loop.result,hk,hc] at h

/-- Handoff occurs before any instruction update and keeps the actual fetched PC. -/
theorem handoff_pc (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (pc : Fin p) (h : exit P pub s c = .handoff pc) : pc = s.pc := by
  cases hk : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [exit,TeamLocalClock.Loop.result,hk] at h
  | ordinary =>
    cases hd : decision c.block.val c.global.val 0 <;>
      simp [exit,TeamLocalClock.Loop.result,hk,TeamLocalClock.Loop.afterGuard,hd] at h
    exact h.symm
  | burst len =>
    by_cases hc : s.reg len ≤ c.cap
    · cases hd : decision c.block.val c.global.val (s.reg len).val <;>
        simp [exit,TeamLocalClock.Loop.result,hk,hc,TeamLocalClock.Loop.afterGuard,hd] at h
      exact h.symm
    · simp [exit,TeamLocalClock.Loop.result,hk,hc] at h

/-- Failure of a prepared callback before taking any physical choices. -/
inductive Invalid (bank : PrivateRAM.LogConfig w p r) : TeamOpcode.Exit p r a → Prop
  | nativeReject : Invalid bank (.native .reject)
  | nativeReturn (src : Fin r) : Invalid bank (.native (.returnState src))
  | badAddress (j : Fin a) (addr len : Fin r) (pc : Fin p)
      (overflow : 2^w < (bank.reg addr).val + (bank.reg len).val) :
      Invalid bank (.call j addr len pc)

/-- A missing event at a real admitted callback has a concrete local rejection cause.
Private timeout is ruled out by the native path clock for every legal input burst. -/
theorem invalid_of_none (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r)
    (c : Window w) (supply : Supply) (admit : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
    (hg : decode P pub lib fuel s c supply = none)
    (bounded : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w))) :
    Invalid (TeamOpcode.prepare P pub s).2 (TeamOpcode.prepare P pub s).1 := by
  let b := (TeamOpcode.prepare P pub s).2
  have cap := (callback_info P pub s c _ admit).2.2
  have no : ¬ ∃ act, ((TeamOpcode.prepare P pub s).1.action (macros lib fuel) b).action = some act ∧
      act.extra ≤ c.cap.val := by
    intro ok
    have yes := (generate_isSome_iff lib fuel c.cap.val b _ supply bounded).mpr ok
    change (decode P pub lib fuel s c supply).isSome at yes
    simp [hg] at yes
  cases h : (TeamOpcode.prepare P pub s).1 with
  | sign => simp [h,TeamOpcode.Exit.action,TeamRAM.Instr.action,TeamTranscript.Action.extra] at no
  | native cb =>
    cases cb with
    | next | choose | read | write => simp [h, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
        TeamRAM.Instr.action,TeamTranscript.Action.extra] at no
    | reject => exact .nativeReject
    | returnState src => exact .nativeReturn src
    | accept =>
      have terminal : P.fetch pub (macros lib fuel) s = .accept := by
        rw [← TeamOpcode.prepare_action,h]; rfl
      have hk := (accept_iff ..).mp terminal
      simp [exit,TeamLocalClock.Loop.result,hk] at admit
  | call j addr len pc =>
    have lim : (b.reg len).val ≤ c.cap.val := by
      rw [show b.reg len = opcodeBurst P s from preparedBurst P pub s h]; exact cap
    apply Invalid.badAddress
    by_contra! ok
    apply no
    rw [h]
    refine ⟨.burst (b.reg addr).val (b.reg len).val, ?_,lim⟩
    change (if (b.reg addr).val + (b.reg len).val ≤ 2^w then some _ else none) = some _
    exact ite_eq_left ok

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMTapeCeilLogCost
import OAI.Computability.VPVNP.LinearNormalizationTower
import Mathlib.Data.Fin.Tuple.Basic
import OAI.Computability.VPVNP.RAMSortBlockSlices
import OAI.Computability.VPVNP.RAMSortPulse
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import OAI.Computability.VPVNP.StructuredStackCall

-- OAI/Computability/VPVNP/RAMSuccessor.lean
section

/-!
# Successor messages and local RAM call validation

In Lemma 10.1, a successor message carries the cumulative cost and either
the running state or a halt. The last processor checks acceptance locally.
The site predicate reads its own reports and its two incident cuts. Its
unique consistent assignments recover precisely the bounded accepting call
chains, with read values still to be checked by the sorting network.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- The status and persistent state form a tagged option. A halted state has
one representation, independently of the last persistent word. -/
@[ext] structure Cut (w : ℕ) where
  /-- Cumulative cost of the computation up to this boundary between site segments. -/
  cost : ℕ
  /-- Persistent state at the cut while the computation is running, or the empty option after
  an accepting halt. -/
  state : Option (Word w)
  deriving DecidableEq

/-- Advance the cut through the given call reports by adding their call-and-probe costs and
taking the resulting persistent state. -/
def Cut.advance (c : Cut w) (xs : List (Report w)) : Cut w :=
  ⟨c.cost + RAMBuckets.cost Report.probes xs, endState c.state xs⟩

@[simp] theorem Cut.advance_nil (c : Cut w) : c.advance [] = c := by
  cases c
  simp [Cut.advance, RAMBuckets.cost, endState]

theorem Cut.advance_append (c : Cut w) (xs ys : List (Report w)) :
    c.advance (xs ++ ys) = (c.advance xs).advance ys := by
  simp [Cut.advance, endState_append, Nat.add_assoc]

/-- Local processing at site `v`. A running continuation must have reached
the next bucket. All reports are validated using the incident running state. -/
structure SiteRun (P : Program w C) (fuel S H v : ℕ) (c : Cut w)
    (xs : List (Report w)) : Prop where
  incoming : c.state.isSome → v * H ≤ c.cost ∧ c.cost < (v + 1) * H
  before : RAMBuckets.StartsBefore Report.probes ((v + 1) * H) c.cost xs
  calls : LocalSegment P fuel c.state xs
  call_cap : ∀ r ∈ xs, 1 + r.probes ≤ H
  total_cap : (c.advance xs).cost ≤ S * H
  crossing : (c.advance xs).state.isSome → (v + 1) * H ≤ (c.advance xs).cost

/-- At an internal cut the outgoing message must be exactly the local result.
At the last site the send is clamped and the actual local result must be halted. -/
def SiteCheck (P : Program w C) (fuel S H v : ℕ) (input : Cut w)
    (output : Option (Cut w)) (block : List (Report w)) : Prop :=
  SiteRun P fuel S H v input block ∧
    match output with
    | some d => d = input.advance block
    | none => (input.advance block).state = none

/-- Internal wires are indexed by the site that sends them. -/
def inputCut {S : ℕ} (first : Cut w) (wire : Fin (S - 1) → Cut w) (i : Fin S) : Cut w :=
  if h : i.val = 0 then first else wire ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Look up the successor message sent by this site if it has a successor, returning the empty
option at the final site. -/
def outputCut {S : ℕ} (wire : Fin (S - 1) → Cut w) (i : Fin S) : Option (Cut w) :=
  if h : i.val + 1 < S then some (wire ⟨i.val, by omega⟩) else none

/-- Only the initial site substitutes a fixed incoming status. -/
def SitesPass (P : Program w C) (fuel S H : ℕ) (initial : Word w)
    (blocks : Fin S → List (Report w)) (wire : Fin (S - 1) → Cut w) : Prop :=
  ∀ i, SiteCheck P fuel S H i.val (inputCut ⟨0, some initial⟩ wire i) (outputCut wire i) (blocks i)

/-- Accumulated cost and state determine all internal cuts, independently of
the accept/reject decision. -/
def canonicalCuts : (n : ℕ) → Cut w → (Fin n → List (Report w)) → Fin (n - 1) → Cut w
  | 0, _, _ => Fin.elim0
  | 1, _, _ => Fin.elim0
  | n + 2, c, blocks =>
    let d := c.advance (blocks 0)
    Fin.cons d (canonicalCuts (n + 1) d (Fin.tail blocks))

/-- Recursive semantics for proving the equivalence with the independent
site tests. The cost and state are recomputed at each boundary. -/
private def ChainChecks (P : Program w C) (fuel S H : ℕ) :
    ℕ → Cut w → List (List (Report w)) → Prop
  | _, c, [] => c.state = none ∧ c.cost ≤ S * H
  | v, c, block :: rest =>
    SiteRun P fuel S H v c block ∧ ChainChecks P fuel S H (v + 1) (c.advance block) rest

private theorem cut_succ {n : ℕ} (c : Cut w) (wire : Fin (n + 1) → Cut w) (i : Fin (n + 1)) :
    inputCut c wire i.succ = inputCut (S := n + 1) (wire 0) (Fin.tail wire) i ∧
    outputCut wire i.succ = outputCut (S := n + 1) (Fin.tail wire) i := by
  rcases i with ⟨i, hi⟩
  cases i <;> simp [inputCut, outputCut, Fin.tail]

private theorem indexed_checks (P : Program w C) (fuel S H v n : ℕ) (c : Cut w)
    (blocks : Fin (n + 1) → List (Report w)) (wire : Fin n → Cut w) :
    (∀ i : Fin (n + 1), SiteCheck P fuel S H (v + i.val) (inputCut (S := n + 1) c wire i)
      (outputCut (S := n + 1) wire i) (blocks i)) ↔
      ChainChecks P fuel S H v c (List.ofFn blocks) ∧ wire = canonicalCuts (n + 1) c blocks := by
  induction n generalizing v c with
  | zero =>
    rw [Fin.forall_fin_succ]
    have he : wire = canonicalCuts 1 c blocks := Subsingleton.elim ..
    simp [inputCut, outputCut, SiteCheck, ChainChecks, he]
    exact fun hr _ => hr.total_cap
  | succ n ih =>
    rw [Fin.forall_fin_succ, List.ofFn_succ]
    have hrest : (∀ i : Fin (n + 1), SiteCheck P fuel S H (v + i.succ.val)
        (inputCut c wire i.succ) (outputCut wire i.succ) (blocks i.succ)) ↔
        ChainChecks P fuel S H (v + 1) (wire 0) (List.ofFn (Fin.tail blocks)) ∧
        Fin.tail wire = canonicalCuts (n + 1) (wire 0) (Fin.tail blocks) := by
      refine Iff.trans ?_ (ih (v + 1) (wire 0) (Fin.tail blocks) (Fin.tail wire))
      apply forall_congr'
      intro i
      obtain ⟨h1, h2⟩ := cut_succ c wire i
      rw [h1, h2]
      simp [Nat.add_comm, Nat.add_left_comm, Fin.tail]
    rw [hrest]
    simp only [Fin.val_zero, Nat.add_zero, inputCut, ↓reduceDIte, outputCut, Nat.zero_add,
      Nat.succ_lt_succ_iff, Nat.zero_lt_succ, SiteCheck, ChainChecks]
    constructor
    · rintro ⟨⟨hsite, he⟩, hchecks, htail⟩
      change wire 0 = c.advance (blocks 0) at he
      rw [he] at hchecks htail
      refine ⟨⟨hsite, hchecks⟩, ?_⟩
      rw [← Fin.cons_self_tail wire, canonicalCuts, he, htail]
    · rintro ⟨⟨hsite, ht⟩, rfl⟩
      simp only [canonicalCuts, Fin.cons_zero, Fin.tail_cons]
      exact ⟨⟨hsite, rfl⟩, ht, trivial⟩

private theorem local_some_of_ne_nil {P : Program w C} {fuel : ℕ} {s : Option (Word w)}
    {xs : List (Report w)} (hc : LocalSegment P fuel s xs) (hx : xs ≠ []) : s.isSome := by
  cases xs with
  | nil => contradiction
  | cons r rs => cases s with
    | none => contradiction
    | some _ => rfl

theorem SiteRun.input_cap {P : Program w C} {fuel S H v : ℕ} {c : Cut w}
    {block : List (Report w)} (h : SiteRun P fuel S H v c block) : c.cost ≤ S * H :=
  Nat.le_trans (Nat.le_add_right ..) h.total_cap

theorem SiteRun.cost_lt {P : Program w C} {fuel S H v : ℕ} {c : Cut w}
    {block : List (Report w)} (h : SiteRun P fuel S H v c block) (hH : 0 < H) :
    RAMBuckets.cost Report.probes block < 2 * H :=
  RAMBuckets.site_cost_lt hH (fun hn => (h.incoming (local_some_of_ne_nil h.calls hn)).1)
    h.before h.call_cap

/-- The cumulative cost sent on each internal edge is representable whenever
the global cap fits in a word. -/
theorem sitesPass_wire_cost {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w}
    (h : SitesPass P fuel S H initial blocks wire) (j : Fin (S - 1)) :
    (wire j).cost ≤ S * H := by
  have hj := j.isLt
  let i : Fin S := ⟨j.val, by omega⟩
  obtain ⟨hr, hs⟩ := h i
  have he : outputCut wire i = some (wire j) := by
    simp [outputCut, i, show j.val + 1 < S by omega]
  rw [he] at hs
  rw [hs]
  exact hr.total_cap

private theorem checks_sound {P : Program w C} {fuel S H v : ℕ} {c : Cut w}
    {blocks : List (List (Report w))} (hv : ChainChecks P fuel S H v c blocks) :
    RAMBuckets.Valid Report.probes H v c.cost blocks ∧ LocalSegment P fuel c.state blocks.flatten ∧
    (c.advance blocks.flatten).state = none ∧ (c.advance blocks.flatten).cost ≤ S * H ∧
    ∀ r ∈ blocks.flatten, 1 + r.probes ≤ H := by
  induction blocks generalizing v c with
  | nil => simpa [List.flatten_nil, Cut.advance_nil, LocalSegment, RAMBuckets.Valid, ChainChecks] using hv
  | cons block blocks ih =>
    obtain ⟨hr, ht⟩ := hv
    obtain ⟨hvalid, hseg, hend, hcap, hcalls⟩ := ih ht
    simp only [List.flatten_cons, Cut.advance_append, localSegment_append]
    refine ⟨⟨fun hn => (hr.incoming (local_some_of_ne_nil hr.calls hn)).1,
      hr.before, fun hn => hr.crossing (local_some_of_ne_nil hseg hn), hvalid⟩,
      ⟨hr.calls, hseg⟩, hend, hcap, ?_⟩
    exact fun r h => (List.mem_append.mp h).elim (hr.call_cap r) (hcalls r)

private theorem checks_complete {P : Program w C} {fuel S H v : ℕ} {c : Cut w}
    {blocks : List (List (Report w))} (hi : c.state.isSome → v * H ≤ c.cost ∧ c.cost < (v + 1) * H)
    (hv : RAMBuckets.Valid Report.probes H v c.cost blocks)
    (hseg : LocalSegment P fuel c.state blocks.flatten)
    (hend : (c.advance blocks.flatten).state = none)
    (hcap : (c.advance blocks.flatten).cost ≤ S * H)
    (hcalls : ∀ r ∈ blocks.flatten, 1 + r.probes ≤ H) : ChainChecks P fuel S H v c blocks := by
  induction blocks generalizing v c with
  | nil => simpa [ChainChecks] using And.intro hend hcap
  | cons block rest ih =>
    obtain ⟨_, hbefore, hstop, hvalid⟩ := hv
    simp only [List.flatten_cons, Cut.advance_append, localSegment_append] at hseg hend hcap
    have hbcap : ∀ r ∈ block, 1 + r.probes ≤ H := fun r hr => hcalls r (by simp [hr])
    have hc : (c.advance block).cost ≤ S * H := Nat.le_trans (Nat.le_add_right ..) hcap
    have hcross (h : (c.advance block).state.isSome) : (v + 1) * H ≤ (c.advance block).cost := by
      apply hstop
      intro he
      rw [he, Cut.advance_nil] at hend
      simp [hend] at h
    refine ⟨⟨hi, hbefore, hseg.1, hbcap, hc, hcross⟩,
      ih ?_ hvalid hseg.2 hend hcap (fun r hr => hcalls r (by simp [hr]))⟩
    intro h
    refine ⟨hcross h, ?_⟩
    by_cases hn : block = []
    · subst block
      rw [Cut.advance_nil] at h ⊢
      have hu := (hi h).2
      rw [Nat.succ_mul]
      omega
    · have hu := hbefore.finish_lt hn hbcap
      rw [Nat.succ_mul (v + 1)]
      exact hu

/-- The bounds used for accepted paths in Lemma 10.1. -/
def withinCaps (S H : ℕ) (rs : List (Report w)) : Prop :=
  RAMBuckets.cost Report.probes rs ≤ S * H ∧ ∀ r ∈ rs, 1 + r.probes ≤ H

private theorem sitesPass_iff {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w} (hS : 0 < S) :
    SitesPass P fuel S H initial blocks wire ↔
      ChainChecks P fuel S H 0 ⟨0, some initial⟩ (List.ofFn blocks) ∧
      wire = canonicalCuts S ⟨0, some initial⟩ blocks := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS)
  simpa [SitesPass] using indexed_checks P fuel (n + 1) H 0 n ⟨0, some initial⟩ blocks wire

theorem successor_sound {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w} (hS : 0 < S)
    (h : SitesPass P fuel S H initial blocks wire) :
    LocalSegment P fuel (some initial) (List.ofFn blocks).flatten ∧
      endState (some initial) (List.ofFn blocks).flatten = none ∧
      withinCaps S H (List.ofFn blocks).flatten := by
  obtain ⟨_, hs, he, hc, ha⟩ := checks_sound ((sitesPass_iff hS).mp h).1
  exact ⟨hs, he, by simpa [Cut.advance] using hc, ha⟩

theorem sitesPass_eq_partition {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w} (hS : 0 < S)
    (h : SitesPass P fuel S H initial blocks wire) :
    List.ofFn blocks = RAMBuckets.partition Report.probes H 0 S 0 (List.ofFn blocks).flatten := by
  obtain ⟨hv, _⟩ := checks_sound ((sitesPass_iff hS).mp h).1
  simpa using hv.eq_partition.symm

private theorem canonical_input (S : ℕ) (c : Cut w) (blocks : Fin S → List (Report w)) (i : Fin S) :
    inputCut c (canonicalCuts S c blocks) i =
      c.advance ((List.ofFn blocks).take i.val).flatten := by
  cases S with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction n generalizing c with
    | zero =>
      have hi : i = 0 := Fin.ext (by simp)
      subst i
      simp [inputCut]
    | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [inputCut]
      · rw [(cut_succ c (canonicalCuts (n + 2) c blocks) j).1]
        simp only [canonicalCuts, Fin.cons_zero, Fin.tail_cons]
        rw [ih, List.ofFn_succ (f := blocks), Fin.val_succ, List.take_succ_cons, List.flatten_cons,
          Cut.advance_append]
        rfl

theorem sitesPass_input_cost {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w} (hS : 0 < S)
    (h : SitesPass P fuel S H initial blocks wire) (i : Fin S) :
    (inputCut ⟨0, some initial⟩ wire i).cost =
      RAMBuckets.cost Report.probes ((List.ofFn blocks).take i.val).flatten := by
  rw [((sitesPass_iff hS).mp h).2, canonical_input]
  simp [Cut.advance]

/-- Every bounded accepting call chain has a unique grouping and assignment
of the internal successor wires. Read consistency can be imposed independently. -/
theorem successor_unique (P : Program w C) (fuel S H : ℕ) (initial : Word w) (rs : List (Report w))
    (hS : 0 < S) (hH : 0 < H) (hseg : LocalSegment P fuel (some initial) rs)
    (hend : endState (some initial) rs = none) (hc : withinCaps S H rs) :
    ∃! p : (Fin S → List (Report w)) × (Fin (S - 1) → Cut w),
      (List.ofFn p.1).flatten = rs ∧ SitesPass P fuel S H initial p.1 p.2 := by
  obtain ⟨bs, ⟨hlen, hflat, hv⟩, huniq⟩ := RAMBuckets.existsUnique_partition Report.probes S H rs hc.1
  let blocks : Fin S → List (Report w) := fun i => bs.get (Fin.cast hlen.symm i)
  have heq : List.ofFn blocks = bs := by
    subst S
    simp [blocks]
  let c : Cut w := ⟨0, some initial⟩
  refine ⟨(blocks, canonicalCuts S c blocks), ⟨by simpa [heq] using hflat, (sitesPass_iff hS).mpr ?_⟩, ?_⟩
  · refine ⟨?_, rfl⟩
    rw [heq]
    exact checks_complete (by simp [hH]) hv (hflat ▸ hseg) (by simpa [Cut.advance, hflat] using hend)
      (by simpa [Cut.advance, hflat] using hc.1) (hflat ▸ hc.2)
  · rintro ⟨other, wire⟩ ⟨hf, hp⟩
    obtain ⟨hchecks, hwire⟩ := (sitesPass_iff hS).mp hp
    have hlo := huniq (List.ofFn other) ⟨List.length_ofFn, hf, (checks_sound hchecks).1⟩
    have hb : other = blocks := List.ofFn_injective (hlo.trans heq.symm)
    subst other
    exact Prod.ext rfl hwire

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTranscript.lean
section

/-!
# Parsimonious distributed RAM transcripts

For a power-of-two number of sites and bucket capacity, the accepting binary
paths of the native RAM are in bijection with joint choices of successor and
sorting messages and one successful local path at each site. The local tests
read the site's header, its adjacent chain fields, and its sorting fields.
They enforce the private instruction clock, per-call cost cap, global cost cap,
and memory read consistency, without a global oracle at any processor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

/-- Shared successor cuts and sorting-network messages of one transcript. -/
@[ext] structure Messages (d e w : ℕ) where
  /-- Successor cut at each boundary between consecutive sites. -/
  chain : Fin (2^d - 1) → Cut w
  /-- Shared sorting-network data for verifying memory consistency. -/
  memory : MemoryMessages (2+e) d w

variable {d e w : ℕ} {C : Type*}

/-- Padded initialization and probe records contributed by one processor. -/
def localRecords (header : ℕ → Word w) (e v start : ℕ) (rs : List (Report w)) :
    Wires (2+e) (OrderedSlot (Word w)) :=
  fun j => ⟨(siteRecordBlock header (2^e) v start rs)[j.val]?.getD none⟩

/-- One site's accepting reports. The header array is consulted only at
`v`, in the initialization record of `localRecords`. -/
def Validator (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (msg : Messages d e w) (v : Fin (2^d)) (rs : List (Report w)) : Prop :=
  let c := inputCut ⟨0, some initial⟩ msg.chain v
  SiteCheck P fuel (2^d) (2^e) v.val c (outputCut msg.chain v) rs ∧
    MemoryAt msg.memory v (localRecords header e v.val c.cost rs)

private theorem localRecords_eq_block {P : Program w C} {fuel : ℕ} {initial : Word w}
    {reports : Fin (2^d) → List (Report w)} {chain : Fin (2^d-1) → Cut w}
    (hp : SitesPass P fuel (2^d) (2^e) initial reports chain) (header : ℕ → Word w)
    (v : Fin (2^d)) :
    localRecords header e v.val (inputCut ⟨0, some initial⟩ chain v).cost (reports v) =
      block (2+e) v.val (recordWires header d e (List.ofFn reports).flatten) := by
  have caps := (successor_sound (Nat.two_pow_pos d) hp).2.2
  have hr := block_recordWires header caps.1 caps.2 v
  rw [getElem_canonicalRecordBlocks] at hr
  have he := sitesPass_eq_partition (Nat.two_pow_pos d) hp
  simp only [← he, List.getElem_ofFn] at hr
  rw [sitesPass_input_cost (Nat.two_pow_pos d) hp]
  funext j
  have hj := congrArg (fun l : List (OrderedSlot (Word w)) => l[j.val]?) hr
  have hlen := congrArg List.length hr
  simp only [List.length_ofFn, List.length_map] at hlen
  have hlt := lt_of_lt_of_eq j.isLt hlen
  have hof : j.val < (List.ofFn (block (2+e) v.val (recordWires header d e
      (List.ofFn reports).flatten))).length := by simpa only [List.length_ofFn] using j.isLt
  rw [List.getElem?_eq_getElem hof, List.getElem?_map, List.getElem?_eq_getElem hlt] at hj
  simpa [localRecords, List.getElem?_eq_getElem hlt] using hj.symm

/-- The independent tests at all sites, expressed using their unique global
execution and its correctly sorted memory history. -/
theorem validators_iff (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (msg : Messages d e w) (reports : Fin (2^d) → List (Report w)) :
    (∀ v, Validator P fuel initial header msg v (reports v)) ↔
      SitesPass P fuel (2^d) (2^e) initial reports msg.chain ∧
      msg.memory = actualMemoryMessages (2+e) d (recordWires header d e (List.ofFn reports).flatten) ∧
      Correct (initialMemory (2^d) header) (eventLog (List.ofFn reports).flatten) := by
  constructor
  · intro h
    have hs : SitesPass P fuel (2^d) (2^e) initial reports msg.chain := fun v => (h v).1
    have caps := (successor_sound (Nat.two_pow_pos d) hs).2.2
    refine ⟨hs, (report_memoryAt_iff header caps.1 caps.2 msg.memory).mp ?_⟩
    intro v
    rw [← localRecords_eq_block hs header v]
    exact (h v).2
  · rintro ⟨hs, hm, hread⟩
    have caps := (successor_sound (Nat.two_pow_pos d) hs).2.2
    have hm' := (report_memoryAt_iff header caps.1 caps.2 msg.memory).mpr ⟨hm, hread⟩
    intro v
    refine ⟨hs v, ?_⟩
    rw [localRecords_eq_block hs header v]
    exact hm' v

/-- Accepted shared messages together with one verified report list at every site. -/
abbrev TypedJointPaths (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (d e : ℕ) := {t : Messages d e w × (Fin (2^d) → List (Report w)) //
      ∀ v, Validator P fuel initial header t.1 v (t.2 v)}

private def jointReports (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (t : TypedJointPaths P fuel initial header d e) :
    VerifiedReports P fuel initial (initialMemory (2^d) header) (withinCaps (2^d) (2^e)) := by
  refine ⟨(List.ofFn t.val.2).flatten, ?_⟩
  obtain ⟨hs, _, hm⟩ := (validators_iff ..).mp t.property
  obtain ⟨hg, ha, hc⟩ := successor_sound (Nat.two_pow_pos d) hs
  exact ⟨hg, hm, ha, hc⟩

/-- Flattening the local reports is a bijection. The successor messages,
the bucket partition, all pre-comparison blocks, and every last-record field
are determined by the native path, even after an early halt. -/
private theorem jointReports_bijective (P : Program w C) (fuel : ℕ) (initial : Word w)
    (header : ℕ → Word w) :
    Function.Bijective (jointReports (d := d) (e := e) P fuel initial header) := by
  constructor
  · intro a b hab
    have hf : (List.ofFn a.val.2).flatten = (List.ofFn b.val.2).flatten := congrArg Subtype.val hab
    obtain ⟨ha, hma, _⟩ := (validators_iff ..).mp a.property
    obtain ⟨hb, hmb, _⟩ := (validators_iff ..).mp b.property
    obtain ⟨hseg, hend, hcap⟩ := successor_sound (Nat.two_pow_pos d) hb
    have hu := successor_unique _ _ _ _ _ _ (Nat.two_pow_pos d) (Nat.two_pow_pos e) hseg hend hcap
    have hpair : (a.val.2, a.val.1.chain) = (b.val.2, b.val.1.chain) :=
      hu.unique (show _ ∧ _ from ⟨hf, ha⟩) (show _ ∧ _ from ⟨rfl, hb⟩)
    apply Subtype.ext
    apply Prod.ext
    · exact Messages.ext (congrArg Prod.snd hpair) (hma.trans (hf ▸ hmb.symm))
    · exact congrArg Prod.fst hpair
  · intro r
    obtain ⟨p, ⟨hflat, hs⟩, _⟩ := successor_unique _ _ _ _ _ r.val (Nat.two_pow_pos d)
      (Nat.two_pow_pos e) r.property.1 r.property.2.2.1 r.property.2.2.2
    let msg : Messages d e w := ⟨p.2, actualMemoryMessages (2+e) d (recordWires header d e r.val)⟩
    refine ⟨⟨⟨msg, p.1⟩, (validators_iff ..).mpr ⟨hs, ?_, ?_⟩⟩, Subtype.ext hflat⟩
    · rw [hflat]
    · rw [hflat]
      exact r.property.2.1

/-- Lemma 10.1 at the level of typed transcript fields. Genuine paths are
indexed by their binary program choices. A validated read has exactly one
allowed word, and therefore adds no multiplicity. -/
noncomputable def transcriptEquiv (P : Program w C) (fuel : ℕ) (initial : Word w)
    (header : ℕ → Word w) (d e : ℕ) :
    ActualPaths P fuel initial (initialMemory (2^d) header) (withinCaps (2^d) (2^e)) ≃
      TypedJointPaths P fuel initial header d e :=
  (reportEquiv ..).trans (Equiv.ofBijective _ (jointReports_bijective ..)).symm

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMValidatorLocality.lean
section

/-!
# Locality of the distributed RAM validator

A processor can check its candidate path using its own header, the two
adjacent successor fields when present, and the sort fields incident to it.
The comparison layers may carry arbitrary records. Agreement of the received
blocks suffices to reproduce the local replay and agreement of the sent
blocks suffices to reproduce the local send checks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*} [LinearOrder α] {h d : ℕ}

private theorem localLayer_congr (s : Stage (h+d)) (v : Fin (2^d))
    {f g : Sends h d s α}
    (hpeer : ∀ hc, f hc (sourceSite s hc v) = g hc (sourceSite s hc v))
    (input : Wires h α) : localLayer s f v input = localLayer s g v input := by
  funext i
  by_cases hc : h ≤ s.stride
  · simp only [localLayer, hc, ↓reduceDIte, hpeer]
  · simp only [localLayer, hc, ↓reduceDIte]

private theorem stage_locality (v : Fin (2^d)) (f g : ∀ s : Stage (h+d), Sends h d s α)
    (hsend : ∀ s hc, f s hc v = g s hc v)
    (hpeer : ∀ s hc, f s hc (sourceSite s hc v) = g s hc (sourceSite s hc v))
    (ss : List (Stage (h+d))) (hn : ss.Nodup) (input : Wires h α) :
    let fs := fieldsOfStages ss hn (fun s _ ↦ f s)
    let gs := fieldsOfStages ss hn (fun s _ ↦ g s)
    (checks v ss fs input ↔ checks v ss gs input) ∧ replay v ss fs input = replay v ss gs input := by
  induction ss generalizing input with
  | nil => exact ⟨Iff.rfl, rfl⟩
  | cons s ss ih =>
    let hn' := (List.nodup_cons.mp hn).2
    let fs := fieldsOfStages ss hn' (fun t _ ↦ f t)
    let gs := fieldsOfStages ss hn' (fun t _ ↦ g t)
    have heq := localLayer_congr s v (hpeer s) input
    have htail := ih hn' (localLayer s (g s) v input)
    change ((∀ hc, f s hc v = input) ∧ checks v ss fs (localLayer s (f s) v input) ↔
      (∀ hc, g s hc v = input) ∧ checks v ss gs (localLayer s (g s) v input)) ∧
      replay v ss fs (localLayer s (f s) v input) = replay v ss gs (localLayer s (g s) v input)
    rw [heq]
    exact ⟨and_congr (forall_congr' fun hc ↦ by rw [hsend s hc]) htail.1, htail.2⟩

/-- Fixing the two incident blocks of each physical layer fixes both the
processor's comparison checks and its final block. -/
theorem physical_sort_locality (v : Fin (2^d)) {f g : RAMLayout.Layer d → Fin (2^d) → Wires h α}
    (hs : ∀ l, f l v = g l v ∧ f l (l.partner v) = g l (l.partner v)) (input : Wires h α) :
    let ss := phases (h+d) (h+d) le_rfl
    let fs := physicalFieldsEquiv h d α f
    let gs := physicalFieldsEquiv h d α g
    (checks v ss fs input ↔ checks v ss gs input) ∧ replay v ss fs input = replay v ss gs input := by
  let l := fun (s : Stage (h+d)) (hc : h ≤ s.stride) ↦ (crossStageEquiv h d).symm ⟨s, hc⟩
  exact stage_locality v (fun s hc ↦ f (l s hc)) (fun s hc ↦ g (l s hc))
    (fun s hc ↦ (hs (l s hc)).1)
    (fun s hc ↦ by rw [sourceSite_eq_physical]; exact (hs (l s hc)).2)
    _ (phases_nodup le_rfl) input

end RAMSort

namespace BurstRAM

open RAMMemory RAMSort

variable {w d e : ℕ} {C : Type*}

/-- Two message assignments give the same fields at a site. Each existing
successor edge is named by its sender. The first and last missing edges
therefore require no equality. -/
structure Messages.AgreeAt (m n : Messages d e w) (v : Fin (2^d)) : Prop where
  successor : ∀ j : Fin (2^d-1), j.val = v.val ∨ j.val + 1 = v.val →
    m.chain j = n.chain j ∧ m.memory.lastRecords j = n.memory.lastRecords j
  sorting : ∀ l, m.memory.sortSends l v = n.memory.sortSends l v ∧
    m.memory.sortSends l (l.partner v) = n.memory.sortSends l (l.partner v)

private theorem Messages.AgreeAt.cuts {m n : Messages d e w} {v : Fin (2^d)}
    (hm : m.AgreeAt n v) (initial : Word w) :
    inputCut ⟨0, some initial⟩ m.chain v = inputCut ⟨0, some initial⟩ n.chain v ∧
      outputCut m.chain v = outputCut n.chain v := by
  constructor
  · unfold inputCut
    split
    · rfl
    · exact (hm.successor _ (.inr (by change v.val - 1 + 1 = v.val; omega))).1
  · unfold outputCut
    split
    · exact congrArg some (hm.successor _ (.inl rfl)).1
    · rfl

private theorem Messages.AgreeAt.boundaries {m n : Messages d e w} {v : Fin (2^d)}
    (hm : m.AgreeAt n v) :
    RAMBoundary.receive m.memory.lastRecords v = RAMBoundary.receive n.memory.lastRecords v ∧
      RAMBoundary.outgoing m.memory.lastRecords v = RAMBoundary.outgoing n.memory.lastRecords v := by
  constructor
  · rcases v with ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ i => exact (hm.successor ⟨i, by omega⟩ (.inr rfl)).2
  · unfold RAMBoundary.outgoing
    split
    · exact (hm.successor _ (.inl rfl)).2
    · rfl

private theorem memoryAt_congr {m n : Messages d e w} {v : Fin (2^d)} (hm : m.AgreeAt n v)
    (input : Wires (2+e) (OrderedSlot (Word w))) : MemoryAt m.memory v input ↔ MemoryAt n.memory v input := by
  have h := physical_sort_locality v hm.sorting input
  have hout : outputAt m.memory v input = outputAt n.memory v input :=
    funext fun i ↦ congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) ↦ (f i).record) h.2
  unfold MemoryAt
  apply and_congr h.1
  rw [hout]
  simp only [RAMBoundary.checkAt, hm.boundaries.1, hm.boundaries.2]

/-- The local path predicate for any candidate reports, including rejecting
candidates, depends only on the site's header word and incident fields. -/
theorem validator_congr (P : Program w C) (fuel : ℕ) (initial : Word w)
    {header header' : ℕ → Word w} {m n : Messages d e w} {v : Fin (2^d)}
    (hheader : header v = header' v) (hm : m.AgreeAt n v) (rs : List (Report w)) :
    Validator P fuel initial header m v rs ↔ Validator P fuel initial header' n v rs := by
  have hrecords (start : ℕ) : localRecords header e v.val start rs = localRecords header' e v.val start rs := by
    funext j
    simp only [localRecords, siteRecordBlock, initRecord, hheader]
  obtain ⟨hin, hout⟩ := hm.cuts initial
  simp only [Validator]
  rw [hin, hout, hrecords]
  exact and_congr_right' (memoryAt_congr hm _)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMBitTranscript.lean
section

/-!
# Parsimonious transcripts over individual shared bits

Lemma 10.1 sums over bits on existing links. Each site parses its received
fields, checks its outgoing fields for canonical encoding, and validates its
local call reports. All accepted typed messages are representable, so replacing
whole messages by their individual shared bits preserves the path count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMLayout RAMSerialization

variable {d e w : ℕ} {C : Type*}

/-- An assignment of one Boolean to every sending endpoint of an existing transcript link. -/
abbrev RawAssignment (d e w : ℕ) := SharedBit d (2 ^ e) w → Bool

/-- The sorting proof numbers each site block by its logarithmic length. -/
def recordPosition (e : ℕ) : Fin (2 ^ (2 + e)) ≃ Fin (4 * 2 ^ e) :=
  finCongr (by rw [pow_add]; rfl)

/-- Word-bounded messages with exactly the fields present in the bit layout. -/
abbrev PackedMessages (d e w : ℕ) :=
  (Fin (2 ^ d - 1) → Successor w (2 ^ d * 2 ^ e)) ×
    (Layer d → Fin (2 ^ d) → Fin (4 * 2 ^ e) → Option (WordRecord w))

/-- Convert packed successor words and sorting blocks to chain and memory messages, widening
each present record and retaining its position. -/
def unpackMessages (p : PackedMessages d e w) : Messages d e w where
  chain i := ⟨(p.1 i).cost.val, (p.1 i).state⟩
  memory := ⟨fun l v j ↦ ⟨(p.2 l v (recordPosition e j)).map WordRecord.record⟩,
    fun i ↦ (p.1 i).lastRecord.map WordRecord.record⟩

/-- Each successor cost fits the total site budget, and every record carried by the sorting and
successor links fits the chosen word width. -/
def Messages.FitsWord (m : Messages d e w) : Prop :=
  (∀ j, (m.chain j).cost ≤ 2 ^ d * 2 ^ e) ∧ m.memory.FitsWord

/-- Pack bounded chain costs, states, last records and sorting blocks into the fixed successor
and sorting message formats. -/
def packMessages (m : Messages d e w) (h : m.FitsWord) : PackedMessages d e w :=
  (fun i ↦ ⟨(m.chain i).state, ⟨(m.chain i).cost, Nat.lt_succ_of_le (h.1 i)⟩,
    narrowSlot (m.memory.lastRecords i) (h.2.2 i)⟩,
    fun l v j ↦ narrowSlot (m.memory.sortSends l v ((recordPosition e).symm j)).record (h.2.1 l v _))

theorem unpack_pack (m : Messages d e w) (h : m.FitsWord) :
    unpackMessages (packMessages m h) = m := by
  apply Messages.ext
  · rfl
  · apply MemoryMessages.ext
    · funext l v j
      apply congrArg OrderedSlot.mk
      simp [packMessages]
    · funext j
      exact widen_narrowSlot _ _

private theorem narrow_widen (r : Option (WordRecord w)) (h) :
    narrowSlot (r.map WordRecord.record) h = r := by
  cases r with
  | none => rfl
  | some r => cases r; rfl

private theorem pack_unpack (p : PackedMessages d e w) (h) :
    packMessages (unpackMessages p) h = p := by
  apply Prod.ext
  · funext i
    change Successor.mk (p.1 i).state (p.1 i).cost _ = p.1 i
    rw [show narrowSlot ((unpackMessages p).memory.lastRecords i) (h.2.2 i) =
      (p.1 i).lastRecord from narrow_widen _ _]
  · funext l v j
    simp [packMessages, unpackMessages, narrow_widen]

theorem validators_fitWord (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    {m : Messages d e w} {reports : Fin (2 ^ d) → List (Report w)} (hword : 2 ^ d * 2 ^ e < 2 ^ w)
    (h : ∀ v, Validator P fuel initial header m v (reports v)) : m.FitsWord := by
  obtain ⟨hs, hm, _⟩ := (validators_iff ..).mp h
  exact ⟨sitesPass_wire_cost hs, hm ▸ actualMemoryMessages_fitsWord header
    (successor_sound (Nat.two_pow_pos d) hs).2.2.1 hword⟩

/-- Encode each outgoing message independently. -/
def messageBits (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (p : PackedMessages d e w) :
    SendArrays d (2 ^ e) w :=
  (fun i ↦ (successorFormat hw hc).encode (p.1 i),
    fun l v ↦ (blockFormat (2 ^ e) hw).encode (p.2 l v))

/-- Parsing uses the fixed length of each field. Malformed patterns have a
candidate parse but fail the sender's canonicality check below. -/
def parseMessages (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (b : SendArrays d (2 ^ e) w) :
    PackedMessages d e w :=
  (fun i ↦ (successorFormat hw hc).parse ((arrayBits 8 w).symm (b.1 i)),
    fun l v ↦ (blockFormat (2 ^ e) hw).parse ((arrayBits _ w).symm (b.2 l v)))

@[simp] theorem parse_messageBits (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w)
    (p : PackedMessages d e w) : parseMessages hw hc (messageBits hw hc p) = p := by
  simp [parseMessages, messageBits, Format.encode, Format.parse_words]

/-- One successor-send check when that edge exists, and one send check for
each cross-site layer. Both sides inspect only the fields at the specified site. -/
def OutgoingOK (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (b : SendArrays d (2 ^ e) w)
    (v : Fin (2 ^ d)) : Prop :=
  let a := messageBits hw hc (parseMessages hw hc b)
  (if h : v.val + 1 < 2 ^ d then
    b.1 ⟨v.val, by omega⟩ = a.1 ⟨v.val, by omega⟩ else True) ∧ ∀ l, b.2 l v = a.2 l v

private theorem outgoingOK_iff (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (b : SendArrays d (2 ^ e) w) :
    (∀ v, OutgoingOK hw hc b v) ↔ b = messageBits hw hc (parseMessages hw hc b) := by
  constructor
  · intro h
    apply Prod.ext
    · funext j
      have hj := j.isLt
      let v : Fin (2 ^ d) := ⟨j.val, by omega⟩
      have he := (h v).1
      simpa [v, show j.val + 1 < 2 ^ d by omega] using he
    · funext l v
      exact (h v).2 l
  · intro h v
    unfold OutgoingOK
    constructor
    · split
      · exact congrFun (congrArg Prod.fst h) _
      · trivial
    · intro l
      exact congrFun (congrFun (congrArg Prod.snd h) l) v

/-- Check the incoming predecessor field when present and the incoming
sorting blocks at their XOR partners. These checks reject malformed receives
even when evaluating a single site on an arbitrary incident bit pattern. -/
def IncomingOK (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (b : SendArrays d (2 ^ e) w)
    (v : Fin (2 ^ d)) : Prop :=
  let a := messageBits hw hc (parseMessages hw hc b)
  (if h : 0 < v.val then
    b.1 ⟨v.val - 1, by have := v.isLt; omega⟩ = a.1 ⟨v.val - 1, by have := v.isLt; omega⟩
   else True) ∧ ∀ l, b.2 l (l.partner v) = a.2 l (l.partner v)

theorem incomingOK_messageBits (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w)
    (p : PackedMessages d e w) (v : Fin (2 ^ d)) : IncomingOK hw hc (messageBits hw hc p) v := by
  simp [IncomingOK]

/-- The site validator applied to raw link bits. Missing end fields carry
zero by construction of the layout, and genuine fields use their unique source. -/
def BitValidator (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (bits : RawAssignment d e w)
    (v : Fin (2 ^ d)) (rs : List (Report w)) : Prop :=
  let arrays := sendArraysEquiv d (2 ^ e) w bits
  (OutgoingOK hw hc arrays v ∧ IncomingOK hw hc arrays v) ∧
    Validator P fuel initial header (unpackMessages (parseMessages hw hc arrays)) v rs

/-- Shared-bit assignments together with a list of local call reports at each site, subject to
every site's bit validator. -/
abbrev BitJointPaths (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :=
  {t : RawAssignment d e w × (Fin (2 ^ d) → List (Report w)) //
    ∀ v, BitValidator P fuel initial header hw hc t.1 v (t.2 v)}

/-- The exact bijection between accepted joint transcripts in their typed and
bit-level forms. In particular padding and clamped fields add no choices. -/
def jointBitEquiv (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :
    TypedJointPaths P fuel initial header d e ≃ BitJointPaths P fuel initial header hw hc where
  toFun t :=
    let h := validators_fitWord P fuel initial header hc t.property
    let a := messageBits hw hc (packMessages t.val.1 h)
    ⟨⟨(sendArraysEquiv d (2 ^ e) w).symm a, t.val.2⟩, by
      intro v
      simp only [BitValidator, Equiv.apply_symm_apply, a, parse_messageBits, unpack_pack]
      exact ⟨⟨(outgoingOK_iff ..).mpr (by simp) v, incomingOK_messageBits ..⟩, t.property v⟩⟩
  invFun t := ⟨⟨unpackMessages (parseMessages hw hc (sendArraysEquiv d (2 ^ e) w t.val.1)),
    t.val.2⟩, fun v ↦ (t.property v).2⟩
  left_inv t := by
    apply Subtype.ext
    apply Prod.ext
    · simp [unpack_pack]
    · rfl
  right_inv t := by
    apply Subtype.ext
    apply Prod.ext
    · apply (sendArraysEquiv d (2 ^ e) w).injective
      have hout := (outgoingOK_iff hw hc _).mp (fun v ↦ (t.property v).1.1)
      simpa [pack_unpack] using hout.symm
    · rfl

/-- Lemma 10.1's parsimonious correspondence for the exact shared-bit layout. -/
noncomputable def bitTranscriptEquiv (P : Program w C) (fuel : ℕ) (initial : Word w)
    (header : ℕ → Word w) (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :
    ActualPaths P fuel initial (initialMemory (2^d) header) (withinCaps (2^d) (2^e)) ≃
      BitJointPaths P fuel initial header hw hc :=
  (transcriptEquiv ..).trans (jointBitEquiv ..)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMBitLocality.lean
section

/-!
# The incident-bit input of a single RAM validator

A site's predicate depends only on its own header and its incident vector of
the width in equation (10.1). Equality of two such vectors gives equality of
the adjacent successor messages and both messages of every incident sorting
exchange. This applies to malformed assignments as well as accepted ones.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMLayout RAMSerialization

variable {d e w : ℕ} {C : Type*}

/-- One site's physical bit vector in the contiguous layout of equation (10.1). -/
def incidentBits (bits : RawAssignment d e w) (v : Fin (2 ^ d)) : Fin (width d (2 ^ e) w) → Bool :=
  RAMLayout.incidentBits (sendArraysEquiv d (2 ^ e) w bits) v

@[simp] theorem incidentBits_at (bits : RawAssignment d e w) (v : Fin (2 ^ d)) (p : Slot d (2 ^ e) w) :
    incidentBits bits v (offset d (2 ^ e) w p) =
      (incidentEquiv d (2 ^ e) w (sendArraysEquiv d (2 ^ e) w bits)).val (v, p) := by
  simp [incidentBits]

theorem incidentBits_sort_send (bits : RawAssignment d e w) (v : Fin (2 ^ d)) (l : Layer d)
    (j : Fin (blockBits (2 ^ e) w)) :
    incidentBits bits v (offset d (2 ^ e) w (.inr (l, 0, j))) =
      (sendArraysEquiv d (2 ^ e) w bits).2 l v j := by
  rw [incidentBits_at]
  exact incident_send _ (.inr (l, v, j))

theorem incidentBits_sort_receive (bits : RawAssignment d e w) (v : Fin (2 ^ d)) (l : Layer d)
    (j : Fin (blockBits (2 ^ e) w)) :
    incidentBits bits v (offset d (2 ^ e) w (.inr (l, 1, j))) =
      (sendArraysEquiv d (2 ^ e) w bits).2 l (l.partner v) j := by
  rw [incidentBits_at, incident_receive_sort]

theorem incidentBits_successor_send (bits : RawAssignment d e w) (v : Fin (2 ^ d))
    (hv : v.val + 1 < 2 ^ d) (j : Fin (8 * w)) :
    incidentBits bits v (offset d (2 ^ e) w (.inl (0, j))) =
      (sendArraysEquiv d (2 ^ e) w bits).1 ⟨v.val, by omega⟩ j := by
  rw [incidentBits_at]
  exact incident_send _ (.inl (⟨v.val, by omega⟩, j))

theorem incidentBits_successor_receive (bits : RawAssignment d e w) (v : Fin (2 ^ d))
    (hv : 0 < v.val) (j : Fin (8 * w)) :
    incidentBits bits v (offset d (2 ^ e) w (.inl (1, j))) =
      (sendArraysEquiv d (2 ^ e) w bits).1 ⟨v.val - 1, by have := v.isLt; omega⟩ j := by
  rw [incidentBits_at, incident_receive_successor _ v hv j]

theorem incidentBits_clamped (bits : RawAssignment d e w) (v : Fin (2 ^ d))
    (p : Slot d (2 ^ e) w) (h : peer v p = none) :
    incidentBits bits v (offset d (2 ^ e) w p) = false := by
  rw [incidentBits_at]
  exact incident_clamp _ _ h

/-- Equality of all of the physical sender arrays consulted at a single site. -/
private structure AgreeAt (a b : SendArrays d (2 ^ e) w) (v : Fin (2 ^ d)) : Prop where
  successor : ∀ j : Fin (2 ^ d - 1), j.val = v.val ∨ j.val + 1 = v.val → a.1 j = b.1 j
  sorting : ∀ l, a.2 l v = b.2 l v ∧ a.2 l (l.partner v) = b.2 l (l.partner v)

private theorem agree_of_incident {a b : RawAssignment d e w} {v : Fin (2 ^ d)}
    (h : incidentBits a v = incidentBits b v) :
    AgreeAt (sendArraysEquiv d (2 ^ e) w a) (sendArraysEquiv d (2 ^ e) w b) v := by
  constructor
  · intro j hj
    funext i
    obtain he | he := hj
    · have hs : v.val + 1 < 2 ^ d := by have := j.isLt; omega
      have heq := congrFun h (offset d (2 ^ e) w (.inl (0, i)))
      simpa only [incidentBits_successor_send _ v hs, ← he] using heq
    · have hv : 0 < v.val := by omega
      have heq := congrFun h (offset d (2 ^ e) w (.inl (1, i)))
      have hij : v.val - 1 = j.val := by omega
      simpa only [incidentBits_successor_receive _ v hv, hij] using heq
  · intro l
    constructor
    · funext i
      simpa only [incidentBits_sort_send] using congrFun h (offset d (2 ^ e) w (.inr (l, 0, i)))
    · funext i
      simpa only [incidentBits_sort_receive] using congrFun h (offset d (2 ^ e) w (.inr (l, 1, i)))

private theorem AgreeAt.parsed {a b : SendArrays d (2 ^ e) w} {v : Fin (2 ^ d)} (hab : AgreeAt a b v)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :
    (unpackMessages (parseMessages hw hc a)).AgreeAt (unpackMessages (parseMessages hw hc b)) v := by
  constructor
  · intro j hj
    simp [unpackMessages, parseMessages, hab.successor j hj]
  · intro l
    simp [unpackMessages, parseMessages, (hab.sorting l).1, (hab.sorting l).2]

private theorem AgreeAt.formats {a b : SendArrays d (2 ^ e) w} {v : Fin (2 ^ d)} (hab : AgreeAt a b v)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :
    (OutgoingOK hw hc a v ↔ OutgoingOK hw hc b v) ∧ (IncomingOK hw hc a v ↔ IncomingOK hw hc b v) := by
  constructor
  · unfold OutgoingOK
    apply and_congr
    · split
      · simp [messageBits, parseMessages, hab.successor ⟨v.val, by omega⟩ (.inl rfl)]
      · rfl
    · apply forall_congr'
      intro l
      simp [messageBits, parseMessages, (hab.sorting l).1]
  · unfold IncomingOK
    apply and_congr
    · split
      · have he : v.val - 1 + 1 = v.val := by omega
        simp [messageBits, parseMessages, hab.successor ⟨v.val - 1, by have := v.isLt; omega⟩ (.inr he)]
      · rfl
    · apply forall_congr'
      intro l
      simp [messageBits, parseMessages, (hab.sorting l).2]

/-- A site's validator is a function of its own header and incident bit vector.
Both the canonicality test and the call/sort checks satisfy this locality. -/
theorem bitValidator_congr (P : Program w C) (fuel : ℕ) (initial : Word w)
    {header header' : ℕ → Word w} (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w)
    {a b : RawAssignment d e w} {v : Fin (2 ^ d)} (hh : header v = header' v)
    (hi : incidentBits a v = incidentBits b v) (rs : List (Report w)) :
    BitValidator P fuel initial header hw hc a v rs ↔ BitValidator P fuel initial header' hw hc b v rs := by
  have ha := agree_of_incident hi
  have hf := ha.formats hw hc
  exact and_congr (and_congr hf.1 hf.2) (validator_congr _ _ _ hh (ha.parsed hw hc) rs)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSiteInput.lean
section

/-!
# Input string of a live or primed site

Section 9.2 uses a literal self-delimiting program prefix, the site's address,
four header bits, its incident communication bits, and zeros. The full string
is an input to the coefficient machine. The prescribed header word and address
are recovered from exactly the fields that appear on its input tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.ProcessorInput

open RAMLayout RAMSerialization

variable {d H w n : ℕ}

/-- Four header bits for a site, in the order group index, advice, incoming cut, and outgoing
cut. -/
abbrev Header := Fin 4 → Bool

/-- The four header bits are group index, advice, incoming cut, outgoing cut. -/
def header (index advice incoming outgoing : Bool) : Header := ![index, advice, incoming, outgoing]

/-- The low four bits of the site's initialized word hold its header. -/
def headerWord (_hw : 4 ≤ w) (hdr : Header) : Word w :=
  (RAMSerialization.wordBits w).symm fun i => if h : i.val < 4 then hdr ⟨i.val, h⟩ else false

theorem headerWord_bit (hw : 4 ≤ w) (hdr : Header) (j : Fin 4) :
    RAMSerialization.wordBits w (headerWord hw hdr) (j.castLE hw) = hdr j := by
  simp [headerWord]

theorem headerWord_padding (hw : 4 ≤ w) (hdr : Header) (j : Fin w) (hj : 4 ≤ j.val) :
    RAMSerialization.wordBits w (headerWord hw hdr) j = false := by simp [headerWord, Nat.not_lt.mpr hj]

/-- Address, literal index/advice and cut bits, and incident communication fields. -/
def payload (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool) : List Bool :=
  List.ofFn (RAMSerialization.wordBits d v) ++ List.ofFn hdr ++ List.ofFn inc

@[simp] theorem length_payload (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool) :
    (payload v hdr inc).length = d + 4 + width d H w := by simp only [payload, List.length_append, List.length_ofFn]

/-- The self-delimiting program prefix, site address, four header bits, and all incident
communication bits fit within the input length. -/
abbrev Fits (program : UniversalMachine.Program) (n d H w : ℕ) :=
  (UniversalMachine.programPrefix program).length + (d + 4 + width d H w) ≤ n

/-- Construct the site’s literal input by concatenating the program prefix, address, header,
and incident bits, then filling the available suffix with zeros. -/
def tape (program : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) : List Bool :=
  let used := (UniversalMachine.programPrefix program).length + (d + 4 + width d H w)
  UniversalMachine.programPrefix program ++ (payload v hdr inc ++ List.replicate (n-used) false)

theorem length_tape (p : UniversalMachine.Program) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    (tape p n v hdr inc).length = n := by
  simp only [tape, List.length_append, length_payload, List.length_replicate]
  unfold Fits at hf
  omega

/-- Index the fitted site input tape by its n positions to obtain a Boolean coefficient input. -/
def encode (program : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits program n d H w) : Fin n → Bool :=
  fun j => (tape program n v hdr inc)[j.val]'(by rw [length_tape _ _ _ _ hf]; exact j.isLt)

@[simp] theorem ofFn_encode (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    List.ofFn (encode p n v hdr inc hf) = tape p n v hdr inc := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_tape _ _ _ _ hf]
  · intro i _ _
    simp [encode]

/-- The first field really is the self-delimiting prefix accepted by the
universal coefficient machine, independently of all other sites' choices. -/
theorem decode (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    UniversalMachine.decode (List.ofFn (encode p n v hdr inc hf)) = some p := by
  rw [ofFn_encode, tape, UniversalMachine.decode_programPrefix]

theorem coefficient (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    acceptingCount (encode p n v hdr inc hf) =
      UniversalMachine.paths p (n^clockExponent) (UniversalMachine.initial p (tape p n v hdr inc)) := by
  dsimp only [acceptingCount]
  rw [decode, ofFn_encode]

/-- The exact suffix after the literal prefix, including zero padding. -/
theorem drop_prefix (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) :
    (tape p n v hdr inc).drop (UniversalMachine.programPrefix p).length =
      payload v hdr inc ++ List.replicate (n - ((UniversalMachine.programPrefix p).length +
        (d + 4 + width d H w))) false := by simp [tape]

/-- Every designated address, header, and communication bit can be read
directly at its own offset. -/
theorem payload_address (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (i : Fin d) : (payload v hdr inc)[i.val]? = some (RAMSerialization.wordBits d v i) := by
  simp only [payload, List.append_assoc]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

theorem payload_header (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (i : Fin 4) : (payload v hdr inc)[d+i.val]? = some (hdr i) := by
  simp only [payload, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

theorem payload_incident (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (i : Fin (width d H w)) : (payload v hdr inc)[d+4+i.val]? = some (inc i) := by
  simp only [payload, List.append_assoc]
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega), List.length_ofFn,
    show d+4+i.val-d = 4+i.val by omega]
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega), List.length_ofFn,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

end BurstRAM.ProcessorInput

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortIncident.lean
section

/-!
# Linear addressing of a site's incident fields

The word validator sees a contiguous bit array. Restricting the sender
arrays to a site uses the physical port offsets, including clamped ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- Extend the finite local bit array by zero at unused addresses. -/
def readIncident {n : ℕ} (inc : Fin n → Bool) (a : ℕ) : Bool :=
  if h : a < n then inc ⟨a, h⟩ else false

@[simp] theorem readIncident_at {n : ℕ} (inc : Fin n → Bool) (i : Fin n) :
    readIncident inc i.val = inc i := by simp [readIncident, i.isLt]

end RAMSort

namespace BurstRAM

open RAMLayout RAMSort

variable {d e w : ℕ}

/-- Read the bit at a site’s linear incident address from its shared sender arrays, returning
false beyond the incident layout. -/
def sortIncident (b : SendArrays d (2^e) w) (v : Fin (2^d)) (a : ℕ) : Bool :=
  readIncident (fun j ↦ (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)) a

@[simp] theorem sortIncident_offset (b : SendArrays d (2^e) w) (v : Fin (2^d))
    (slot : RAMLayout.Slot d (2^e) w) :
    sortIncident b v (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w b).val (v, slot) := by
  simp [sortIncident]

theorem record_width (e : ℕ) : 2^(2+e) = 4*2^e := by rw [Nat.pow_add]

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeRun.lean
section

/-!
# Deterministic routines inside a branching tape program

A run contains only one-record rows. Executing it consumes its recorded number
of transitions and preserves the multiplicity of all continuations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

open UniversalMachine Turing

variable {Q : Type*}

/-- An exact finite run of deterministic two-tape commands between named configurations. -/
inductive Runs (code : Control Q) :
    ℕ → Q → Tape Symbol → Tape Symbol → Q → Tape Symbol → Tape Symbol → Prop
  | nil (q t u) : Runs code 0 q t u q t u
  | cons {q t u q' a d b e n r x y}
      (h : code q t.head u.head = .one (.next q' a d b e))
      (tail : Runs code n q' (updateTape t a d) (updateTape u b e) r x y) :
      Runs code (n+1) q t u r x y

theorem Runs.single {code : Control Q} {q t u q' a d b e}
    (h : code q t.head u.head = .one (.next q' a d b e)) :
    Runs code 1 q t u q' (updateTape t a d) (updateTape u b e) :=
  .cons h (.nil ..)

theorem Runs.trans {code : Control Q} {a b q t u q' x y r x' y'}
    (h : Runs code a q t u q' x y) (g : Runs code b q' x y r x' y') :
    Runs code (a+b) q t u r x' y' := by
  induction h with
  | nil => simpa using g
  | cons hs _ ih => simpa [Nat.succ_add] using Runs.cons hs (ih g)

theorem Runs.count [Fintype Q] {code : Control Q} {n q t u q' x y}
    (h : Runs code n q t u q' x y) (start : Q) (fuel : ℕ) :
    RAMTape.count start code (fuel+n) q t u = RAMTape.count start code fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [Nat.add_succ, paths_step, hs]; exact ih

/-- A two-way tape specified by the cells to the left and at or to the right of the head. -/
abbrev cells := Tape.mk₂ (Γ := Symbol)

@[simp] theorem cells_head (l : List Symbol) (x : Symbol) (r : List Symbol) :
    (cells l (x :: r)).head = x := rfl

@[simp] theorem cells_head_nil (l : List Symbol) : (cells l []).head = 0 := rfl

@[simp] theorem update_stay (t : Tape Symbol) : updateTape t t.head 0 = t := Tape.write_self t

theorem update_right (l r : List Symbol) (x y : Symbol) :
    updateTape (cells l (x :: r)) y 2 = cells (y :: l) r := rfl

theorem update_left (l r : List Symbol) (x z y : Symbol) :
    updateTape (cells (z :: l) (x :: r)) y 1 = cells l (z :: y :: r) := rfl

theorem cells_nil_cons_blank (l r : List Symbol) :
    cells l (r ++ [0]) = cells l r := by
  have he : ListBlank.mk (r ++ [(0 : Symbol)]) = ListBlank.mk r :=
    Quotient.sound (Or.inr ⟨1, rfl⟩)
  exact congrArg (Tape.mk' (ListBlank.mk l)) he

/-- The head points to the stack top and every cell on its left is blank. -/
abbrev tapeList (s : List Symbol) := cells [] s

theorem cells_blank_left (s : List Symbol) : cells [0] s = tapeList s :=
  congrArg (fun l => Tape.mk' l (ListBlank.mk s))
    (show ListBlank.mk [(0 : Symbol)] = ListBlank.mk [] from Quotient.sound (Or.inr ⟨1, rfl⟩))

@[simp] theorem pop_cell (a : Symbol) (s : List Symbol) :
    updateTape (tapeList (a :: s)) 0 2 = tapeList s := cells_blank_left s

theorem left_for_push (s : List Symbol) :
    updateTape (tapeList s) (tapeList s).head 1 = tapeList (0 :: s) := by
  change ((tapeList s).write (tapeList s).head).move .left = _
  rw [Tape.write_self]
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk s)).move .left = _
  rw [Tape.move_left_mk']
  rfl

@[simp] theorem replace_top (a x : Symbol) (s : List Symbol) :
    updateTape (tapeList (x :: s)) a 0 = tapeList (a :: s) := rfl

@[simp] theorem write_left (a x : Symbol) (s : List Symbol) :
    updateTape (tapeList (x :: s)) a 1 = tapeList (0 :: a :: s) := rfl

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeStackControl.lean
section

/-!
# Two physical tapes for a fixed finite bank of bit stacks

The first tape lists the stacks in order, each terminated by a blank.
To reach stack `i`, move the preceding symbols onto the second tape. Each
saved symbol gets a nonblank tag, so a stored delimiter is distinguishable
from the empty scratch tape. A push or pop takes place at the exposed top.
Then restore the saved prefix, clearing every scratch cell as it is consumed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

/-- Control states used to scan to one stack and restore the packed tape. -/
inductive Phase (k : ℕ) (Q : Type*) where
  | ready (q : Q)
  | seek (q : Q) (remaining : Fin (k+1))
  | stash (q : Q) (remaining : Fin (k+1)) (value : Symbol)
  | tag (q : Q) (remaining : Fin (k+1))
  | pushing (q : Q) (bit : Bool)
  | restore (q : Q)
  | value (q : Q)
  | write (q : Q) (value : Symbol)
  deriving Fintype

/-- Encode a Boolean by one of the two nonblank tape symbols. -/
def bit (b : Bool) : Symbol := if b then 2 else 1

variable {k : ℕ} {Q : Type*}

/-- Number of further stack separators to cross after reading this symbol. -/
def remaining (i : Fin (k+1)) (x : Symbol) : Fin (k+1) :=
  if x = 0 then ⟨i.val-1, by omega⟩ else i

/-- The physical two-tape instructions implementing the given stack table. -/
def rows (code : StackCode (Fin k) Q) : Control (Phase k Q)
  | .ready q, x, y =>
    match code q with
    | .push i .. | .pop i .. => .one (.next (.seek q i.castSucc) x 0 y 0)
    | .goto q' => .one (.next (.ready q') x 0 y 0)
    | .choose low high => .two (.next (.ready low) x 0 y 0) (.next (.ready high) x 0 y 0)
    | .halt b => .one (.halt b)
  | .seek q i, x, y =>
    if i.val = 0 then match code q with
      | .push _ b q' => .one (.next (.pushing q' b) x 1 y 0)
      | .pop _ f => if x = 0 then .one (.next (.restore (f none)) x 0 y 0)
        else .one (.next (.restore (f (some (x = 2)))) 0 2 y 0)
      | _ => .stop
    else .one (.next (.stash q (remaining i x) x) 0 2 y 1)
  | .stash q i x, a, _ => .one (.next (.tag q i) a 0 x 1)
  | .tag q i, x, _ => .one (.next (.seek q i) x 0 2 0)
  | .pushing q b, _, y => .one (.next (.restore q) (bit b) 0 y 0)
  | .restore q, x, y => if y = 0 then .one (.next (.ready q) x 0 y 0)
      else .one (.next (.value q) x 0 0 2)
  | .value q, x, y => .one (.next (.write q y) x 1 0 2)
  | .write q x, _, y => .one (.next (.restore q) x 0 y 0)

/-- Store the nearest saved symbol first. -/
def scratch (saved : List Symbol) : List Symbol :=
  saved.flatMap fun x => [2, x]

variable (code : StackCode (Fin k) Q)

theorem restore_run (q : Q) (saved data : List Symbol) :
    Runs (rows code) (3 * saved.length + 1) (.restore q) (tapeList data)
      (tapeList (scratch saved)) (.ready q) (tapeList (saved.reverse ++ data)) (tapeList []) := by
  induction saved generalizing data with
  | nil =>
    change Runs (rows code) 1 (.restore q) (tapeList data) (tapeList []) (.ready q) (tapeList data) (tapeList [])
    apply Runs.cons rfl
    rw [update_stay]
    exact .nil ..
  | cons x xs ih =>
    have h := ih (x :: data)
    simp only [scratch, List.flatMap_cons, List.cons_append, List.nil_append,
      List.reverse_cons, List.append_assoc, List.length_cons, Nat.mul_succ] at *
    rw [show 3 * xs.length + 3 + 1 = ((3 * xs.length + 1 + 1) + 1) + 1 by omega]
    apply Runs.cons rfl
    simp only [update_stay, pop_cell]
    apply Runs.cons rfl
    simp only [left_for_push, pop_cell]
    apply Runs.cons rfl
    simpa only [replace_top, update_stay, cells_head] using h

/-- The byte stream of a block of consecutive stacks. -/
def fields (ss : List (List Bool)) : List Symbol :=
  ss.flatMap fun s => s.map bit ++ [0]

@[simp] theorem fields_cons (s : List Bool) (ss : List (List Bool)) :
    fields (s :: ss) = s.map bit ++ 0 :: fields ss := by simp [fields, List.append_assoc]

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeStackScan.lean
section

/-!
# Seeking an addressed bit stack

The finite counter counts delimiters. Every saved cell, including an internal
blank, takes exactly three physical transitions and two scratch cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

private theorem scan_cell (q : Q) (i : Fin (k+1)) (hi : i.val ≠ 0) (x : Symbol)
    (data saved : List Symbol) :
    Runs (rows code) 3 (.seek q i) (tapeList (x :: data)) (tapeList (scratch saved))
      (.seek q (remaining i x)) (tapeList data) (tapeList (scratch (x :: saved))) := by
  apply Runs.cons (show rows code (.seek q i) (tapeList (x :: data)).head
    (tapeList (scratch saved)).head = .one (.next (.stash q (remaining i x) x) 0 2
    (tapeList (scratch saved)).head 1) by simp [rows, hi])
  simp only [pop_cell, left_for_push]
  apply Runs.cons rfl
  simp only [update_stay, write_left]
  apply Runs.cons rfl
  simp only [update_stay, replace_top]
  exact .nil ..

private theorem scan_field (q : Q) (i : Fin (k+1)) (hi : i.val ≠ 0) (s : List Bool)
    (data saved : List Symbol) :
    Runs (rows code) (3 * (s.length + 1)) (.seek q i) (tapeList (s.map bit ++ 0 :: data))
      (tapeList (scratch saved)) (.seek q (remaining i 0)) (tapeList data)
      (tapeList (scratch (0 :: (s.map bit).reverse ++ saved))) := by
  induction s generalizing saved with
  | nil => exact scan_cell code q i hi 0 data saved
  | cons b s ih =>
    have hcell := scan_cell code q i hi (bit b) (s.map bit ++ 0 :: data) saved
    have hbit : remaining i (bit b) = i := by cases b <;> simp [bit, remaining]
    rw [hbit] at hcell
    have h := hcell.trans (ih (bit b :: saved))
    simpa [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using h

/-- The target stack follows the explicitly listed prefix of stacks. -/
theorem seek_run (q : Q) (ss : List (List Bool)) (hs : ss.length ≤ k) (data saved : List Symbol) :
    Runs (rows code) (3 * (fields ss).length) (.seek q ⟨ss.length, by omega⟩)
      (tapeList (fields ss ++ data)) (tapeList (scratch saved))
      (.seek q 0) (tapeList data) (tapeList (scratch ((fields ss).reverse ++ saved))) := by
  induction ss generalizing saved with
  | nil => exact .nil ..
  | cons s ss ih =>
    let i : Fin (k+1) := ⟨ss.length+1, by simp only [List.length_cons] at hs; omega⟩
    have hr : remaining i 0 = ⟨ss.length, by simp at hs; omega⟩ := by
      apply Fin.ext
      simp [remaining, i]
    have hfield := scan_field code q i (by simp [i]) s (fields ss ++ data) saved
    rw [hr] at hfield
    have htail := ih (by simp at hs; omega) (0 :: (s.map bit).reverse ++ saved)
    simpa [i, Nat.mul_add, Nat.mul_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hfield.trans htail

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StructuredStackClock.lean
section

/-! # Stop bounds through deterministic prefixes of the transcript validator

A deterministic parser consumes a known number of steps before entering the
nondeterministic part of the validator. At that point every accepting or rejecting
branch has its own path length. A common bound on all leaves permits any larger
clock to be used without changing the path count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K Q : Type*} [DecidableEq K] {code : StackCode K Q}

/-- The normal stop budget of a deterministic prefix is added to the budget at its exit. -/
theorem StackRuns.stopsWithin_iff {n q s u v} (h : StackRuns code n q s u v) (fuel : ℕ) :
    StopsWithin code (fuel+n) q s ↔ StopsWithin code fuel u v := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [StopsWithin]

theorem StopsWithin.mono {n m : ℕ} (hnm : n ≤ m) {q : Q} {s : Stacks K}
    (h : StopsWithin code n q s) : StopsWithin code m q s := by
  induction n generalizing m q s with
  | zero => exact h.elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    cases he : code q <;> simp only [StopsWithin, he] at h ⊢
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ⟨ih (by omega) h.1, ih (by omega) h.2⟩

/-- Once every leaf has halted, enlarging the budget preserves the entire multiplicity. -/
theorem StopsWithin.stackPaths_eq {n m : ℕ} (hnm : n ≤ m) {q : Q} {s : Stacks K}
    (h : StopsWithin code n q s) : stackPaths code m q s = stackPaths code n q s := by
  induction n generalizing m q s with
  | zero => exact h.elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    cases he : code q <;> simp only [StopsWithin, he] at h <;> simp only [stackPaths, he]
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact congrArg₂ (· + ·) (ih (by omega) h.1) (ih (by omega) h.2)

end RAMTape

end VPVNP
end Computability
end OAI

end

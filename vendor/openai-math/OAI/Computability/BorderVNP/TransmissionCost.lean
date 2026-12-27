-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.RoutingISAAddress
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.TransmissionISA
import Mathlib.Algebra.BigOperators.Intervals

-- OAI/Computability/BorderVNP/DiagonalResidueRAMScan.lean
section

/-!
# Sequential scans of binary choices and shared gate records

The first scan consumes exactly one branch per private input bit. The second
scan is deterministic. Neither scans the exponential set of possible grid
points or uses a full pin as an address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA
variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- One complete structured execution with prescribed positive weight, binary
choices, clock and final memory. -/
def Exact (c : Code) (s : Bank w) (m : Memory w) (bs : List Bool) (k : ℕ)
    (z : Bank w) (mz : Memory w) : Prop :=
  ∃ es, Runs pub macros c s m es z mz ∧ TraceOK es bs k

variable {pub macros}

/-- Concatenation of positive-weight executions. -/
theorem Exact.seq {c d : Code} {s t z : Bank w} {m mt mz : Memory w} {bs cs : List Bool}
    {a b : ℕ} (h : Exact pub macros c s m bs a t mt)
    (j : Exact pub macros d t mt cs b z mz) :
    Exact pub macros (.seq c d) s m (bs++cs) (a+b) z mz := by
  obtain ⟨es,he,ke⟩ := h
  obtain ⟨fs,hf,kf⟩ := j
  exact ⟨es++fs,.seq he hf,ke.append kf⟩

/-- Sequentially store the guessed words at consecutive addresses. -/
def putBits (m : Memory w) (start : ℕ) : List Bool → Memory w
  | [] => m
  | b :: bs => putBits (Function.update m start (wordBit w b)) (start+1) bs

/-- Sequentially evaluate gate rows, assigning their fresh destinations. -/
def putRows (m : Memory w) (start : ℕ) : List Row → Memory w
  | [] => m
  | r :: rs => putRows (Function.update m start (r.value m)) (start+1) rs

/-- Advice records at the given start and all their source addresses fit. -/
def loadedRows (m : Memory w) (ip : ℕ) : List Row → Prop
  | [] => True
  | r :: rs => r.atAddress m ip ∧ r.left < 2^w ∧ r.right < 2^w ∧ loadedRows m (ip+3) rs

/-- Memory strictly below the first record is independent of all advice words. -/
theorem loadedRows_congr {m m' : Memory w} (ip : ℕ) (rs : List Row)
    (h : ∀ j ≥ ip, m' j = m j) (hs : loadedRows m ip rs) : loadedRows m' ip rs := by
  induction rs generalizing ip with
  | nil => trivial
  | cons r rs ih =>
    rcases hs with ⟨⟨h₀,h₁,h₂⟩, hl, hr, rest⟩
    exact ⟨⟨(h _ le_rfl).trans h₀, (h _ (by omega)).trans h₁, (h _ (by omega)).trans h₂⟩, hl, hr,
      ih _ (fun j hj => h _ (by omega)) rest⟩

variable (pub macros)

/-- The loop over private binary words has exactly one execution for the
specified choices, including its final guard test. -/
theorem guess_loop (d : Frame) (bs : List Bool) (s : Bank w) (m : Memory w) (i start : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start)
    (hn : i + bs.length = d.guesses) (hbound : d.guesses < 2^w)
    (hspace : start + bs.length < 2^w) :
    ∃ z, Exact pub macros (.whileLt 41 33 guessBody) s m bs (6 * bs.length + 1) z
      (putBits m start bs) ∧ d.stable z ∧ z 40 = word w (start+bs.length) := by
  induction bs generalizing s m i start with
  | nil =>
    have eq : i = d.guesses := by simpa using hn
    have endLoop : ¬s 41 < s 33 := by simp [hi,hs.1.2.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs, by simpa using hc⟩
  | cons b bs ih =>
    have hit : i < d.guesses := by simp at hn; omega
    have guard : s 41 < s 33 := by
      change (s 41).val < (s 33).val
      rw [hi,hs.1.2.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    let e := effect b s m guessBody
    obtain ⟨hs', hc', hi', hm', ht⟩ := guess_effect d s m b hs start i hc hi (by simp at hspace; omega)
    obtain ⟨z,⟨es,hr,he⟩,hstable,hcursor⟩ := ih e.bank e.mem (i+1) (start+1) hs' hi' hc'
      (by simp at hn; omega) (by simp at hspace; omega)
    have step := Runs.whileStep guard (guessBody_runs pub macros b s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable, ?_⟩
    · simpa only [putBits, ← hm'] using step
    · rw [show 6 * (b :: bs).length + 1 = 5 + (6*bs.length+1) + 1 by simp; omega]
      exact tr
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hcursor

/-- The deterministic loop scans the actual three-word gate records.
Writes to the preceding valuation bank preserve the remaining advice. -/
theorem gate_loop (d : Frame) (rs : List Row) (s : Bank w) (m : Memory w) (i start ip : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start) (hp : s 42 = word w ip)
    (hn : i + rs.length = d.gates) (hbound : d.gates < 2^w)
    (hspace : start + rs.length ≤ ip) (hip : ip + 3 * rs.length < 2^w)
    (ha : loadedRows m ip rs) :
    ∃ z, Exact pub macros (.whileLt 41 32 gateBody) s m [] (14 * rs.length + 1) z
      (putRows m start rs) ∧ d.stable z := by
  induction rs generalizing s m i start ip with
  | nil =>
    have eq : i = d.gates := by simpa using hn
    have endLoop : ¬s 41 < s 32 := by simp [hi,hs.1.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs⟩
  | cons r rs ih =>
    have hit : i < d.gates := by simp at hn; omega
    have guard : s 41 < s 32 := by
      change (s 41).val < (s 32).val
      rw [hi,hs.1.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    rcases ha with ⟨hrow, hl, hright, htail⟩
    let e := effect false s m gateBody
    obtain ⟨hs', hc', hi', hp', hm', ht⟩ := gate_effect d s m hs start i ip hc hi hp r hrow hl hright
      (by simp at hspace hip; omega) (by simp [Nat.mul_succ] at hip; omega)
    have ha' : loadedRows e.mem (ip+3) rs := by
      apply loadedRows_congr _ _ _ htail
      intro j hj
      rw [show e.mem = _ from hm', Function.update_of_ne (by simp at hspace; omega : j ≠ start)]
    obtain ⟨z,⟨es,hr,he⟩,hstable⟩ := ih e.bank e.mem (i+1) (start+1) (ip+3) hs' hi' hc' hp'
      (by simp at hn; omega) (by simp at hspace; omega) (by simp [Nat.mul_succ] at hip; omega) ha'
    have step := Runs.whileStep guard (gateBody_runs pub macros s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable⟩
    · simpa only [putRows, ← hm'] using step
    · rw [show 14 * (r :: rs).length + 1 = 13 + (14*rs.length+1) + 1 by simp; omega]
      exact tr

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMLoad.lean
section

/-! # Preparing finite advice and verifying the two valuation scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- A bit scan changes only its own interval. -/
theorem putBits_outside (m : Memory w) (start : ℕ) (bs : List Bool) (j : ℕ)
    (hj : j < start ∨ start + bs.length ≤ j) : putBits m start bs j = m j := by
  induction bs generalizing m start with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hj
    rw [putBits, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ start)]

/-- Every bit is stored in the designated word of the input interval. -/
theorem putBits_get (m : Memory w) (start : ℕ) (bs : List Bool) (i : Fin bs.length) :
    putBits m start bs (start+i.val) = wordBit w bs[i.val] := by
  induction bs generalizing m start with
  | nil => exact i.elim0
  | cons b bs ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      rw [putBits, putBits_outside _ _ _ _ (Or.inl (by simp))]
      simp
    | succ j =>
      have hj : j < bs.length := by simpa using hi
      simpa only [putBits, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        ih (Function.update m start (wordBit w b)) (start+1) ⟨j,hj⟩

/-- The memory initially contains both constant bits and the query. -/
def queryLoaded (m : Memory w) (base : ℕ) (x : Fin u → Bool) : Prop :=
  (∀ b : Bool, m (base+b.toNat) = wordBit w b) ∧
  ∀ i, m (base+2+i.val) = wordBit w (x i)

/-- Appending a complete private guess vector produces exactly the input
valuation expected by the shared gate evaluator. -/
theorem putBits_knows (m : Memory w) (base : ℕ) (x : Fin u → Bool) (y : Fin v → Bool)
    (hx : queryLoaded m base x) :
    Knows base x y Fin.elim0 (putBits m (base+2+u) (List.ofFn y)) := by
  intro r
  cases r with
  | const b =>
    change putBits m _ _ (base+b.toNat) = _
    rw [putBits_outside _ _ _ _ (Or.inl (by cases b <;> simp <;> omega))]
    exact hx.1 b
  | var t =>
    cases t with
    | inl i =>
      change putBits m _ _ (base+2+i.val) = _
      rw [putBits_outside _ _ _ _ (Or.inl (by omega))]
      exact hx.2 i
    | inr j =>
      have h := putBits_get m (base+2+u) (List.ofFn y) ⟨j.val, by simp⟩
      simpa [address, Ref.read] using h
  | gate i => exact i.elim0

/-- Gate writes change only their consecutive output cells. -/
theorem putRows_outside (m : Memory w) (start : ℕ) (rs : List Row) (a : ℕ)
    (h : a < start ∨ start+rs.length ≤ a) : putRows m start rs a = m a := by
  induction rs generalizing start m with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons] at h
    rw [putRows,ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- Sequential scans can be split at any gate boundary. -/
theorem putRows_append (m : Memory w) (start : ℕ) (a b : List Row) :
    putRows m start (a++b) = putRows (putRows m start a) (start+a.length) b := by
  induction a generalizing m start with
  | nil => simp [putRows]
  | cons r rs ih => simp [putRows, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Scanning the three-word advice for the given shared-gate program computes
the same memory as its typed, snoc-indexed execution. -/
theorem putRows_typed (m : Memory w) (base : ℕ) (p : Program (Fin u ⊕ Fin v) k) :
    putRows m (gateBase base u v) (List.ofFn (rows base p)) = executeGates base m p := by
  induction p with
  | nil => simp [rows, putRows, executeGates]
  | snoc p r ih =>
    simp only [rows, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
      putRows_append, putRows, List.length_ofFn, ih, executeGates]

/-- All gates reference only cells within the finite valuation bank. -/
theorem rows_addresses (base : ℕ) (p : Program (Fin u ⊕ Fin v) k) (i : Fin k) :
    (rows base p i).left < gateBase base u v + k ∧
      (rows base p i).right < gateBase base u v + k := by
  induction p with
  | nil => exact i.elim0
  | @snoc k p g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rows, Fin.snoc_last]
      cases g with
      | and a b => exact ⟨(address_lt base a).trans (by omega), (address_lt base b).trans (by omega)⟩
      | not a => exact ⟨(address_lt base a).trans (by omega), (address_lt base a).trans (by omega)⟩
    · simp only [rows, Fin.snoc_castSucc]
      exact ⟨(ih j).1.trans (by omega),(ih j).2.trans (by omega)⟩

/-- Serialize the gate records as three words per gate. -/
def adviceData (rs : List Row) : List (Word w) :=
  rs.flatMap fun r => [word w r.left, word w r.right, wordBit w r.invert]

/-- The exact advice length contains three words per gate and no table of
the verifier's values on different queries. -/
theorem adviceData_length (rs : List Row) : (adviceData (w := w) rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [adviceData, Nat.mul_succ] at ih ⊢; omega

/-- A packed advice array supplies exactly the required sequential records. -/
theorem loadedRows_of_packed (m : Memory w) (a : ℕ) (rs : List Row)
    (hdata : ∀ i : Fin (adviceData (w := w) rs).length, m (a+i.val) = (adviceData rs)[i.val])
    (hfit : ∀ r ∈ rs, r.left < 2^w ∧ r.right < 2^w) : loadedRows m a rs := by
  induction rs generalizing a with
  | nil => trivial
  | cons r rs ih =>
    have hrow := hfit r (by simp)
    have get (i : ℕ) (hi : i < 3) := hdata ⟨i, by simp [adviceData]; omega⟩
    refine ⟨⟨?_,?_,?_⟩,hrow.1,hrow.2,ih (a+3) ?_ (fun z hz => hfit z (by simp [hz]))⟩
    · simpa [adviceData] using get 0 (by decide)
    · simpa [adviceData] using get 1 (by decide)
    · simpa [adviceData] using get 2 (by decide)
    · intro i
      have hi := i.isLt
      have h := hdata ⟨i.val+3, by simp [adviceData] at hi ⊢; omega⟩
      simpa [adviceData, Nat.add_assoc, Nat.add_comm 3] using h

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMGather.lean
section

/-!
# Native indirect gather of the public residue query

The advised source list contains one physical address per public query bit.
The source address is fetched before the bit at that address is read. Only
the constant bits and the consecutive query destination words are changed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Initialize the valuation bank with its two constants and calculate the address
of the gather list immediately following the gate records. -/
def gatherSetup : Code := .block [
  .constant 38 1, .constant 39 0, .copy 40 35, .store 40 39,
  .binary .add 40 40 38, .store 40 38, .binary .add 40 40 38,
  .constant 42 3, .binary .mul 42 32 42, .binary .add 42 34 42, .copy 41 39]

/-- Gather a bit from the indicated actual shared address. -/
def gatherBody : Code := .block [
  .load 43 42, .load 44 43, .store 40 44,
  .binary .add 40 40 38, .binary .add 42 42 38, .binary .add 41 41 38]

/-- Materialize the full query using the number of bits in the installed frame. -/
def gather : Code := .seq gatherSetup (.whileLt 41 37 gatherBody)

variable {w : ℕ}

/-- Natural multiplication agrees with the machine's modular multiplication. -/
theorem word_mul (w i j : ℕ) : word w (i*j) = word w i * word w j := Fin.ext (Nat.mul_mod ..)

/-- The two constant writes at the start of the valuation bank. -/
def setConstants (m : Memory w) (base : ℕ) : Memory w :=
  Function.update (Function.update m base 0) (base+1) 1

/-- The input lists are an address stream and a canonical bit at each referenced
physical source. -/
def sourcesAt (m : Memory w) (ip : ℕ) : List (ℕ × Bool) → Prop
  | [] => True
  | (addr,b)::xs => m ip = word w addr ∧ addr < 2^w ∧ m addr = wordBit w b ∧ sourcesAt m (ip+1) xs

/-- A write outside the source and gather-list intervals preserves the input table. -/
theorem sourcesAt_update (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool)) (a : ℕ) (b : Word w)
    (h : sourcesAt m ip xs) (he : a < ip) (hs : ∀ t ∈ xs, t.1 ≠ a) :
    sourcesAt (Function.update m a b) ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨addr,bit⟩ := x
    obtain ⟨hh,hf,hb,ht⟩ := h
    have other := hs (addr,bit) (by simp)
    exact ⟨(Function.update_of_ne (by omega : ip ≠ a) ..).trans hh,hf,
      (Function.update_of_ne other ..).trans hb,ih _ ht (by omega) (fun t h => hs _ (by simp [h]))⟩

/-- Word effects of the gather initializer, including the actual two stores. -/
theorem gather_setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s)
    (hb : d.base+1 < 2^w) :
    let e := effect false s m gatherSetup
    d.stable e.bank ∧ e.bank 40 = word w (d.base+2) ∧ e.bank 41 = 0 ∧
      e.bank 42 = word w (d.advice+3*d.gates) ∧ e.mem = setConstants m d.base ∧
      TraceOK e.trace [] 11 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  have add1 (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  have mul3 (a : ℕ) : word w a * Fin.ofNat (2^w) 3 = word w (3*a) := by
    rw [Nat.mul_comm,word_mul]; rfl
  simp only [gatherSetup,Code.block,effect]
  simp [Frame.stable,Frame.loaded,Function.update, BinaryOp.eval, TraceOK,tick,setConstants,
    h₀,h₁,h₂,h₃,h₄,h₅,-word_add,word_val _ _ (show d.base<2^w by omega)]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change word w d.base + 1 + 1 = word w (d.base+2)
    rw [add1,add1]
  · rw [word_add,← mul3]
    rfl
  · change Function.update (Function.update m d.base 0) (word w d.base + 1).val 1 =
      Function.update (Function.update m d.base 0) (d.base+1) 1
    rw [add1,word_val _ _ hb]

/-- A complete indirect fetch, write and cursor advance takes six ticks and
leaves the six header operands and the two fixed constants unchanged. -/
theorem gather_body_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (start ip i a : ℕ) (b : Bool) (hstart : s 40 = word w start) (hi : s 41 = word w i)
    (hip : s 42 = word w ip) (hword : m ip = word w a) (hbit : m a = wordBit w b)
    (hsfit : start < 2^w) (hifit : ip < 2^w) (hafit : a < 2^w) :
    let e := effect false s m gatherBody
    d.stable e.bank ∧ e.bank 40 = word w (start+1) ∧ e.bank 41 = word w (i+1) ∧
      e.bank 42 = word w (ip+1) ∧ e.mem = Function.update m start (wordBit w b) ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
  simp [gatherBody,Code.block,effect,Frame.stable,Frame.loaded,Function.update,BinaryOp.eval,TraceOK,tick,
    h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hstart,hi,hip,word_val _ _ hsfit,word_val _ _ hifit,word_val _ _ hafit,
    hword,hbit]

/-- Scan all query bits on true memory, maintaining the source addresses and
their values while earlier output words are written. -/
theorem gather_loop (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (d : Frame)
    (s : Bank w) (m : Memory w) (start ip i : ℕ) (xs : List (ℕ × Bool))
    (hs : d.stable s) (hstart : s 40 = word w start) (hi : s 41 = word w i) (hip : s 42 = word w ip)
    (hn : i+xs.length = d.query) (hq : d.query < 2^w) (hsrc : sourcesAt m ip xs)
    (hsep : start + xs.length ≤ ip) (hipFit : ip + xs.length < 2^w)
    (hdis : ∀ t ∈ xs, t.1 < start ∨ start+xs.length ≤ t.1) :
    ∃ t, Exact pub mac (.whileLt 41 37 gatherBody) s m [] (7*xs.length+1) t
      (putBits m start (xs.map Prod.snd)) ∧ d.stable t := by
  induction xs generalizing s m start ip i with
  | nil =>
    have he : i=d.query := by simpa using hn
    exact ⟨s,⟨[tick w],.whileDone (by simp [hi,hs.1.2.2.2.2.2,he]),by simp [TraceOK,tick]⟩,hs⟩
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have hit : i<d.query := by simp at hn; omega
    have guard : s 41 < s 37 := by
      change (s 41).val < (s 37).val
      rw [hi,hs.1.2.2.2.2.2,word_val _ _ (hit.trans hq),word_val _ _ hq]; exact hit
    obtain ⟨ha,haf,hb,ht⟩ := hsrc
    let e := effect false s m gatherBody
    obtain ⟨hst,hst',hi',hip',hm',he⟩ := gather_body_effect d s m hs start ip i a b hstart hi hip
      ha hb (by simp at hsep hipFit; omega) (by simp at hipFit; omega) haf
    have hnext : sourcesAt e.mem (ip+1) xs := by
      rw [show e.mem = _ from hm']
      apply sourcesAt_update _ _ _ _ _ ht (by simp at hsep; omega)
      intro t ht
      have hd := hdis t (by simp [ht])
      simp only [List.length_cons] at hd; omega
    obtain ⟨t,⟨es,hr,tr⟩,hz⟩ := ih e.bank e.mem (start+1) (ip+1) (i+1) hst hst' hi' hip'
      (by simp at hn; omega) hnext (by simp at hsep; omega) (by simp at hipFit; omega)
      (fun t ht => by have hh := hdis t (by simp [ht]); simp only [List.length_cons] at hh; omega)
    have step := Runs.whileStep guard (effect_runs pub mac false s m gatherBody (by decide)) hr
    have tr' := (he.append tr).cons_tick
    refine ⟨t,⟨tick w :: (e.trace++es),?_,?_⟩,hz⟩
    · simpa only [List.map_cons,putBits,← hm'] using step
    · rw [show 7*((a,b)::xs).length+1 = 6+(7*xs.length+1)+1 by simp; omega]
      exact tr'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMEvaluate.lean
section

/-!
# Native evaluation of an advised bit circuit on a residue-entry query

The RAM fixes its code independently of every field, length and advice word.
Correctness includes arbitrary shared gate references and all gate-free outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Six native operand words for the selected bit verifier. -/
def frame (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Frame :=
  ⟨k,v,advice,base,address base c.output,u⟩

/-- Memory supplies the compiled gate records packed in consecutive words. -/
def hasAdvice (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Prop :=
  let data := adviceData (w := w) (List.ofFn (rows base c.program))
  ∀ i : Fin data.length, m (advice+i.val) = data[i.val]

/-- Each of the six operands and the compiled advice fit, so the gate reader
reaches the designated value after the two complete loops. Its count of ordinary
instructions is exact for each private tape, independently of its bits. -/
theorem evaluate_stores_preserves (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz ∧
      ∀ a, a < base+2+u ∨ gateBase base u v+k ≤ a → mz a = m a := by
  let d := frame base advice c
  let bs := List.ofFn y
  let rs := List.ofFn (rows base c.program)
  let start := base + 2 + u
  let dest := gateBase base u v
  have hspace : dest + k ≤ advice := hf.1
  have hlimit : advice + 3*k < 2^w := hf.2
  have hword : 1 < 2^w := by dsimp only [dest,gateBase] at hspace; omega
  let e := effect false s m setup
  obtain ⟨hstable,hcursor,hcounter,hmem,htrace⟩ := setup_effect d s m hs
  have hsetup : Exact pub macros setup s m [] 6 e.bank m :=
    ⟨e.trace, by simpa only [hmem] using setup_runs pub macros s m, htrace⟩
  obtain ⟨t,hrguess,ht,hc⟩ := guess_loop pub macros d bs e.bank m 0 start hstable hcounter hcursor
    (by simp [d,frame,bs]) (by dsimp only [d,frame,dest,gateBase] at *; omega)
    (by simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)
  let mt := putBits m start bs
  let t₁ := Function.update t (41 : Reg) (t 39)
  let t₂ := Function.update t₁ (42 : Reg) (t₁ 34)
  have cp₁ : Exact pub macros (.copy 41 39) t mt [] 1 t₁ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have cp₂ : Exact pub macros (.copy 42 34) t₁ mt [] 1 t₂ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have ht₂ : d.stable t₂ := by
    rcases ht with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
    simp [Frame.stable, Frame.loaded, t₂, t₁, Function.update,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  have hi₂ : t₂ 41 = word w 0 := by simp [t₂,t₁,Function.update,ht.2.2]
  have hc₂ : t₂ 40 = word w dest := by simpa [t₂,t₁,Function.update,dest,gateBase,start,bs] using hc
  have hp₂ : t₂ 42 = word w advice := by simpa [t₂,t₁,Function.update] using (show t 34 = word w advice from ht.1.2.2.1)
  have hrows : loadedRows mt advice rs := by
    apply loadedRows_congr _ _ (fun j hj => putBits_outside m start bs j (Or.inr (by
      simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)))
    apply loadedRows_of_packed m advice rs ha
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have h := rows_addresses base c.program i
    change _ < dest+k ∧ _ < dest+k at h
    exact ⟨h.1.trans_le (by omega),h.2.trans_le (by omega)⟩
  obtain ⟨z,hgate,hz⟩ := gate_loop pub macros d rs t₂ mt 0 dest advice ht₂ hi₂ hc₂ hp₂
    (by simp [rs,d,frame]) (by dsimp only [d,frame]; omega) (by simpa [rs] using hspace)
    (by simpa [rs] using hlimit) hrows
  let mz := putRows mt dest rs
  let z' := Function.update z (42 : Reg) (mz (z 36).val)
  have hload : Exact pub macros (.load 42 36) z mz [] 1 z' mz :=
    ⟨_,Runs.load pub macros _ _ z mz,by simp [TraceOK]⟩
  have full := hsetup.seq (hrguess.seq (cp₁.seq (cp₂.seq (hgate.seq hload))))
  refine ⟨z',mz,?_,?_,?_,?_,?_⟩
  · convert full using 1 <;> simp [evaluate,Code.block,bs,rs]
    omega
  · have houtput := read_output hword (putBits_knows m base x y hx) c
    have haddr := address_lt base c.output
    have hreg : z 36 = word w (address base c.output) := hz.1.2.2.2.2.1
    rw [show z' 42 = mz (z 36).val by simp [z'], hreg, word_val _ _ (by change _ < dest+k at haddr; omega)]
    exact (congrFun (putRows_typed mt base c.program) _).trans houtput
  · simp [z',hz.2.1]
  · change Knows base x y _ (putRows mt (gateBase base u v) (List.ofFn (rows base c.program)))
    rw [putRows_typed]
    exact executeGates_correct hword (putBits_knows m base x y hx) c.program

  · intro a ha
    change putRows mt dest rs a = m a
    rw [putRows_outside mt dest rs a (by simp [dest,rs,gateBase] at *; omega)]
    exact putBits_outside m start bs a (by simp [start,bs,gateBase] at *; omega)

/-- Normal execution materializes every shared input and output wire, including
those read by a subsequent multi-output decoder. -/
theorem evaluate_stores (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz := by
  obtain ⟨z,mz,r,b,one,values,_⟩ := evaluate_stores_preserves pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,r,b,one,values⟩

/-- Normal evaluation returns the circuit's selected output in register 42. -/
theorem evaluate_checked (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 := by
  obtain ⟨z,mz,run,answer,one,_⟩ := evaluate_stores pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,run,answer,one⟩

/-- A verifier returning one passes the guard and the physical program accepts
after precisely the advertised number of ticks. -/
theorem reader_accepts (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) (hy : c.eval (Sum.elim x y) = true) :
    ∃ es, TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es ∧
      TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨z,mz,⟨es,run,htr⟩,hz,hone⟩ := evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have accept : z 42 = z 38 := by rw [hz,hone,hy]; rfl
  have ok : Runs pub macros (.ifEq 42 38 .nop .reject) z mz [tick w,tick w] z mz :=
    .ifEq (by rw [ite_eq_left accept]; exact Runs.localStep mz rfl rfl)
  have whole : Runs pub macros reader s m (es++[tick w,tick w]) z mz := .seq run ok
  have finalTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
  exact ⟨_,whole.execute,by simpa [ticks,Nat.add_assoc] using htr.append finalTrace⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMReplay.lean
section

/-!
# Uniqueness of the residue reader on ordinary binary choices

An ordinary branch consumes exactly one bit; arithmetic and memory probes
consume none. Two terminating paths whose flattened tapes extend to the same
word consequently agree in every event, register and memory write.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ} {S : Type*}

/-- A native instruction does not call a private machine with a separate choice tape. -/
def ordinary (i : TeamRAM.Instr w S) : Bool :=
  match i with
  | .call .. => false
  | _ => true

private theorem guess_agrees (i : TeamRAM.Instr w S) (h : ordinary i = true)
    {bs cs rest rest' : List Bool} {old : List (Word w)} {v v' : S × TeamRAM.Sign}
    (hb : i.advance bs old = some v) (hc : i.advance cs old = some v')
    (ht : bs ++ rest = cs ++ rest') : bs = cs := by
  cases i with
  | accept | reject => contradiction
  | call => contradiction
  | localStep | load | store =>
    cases bs <;> cases cs <;> first | rfl | contradiction
  | choose f =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        cases bs <;> cases cs <;> first | contradiction | simpa using (List.cons.inj ht).1

/-- Native execution without private calls has at most one terminating trace
compatible with a given extended stream of binary guesses. -/
theorem native_unique {P : S → TeamRAM.Instr w S} (ordinaryTable : ∀ s, ordinary (P s) = true)
    {s m es t mt} (a : NativePrefix P s m es t mt) (endA : P t = .accept)
    {fs z mz} (b : NativePrefix P s m fs z mz) (endB : P z = .accept)
    {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons ha _ _ => simp [endA,TeamRAM.Instr.action] at ha
  | @cons s m act bits next sign rs t mt ha hs _ ih =>
    cases b with
    | nil => simp [endB,TeamRAM.Instr.action] at ha
    | @cons _ _ act' bits' next' sign' rs' _ _ ha' hs' run' =>
      have he := Option.some.inj (ha.symm.trans ha')
      subst act'
      simp only [List.flatMap_cons, List.append_assoc] at shared
      obtain rfl := guess_agrees (P s) (ordinaryTable s) hs hs' shared
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))
      obtain ⟨rfl,rfl,rfl⟩ := ih endA run' endB (List.append_cancel_left shared)
      exact ⟨rfl,rfl,rfl⟩

/-- An execution of a whole structured program ends at the last native PC
with the very same post-state. -/
theorem at_last {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) :
    NativePrefix (c.program.fetch pub macros) ⟨0,s⟩ m es ⟨Fin.last c.slots,t⟩ mt := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have h := r.nativePrefix c.row lab hc
  rw [show fetch c.row pub macros = c.program.fetch pub macros by funext q; exact fetch_row c pub macros q] at h
  simpa only [show lab 0 = 0 by ext; simp [lab], show lab c.slots = Fin.last c.slots by ext; simp [lab]] using h

/-- For an all-ordinary opcode table, structured returns on compatible guess
streams agree, including final registers. -/
theorem unique_returns {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (h : ∀ pc, c.program.tag pc = .native)
    {s m es t mt} (a : Runs pub macros c s m es t mt)
    {fs z mz} (b : Runs pub macros c s m fs z mz) {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  have ordinaryTable (q) : ordinary (c.program.fetch pub macros q) = true := by
    simp only [TeamOpcode.Program.fetch,h]
    split
    · cases ((c.program.base.code q.pc).resize w).runLogged pub q.logged <;> simp [TeamOpcode.nativeAction,ordinary]
      rename_i result
      cases result <;> rfl
    · rfl
  obtain ⟨he, hs, hm⟩ := native_unique ordinaryTable (at_last a) (c.fetch_finish pub macros t)
    (at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMCount.lean
section

/-! # Exact native path multiplicity of the advised residue-entry circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (s : Bank w) (m : Memory w)
variable (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
variable (hx : queryLoaded m base x) (ha : hasAdvice m base advice c)

include hf hs hx ha in
private theorem eval_cover {es t mt} (r : Runs pub macros evaluate s m es t mt) :
    ∃ y : Fin v → Bool, TraceOK es (List.ofFn y) (6*v+14*k+11) ∧
      t 42 = wordBit w (c.eval (Sum.elim x y)) ∧ t 38 = 1 := by
  let read := es.flatMap TeamRAM.Event.choices
  let stream := read ++ List.replicate v false
  have hlen : v ≤ stream.length := by simp [stream]
  let y (i : Fin v) := stream[i.val]'(i.isLt.trans_le hlen)
  have cut : List.ofFn y = stream.take v := by
    apply List.ext_getElem (by simp [hlen])
    intro i _ _
    simp [y]
  obtain ⟨z,mz,⟨fs,rr,tr⟩,hbit,hone⟩ :=
    evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have ht : es.flatMap TeamRAM.Event.choices ++ List.replicate v false =
      fs.flatMap TeamRAM.Event.choices ++ stream.drop v := by
    rw [tr.2.1,cut,List.take_append_drop]
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := evaluate) (by decide) r rr ht
  exact ⟨y,tr,hbit,hone⟩

include hf hs hx ha in
/-- Every native accepting trace comes from one accepting verifier witness;
its signed weight is positive and its exact tick count is independent of the
witness. The result covers every native tape, including malformed blocks. -/
theorem reader_complete {tape es} (ok : TeamRAM.execute (machine.fetch pub macros)
    ⟨0,s⟩ m tape = some es) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧ TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨⟨z,mz,run⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp ok
  change Runs pub macros (.seq evaluate (.ifEq 42 38 .nop .reject)) s m es z mz at run
  cases run with
  | atom h => contradiction
  | @seq _ _ _ _ ds t mt fs _ _ ev guard =>
    obtain ⟨y,tr,hbit,hone⟩ := eval_cover pub macros base advice c x s m hf hs hx ha ev
    have equal : t 42 = t 38 := by
      by_contra hn
      cases guard with
      | atom h => contradiction
      | ifEq branch =>
        rw [ite_eq_right hn] at branch
        cases branch with
        | atom h => contradiction
    have bit : c.eval (Sum.elim x y) = true := by
      cases he : c.eval (Sum.elim x y) with
      | true => rfl
      | false =>
        have bound := hf.1.trans_lt ((Nat.le_add_right advice _).trans_lt hf.2)
        change base + 2 + u + v + k < 2^w at bound
        have hh : 1 < 2^w := by omega
        rw [hbit,hone,he] at equal
        have h₀ : (wordBit w false).val = 0 := wordBit_val hh false
        have h₁ : (1 : Word w).val = 1 := word_val w 1 hh
        exact False.elim (by rw [equal,h₁] at h₀; contradiction)
    have good : Runs pub macros (.ifEq 42 38 .nop .reject) t mt [tick w,tick w] t mt :=
      .ifEq (by rw [ite_eq_left equal]; exact Runs.localStep mt rfl rfl)
    obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) guard
    have endTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
    exact ⟨y,bit,by simpa [ticks,Nat.add_assoc] using tr.append endTrace⟩

/-- The actual accepting event lists, including every shared load, store
and private binary guess. -/
def Paths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- The accepted native event traces are in bijection with the accepting
Boolean witnesses, even when different branch choices coincide later. -/
noncomputable def witnessEquiv : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} ≃ Paths pub macros s m := by
  classical
  let path (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) :=
    reader_accepts pub macros base advice c x y.val s m hf hs hx ha y.property
  let f (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) : Paths pub macros s m :=
    ⟨(path y).choose,(path y).choose_spec.1⟩
  have ht (y) : TraceOK (f y).val (List.ofFn y.val) (ticks k v) := (path y).choose_spec.2
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have hb := (ht a).2.1.symm.trans ((congrArg (fun z : Paths pub macros s m =>
      z.val.flatMap TeamRAM.Event.choices) h).trans (ht b).2.1)
    exact Subtype.ext (List.ofFn_injective hb)
  · intro p
    obtain ⟨y,hy,tr⟩ := reader_complete pub macros base advice c x s m hf hs hx ha p.property
    let a : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} := ⟨y,hy⟩
    refine ⟨a,Subtype.ext ?_⟩
    obtain ⟨⟨z,mz,h₁⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp (f a).property
    obtain ⟨⟨z',mz',h₂⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp p.property
    exact (unique_returns (c := reader) (by decide) h₁ h₂ (tail := []) (tail' := [])
      (by rw [(ht a).2.1,tr.2.1])).1

include hf hs hx ha in
/-- The number of native positive-weight accepting paths is the integer sum
of the bit verifier over its Boolean witnesses. -/
theorem native_count :
    (Nat.card (Paths pub macros s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  classical
  let e := witnessEquiv pub macros base advice c x s m hf hs hx ha
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Finset.sum_boole,
    ← Fintype.card_subtype]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMInputs.lean
section

/-! # Loading the residue reader from actual words and splitting its numbered inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} {σ τ : Type*}

private def renameRef (f : σ → τ) (a : Ref Bool σ k) : Ref Bool τ k := a.subst (Sum.inl ∘ f) id

private def renameGate (f : σ → τ) : Gate σ k → Gate τ k
  | .and a b => .and (renameRef f a) (renameRef f b)
  | .not a => .not (renameRef f a)

private def renameProgram (f : σ → τ) : {k : ℕ} → Program σ k → Program τ k
  | _, .nil => .nil
  | _, .snoc p g => .snoc (renameProgram f p) (renameGate f g)

private theorem rename_read (f : σ → τ) (x : τ → Bool) (g : Fin k → Bool) (a : Ref Bool σ k) :
    (renameRef f a).read id x g = a.read id (x ∘ f) g := by cases a <;> rfl

private theorem rename_run (f : σ → τ) (x : τ → Bool) (p : Program σ k) :
    (renameProgram f p).run x = p.run (x ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p g ih =>
    cases g <;> simp [renameProgram, renameGate, BooleanTranscript.Program.run, BooleanTranscript.Gate.eval, ih, rename_read]

/-- Relabel arbitrary input pins without changing any shared gate. -/
def relabelCircuit (f : σ → τ) (c : Circuit σ k) : Circuit τ k :=
  ⟨renameProgram f c.program, renameRef f c.output⟩

/-- Evaluating a relabeled DAG pulls the Boolean assignment back along its pin map. -/
theorem relabelCircuit_eval (f : σ → τ) (c : Circuit σ k) (z : τ → Bool) :
    (relabelCircuit f c).eval z = c.eval (z ∘ f) := by
  simp only [relabelCircuit, BooleanTranscript.Circuit.eval, rename_run, rename_read]

/-- Split the numbered Boolean circuit's input tape into query and guess
words. Every operation, shared-gate address and output bit is preserved. -/
def separateInputs (c : Circuit (Fin (u+v)) k) : Circuit (Fin u ⊕ Fin v) k :=
  relabelCircuit finSumFinEquiv.symm c

/-- Tape concatenation in the numbered circuit is exactly the sum-type input
assignment used by the fixed RAM. -/
theorem separateInputs_eval (c : Circuit (Fin (u+v)) k) (x : Fin u → Bool) (y : Fin v → Bool) :
    (separateInputs c).eval (Sum.elim x y) = c.eval (Fin.append x y) := by
  rw [separateInputs, relabelCircuit_eval]
  have h : Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp
  rw [h]

/-- Install a word array in a consecutive interval of existing memory. -/
def install (m : Memory w) (start : ℕ) (data : List (Word w)) (j : ℕ) : Word w :=
  if h : start ≤ j ∧ j-start < data.length then data[j-start] else m j

private theorem install_get (m : Memory w) (a : ℕ) (data : List (Word w)) (i : Fin data.length) :
    install m a data (a+i.val) = data[i.val] := by simp [install]

private theorem install_before (m : Memory w) (a : ℕ) (data : List (Word w)) (j : ℕ) (h : j < a) :
    install m a data j = m j := by simp [install, Nat.not_le.mpr h]

/-- Initial valuation words contain false, true and the query bits. -/
def queryData (w : ℕ) (x : Fin u → Bool) : List (Word w) :=
  wordBit w false :: wordBit w true :: List.ofFn (wordBit w ∘ x)

/-- Lay down the query and gate advice, preserving all other memory. -/
def initialMemory (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) : Memory w :=
  install (install m base (queryData w x)) advice (adviceData (List.ofFn (rows base c.program)))

/-- The RAM operand bank is initialized from the six explicit scalar words. -/
def initialBank (s : Bank w) (d : Frame) : Bank w :=
  fun j => if j = 32 then word w d.gates else if j = 33 then word w d.guesses
    else if j = 34 then word w d.advice else if j = 35 then word w d.base
    else if j = 36 then word w d.output else if j = 37 then word w d.query else s j

/-- The concrete operand installation satisfies the reader's full frame contract. -/
theorem initialBank_loaded (s : Bank w) (d : Frame) : d.loaded (initialBank s d) := by
  simp [initialBank, Frame.loaded]

/-- Every serialized gate word is present in the advised memory. -/
theorem initialMemory_advice (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) : hasAdvice (initialMemory m base advice c x) base advice c :=
  fun i => install_get _ _ _ i

/-- The constant and query words preceding the advice are preserved. -/
theorem initialMemory_query (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (h : base+2+u ≤ advice) : queryLoaded (initialMemory m base advice c x) base x := by
  constructor
  · intro b
    have hb : base+b.toNat < advice := by cases b <;> simp <;> omega
    rw [initialMemory, install_before _ _ _ _ hb]
    have hi : b.toNat < (queryData w x).length := by cases b <;> simp [queryData]
    rw [install_get _ _ _ ⟨b.toNat,hi⟩]
    cases b <;> rfl
  · intro i
    have hj : base+2+i.val < advice := by omega
    rw [initialMemory, install_before _ _ _ _ hj, Nat.add_assoc]
    have hi : 2+i.val < (queryData w x).length := by simp [queryData]; omega
    rw [install_get _ _ _ ⟨2+i.val,hi⟩]
    simp [queryData, Nat.add_comm 2]

/-- A real compiled, numbered verifier in concrete RAM memory has exactly the
integer Boolean witness count. Every scratch register and unrelated initial
memory word may be arbitrary. -/
theorem numbered_count (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (u+v)) k) (x : Fin u → Bool) (s : Bank w) (m : Memory w)
    (hfit : gateBase base u v + k ≤ advice ∧ advice + 3*k < 2^w) :
    (Nat.card (Paths pub macros (initialBank s (frame base advice (separateInputs c)))
      (initialMemory m base advice (separateInputs c) x)) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Fin.append x y) then (1 : ℤ) else 0 := by
  rw [native_count pub macros base advice (separateInputs c) x _ _ hfit (initialBank_loaded ..)
    (initialMemory_query m base advice (separateInputs c) x (by unfold gateBase at hfit; omega))
    (initialMemory_advice m base advice (separateInputs c) x)]
  simp [separateInputs_eval]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMTyped.lean
section

/-!
# Separate public query and private guess tapes for a named residue verifier

The gate record compiler absorbs the input numbering into the advice. Public
query pins and private guess pins occupy their own contiguous banks even
when the joint circuit's original numbering interleaves them.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {Q G : Type*} [Fintype Q] [Fintype G] {w k : ℕ}

/-- The original joint numbering, followed by independent ordinal numbering of each input bank. -/
noncomputable def splitNumbering (Q G : Type*) [Fintype Q] [Fintype G] :
    Fin (Fintype.card (Q ⊕ G)) ≃ Fin (Fintype.card Q) ⊕ Fin (Fintype.card G) :=
  (Fintype.equivFin (Q ⊕ G)).symm.trans ((Fintype.equivFin Q).sumCongr (Fintype.equivFin G))

/-- Gate records specialized to the query and guess memory banks of the native machine. -/
noncomputable def typedCircuit (Q G : Type*) [Fintype Q] [Fintype G]
    (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) :
    Circuit (Fin (Fintype.card Q) ⊕ Fin (Fintype.card G)) k :=
  relabelCircuit (splitNumbering Q G) c

/-- Independent pin numberings compute the original verifier on the original named pins. -/
theorem typedCircuit_eval (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k)
    (x : Q → Bool) (y : G → Bool) :
    (typedCircuit Q G c).eval (Sum.elim (x ∘ (Fintype.equivFin Q).symm) (y ∘ (Fintype.equivFin G).symm)) =
      c.eval ((Sum.elim x y) ∘ (Fintype.equivFin (Q ⊕ G)).symm) := by
  rw [typedCircuit, relabelCircuit_eval]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (Q ⊕ G)).surjective i
  cases j <;> simp [splitNumbering, Function.comp_def]

/-- Native event paths with the loaded query and three-word gate advice. -/
noncomputable def typedPaths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (s : Bank w) (m : Memory w) :=
  let C := typedCircuit Q G c
  Paths pub macros (initialBank s (frame base advice C))
    (initialMemory m base advice C (x ∘ (Fintype.equivFin Q).symm))

/-- Native paths count the accepting assignments to the original private
input bits; no permutation of their names changes the multiplicity. -/
theorem typed_count (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (s : Bank w) (m : Memory w)
    (hfit : gateBase base (Fintype.card Q) (Fintype.card G) + k ≤ advice ∧ advice + 3*k < 2^w) :
    (Nat.card (typedPaths pub macros base advice c x s m) : ℤ) =
      ∑ y : G → Bool, if c.eval (Sum.elim x y ∘ (Fintype.equivFin (Q ⊕ G)).symm) then (1 : ℤ) else 0 := by
  classical
  let C := typedCircuit Q G c
  let x' := x ∘ (Fintype.equivFin Q).symm
  rw [typedPaths, native_count pub macros base advice C x' _ _ hfit (initialBank_loaded ..)
    (initialMemory_query m base advice C x' (by unfold gateBase at hfit; omega))
    (initialMemory_advice m base advice C x')]
  let e := (Fintype.equivFin G).arrowCongr (Equiv.refl Bool)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [C, x', show e y = y ∘ (Fintype.equivFin G).symm from rfl, typedCircuit_eval]

/-- Once gate, input and word widths are polynomial in the parameter, the
complete reader cost (including serialization of all advice words as bits)
is polynomial with a fixed quadratic bound in their common majorant. -/
theorem polynomial_budget {k v w B : ℕ} (hg : k ≤ B) (hv : v ≤ B) (hw : w ≤ B) :
    ticks k v + adviceWords k * w ≤ 40*(B+1)^2 := by
  unfold ticks adviceWords
  have h₀ := Nat.mul_le_mul (show 3*k+6 ≤ 3*B+6 by omega) hw
  nlinarith

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPinsReplay.lean
section

/-!
# Exact multiplicity of a fixed-length pin guess

The original native fetch semantics determines the full chronological trace from a stream
of guesses. Padding a returned stream is used only in this proof, to show that prescribed
fixed-length executions exhaust every possible successful return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w k : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {s : Bank w} {m : Memory w}

/-- One possible return of the preparation code, recording the whole trace and both
the actual final register bank and the actual final memory. -/
def Return (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros preparePins s m z.1 z.2.1 z.2.2}

/-- Two returns of pin preparation on compatible complete guess streams coincide, including
all accesses, words and the final bank. -/
theorem return_eq_of_stream {a b : Return pub macros s m} {u v : List Bool}
    (h : a.val.1.flatMap TeamRAM.Event.choices ++ u = b.val.1.flatMap TeamRAM.Event.choices ++ v) :
    a = b := by
  obtain ⟨he,hr,hm⟩ := DiagonalResidueRAM.unique_returns (c := preparePins)
    (by decide) a.property b.property h
  exact Subtype.ext (Prod.ext he (Prod.ext hr hm))

/-- Every return of the actual native pin preparation is represented by the fixed
number of guessed bits, provided one returning execution has been constructed for
each of these bit assignments. Its effects and trace are uniquely determined. -/
noncomputable def returnEquiv (run : (Fin k → Bool) → Return pub macros s m)
    (bits : ∀ b, (run b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b) :
    (Fin k → Bool) ≃ Return pub macros s m := Equiv.ofBijective run (by
  constructor
  · intro a b he
    exact List.ofFn_injective ((bits a).symm.trans (he ▸ bits b))
  · intro z
    let stream := z.val.1.flatMap TeamRAM.Event.choices ++ List.replicate k false
    have hk : k ≤ stream.length := by simp [stream]
    let b (i : Fin k) := stream[i.val]'(i.isLt.trans_le hk)
    have cut : List.ofFn b = stream.take k := by
      apply List.ext_getElem (by simp [hk])
      intro i _ _
      simp [b]
    have shared : (run b).val.1.flatMap TeamRAM.Event.choices ++ stream.drop k =
        z.val.1.flatMap TeamRAM.Event.choices ++ List.replicate k false := by
      rw [bits, cut, List.take_append_drop]
    exact ⟨b, return_eq_of_stream shared⟩)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPinsComplete.lean
section

/-!
# The exact fixed-length index guess in the native evaluator

Every return is counted once by its prescribed index assignment. The statement includes
zero-width indices, the other teams, the physical memory effect and the uniform runtime.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Number of real private guesses made by this team. -/
def Layout.guessWidth (L : Layout) := if L.team = 0 then L.width else 0

/-- Extend the true fixed-length assignment by zero on the unused pin positions. -/
def extendGuess {k : ℕ} (b : Fin k → Bool) (x : ℕ) : Bool := if h : x < k then b ⟨x,h⟩ else false

/-- Section 11's substituted-index choices are in bijection with all returns of the
physical native fragment. Each return has positive sign, uses precisely its bit string,
fits the stated clock, and produces the specified copy of the live and substituted pins. -/
theorem preparePins_exact {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ E : (Fin L.guessWidth → Bool) ≃ Return pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost (E b).val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
      (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count := by
  have complete (b : Fin L.guessWidth → Bool) : ∃ z : Return pub macros s m,
      z.val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost z.val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ z.val.1, e.sign = .plus) ∧ Ready L L.count z.val.2.1 ∧
      z.val.2.2 = preparedMemory L (extendGuess b) m L.count := by
    obtain ⟨es,t,r,ct,bits,hr⟩ := preparePins_run L pub macros m s (extendGuess b) frame hframe
      ht hs hc hwidth fits
    refine ⟨⟨⟨es,t,_⟩,r⟩, ?_, ct, preparePins_positive r, hr, rfl⟩
    change es.flatMap TeamRAM.Event.choices = _
    rw [bits]
    apply congrArg List.ofFn
    funext i
    exact dite_eq_left i.isLt
  choose run effects using complete
  exact ⟨returnEquiv run (fun b => (effects b).1), effects⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionBit.lean
section

/-! # Actual word reads and writes for each transmission bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Addressed update at the current offset within a destination interval. -/
def write (s : Bank w) (m : Memory w) (dest : Reg) (bit : Word w) : Memory w :=
  Function.update m (s dest + s 16).val bit

/-- One returning bit handler preserves all the per-range directory and loop registers. -/
def sameRange (s t : Bank w) : Prop := ∀ i : Reg, i.val ≤ 16 → t i = s i

/-- Chronological trace costs add under sequential composition. -/
theorem cost_append (es fs : List (TeamRAM.Event w)) :
    traceCost (es ++ fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..

/-- The local shared branch makes exactly one binary choice, and its two stores use the
same chosen word. This also handles coinciding destination addresses. -/
theorem localShared_runs (s : Bank w) (m : Memory w) (b : Bool) :
    let v := if b then s 1 else s 2
    ∃ es t, Runs pub macros localShared s m es t (write s (write s m 13 v) 14 v) ∧
      traceCost es = 6 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ sameRange s t := by
  let z := effect b s m localShared
  have run := effect_runs pub macros b s m localShared (by decide)
  refine ⟨z.trace, z.bank, ?_, ?_, ?_, ?_⟩
  · cases b <;> simpa [z, localShared, writeBit, write, Code.block, effect, BinaryOp.eval,
      Function.update] using run
  · cases b <;> rfl
  · cases b <;> rfl
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    cases b <;> simp [z, localShared, writeBit, Code.block, effect, h17, h19]

/-- A local delivery copies the real source bit at the current offset, and consumes no
private choices. -/
theorem localData_runs (s : Bank w) (m : Memory w) :
    ∃ es t, Runs pub macros localData s m es t (write s m 14 (m (s 12 + s 16).val)) ∧
      traceCost es = 4 ∧ es.flatMap TeamRAM.Event.choices = [] ∧ sameRange s t := by
  let z := effect false s m localData
  have run := effect_runs pub macros false s m localData (by decide)
  refine ⟨z.trace, z.bank, ?_, rfl, rfl, ?_⟩
  · simpa [z, localData, sourceBit, writeBit, write, Code.block, effect, BinaryOp.eval,
      Function.update] using run
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    simp [z, localData, sourceBit, writeBit, effect, h17, h19]

/-- Extract the native address computed by the read-only endpoint code. -/
def endpointNat (peer : Reg) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : ℕ :=
  (endpoint peer).evalNat (readings pub) (readings m) (readings s) 48

/-- The recipient loads the actual physical word at the endpoint address and copies it
to the offset inside its own destination. -/
theorem receive_runs (peer dest : Reg) (hd : dest.val ≤ 16) (s : Bank w) (m : Memory w)
    (safe : (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros (receive peer dest) s m es t
        (write s m dest (m (endpointNat peer pub s m))) ∧
      traceCost es ≤ (endpoint peer).slots + 3 ∧ sameRange s t := by
  obtain ⟨es,a,ra,cost,values⟩ := (endpoint peer).runReadOnly pub macros m s safe
  have low : sameRange s a := by
    intro i hi
    apply Fin.ext
    exact (congrFun values i).trans ((endpoint peer).evalNat_protected _ _ _
      (lo := 30) (by rfl) i (by omega))
  have at48 : (a 48).val = endpointNat peer pub s m := congrFun values 48
  let tail : Code := .seq (.load 19 48) (writeBit dest)
  let z := effect false a m tail
  have rr := effect_runs pub macros false a m tail (by
    simp only [tail, writeBit, DiagonalResidueRAM.straight, Bool.true_and]; rfl)
  have hm : z.mem = write s m dest (m (endpointNat peer pub s m)) := by
    have hdest : dest ≠ 19 := by intro he; subst dest; omega
    simp only [z, tail, writeBit, effect, Function.update, BinaryOp.eval, write]
    simp [hdest, at48, low dest hd, low 16 (by decide)]
  refine ⟨es ++ z.trace,z.bank,hm ▸ Runs.seq ra rr,?_,?_⟩
  · rw [cost_append]
    exact Nat.add_le_add_right cost 3
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    simpa [z, tail, writeBit, effect, h17, h19] using low i hi

/-- A remote data origin can return exactly when the link bit equals the word at the
actual source address. No write is made by the sender. -/
theorem send_runs_iff (s : Bank w) (m : Memory w)
    (safe : (endpoint 10).safeReadOnly w (readings pub) (readings m) (readings s)) :
    (∃ es t, Runs pub macros send s m es t m) ↔
      m (s 12 + s 16).val = m (endpointNat 10 pub s m) := by
  obtain ⟨es,a,ra,_,values⟩ := (endpoint 10).runReadOnly pub macros m s safe
  have low : sameRange s a := by
    intro i hi
    apply Fin.ext
    exact (congrFun values i).trans ((endpoint 10).evalNat_protected _ _ _
      (lo := 30) (by decide) i (by omega))
  have at48 : (a 48).val = endpointNat 10 pub s m := congrFun values 48
  let l := Function.update a 20 (m (a 48).val)
  let f := effect false l m sourceBit
  have r₁ := Runs.load pub macros 20 48 a m
  have r₂ := effect_runs pub macros false l m sourceBit (by decide)
  have v₁ : f.bank 19 = m (s 12 + s 16).val := by
    simp [f,l,sourceBit,effect,BinaryOp.eval, low 12 (by decide),low 16 (by decide)]
  have v₂ : f.bank 20 = m (endpointNat 10 pub s m) := by simp [f,l,sourceBit,effect,at48]
  constructor
  · rintro ⟨_,_,h⟩
    suffices weak : ∀ {es t mt}, Runs pub macros send s m es t mt →
        m (s 12+s 16).val = m (endpointNat 10 pub s m) from weak h
    intro es t mt h
    change Runs _ _ (.seq (endpoint 10) (.seq (.load 20 48)
      (.seq sourceBit (.ifEq 19 20 .nop .reject)))) _ _ _ _ _ at h
    cases h with
    | atom hc => cases hc
    | seq raddr tail =>
      obtain ⟨_, rfl, rfl⟩ := ra.unique_of_deterministic (by decide) raddr
      cases tail with
      | atom hc => cases hc
      | seq rload tail =>
        obtain ⟨_, he, hm⟩ := r₁.unique_of_deterministic (by decide) rload
        rw [← he, ← hm] at tail
        change Runs _ _ (.seq sourceBit (.ifEq 19 20 .nop .reject)) l m _ _ _ at tail
        cases tail with
        | atom hc => cases hc
        | seq rsrc chk =>
          obtain ⟨_, hbank, hmem⟩ := r₂.unique_of_deterministic (by decide) rsrc
          rw [← hbank, ← hmem] at chk
          by_contra hd
          have hn : f.bank 19 ≠ f.bank 20 := by simpa only [v₁,v₂] using hd
          cases chk with
          | atom hc => cases hc
          | ifEq hr =>
            change Runs _ _ (if f.bank 19 = f.bank 20 then .nop else .reject) _ _ _ _ _ at hr
            rw [ite_eq_right hn] at hr
            cases hr with | atom hc => cases hc
  · intro h
    have same : f.bank 19 = f.bank 20 := v₁.trans (h.trans v₂.symm)
    have chk : Runs pub macros (.ifEq 19 20 .nop .reject) f.bank f.mem
        [tick w,tick w] f.bank f.mem :=
      .ifEq (by rw [ite_eq_left same]; exact Runs.localStep _ rfl rfl)
    exact ⟨_,_,Runs.seq ra (.seq r₁ (.seq r₂ chk))⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionStraight.lean
section

/-! # Cost and register invariants for straight transmission paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A bounded single-bit fragment may branch and probe shared words, but has no loops
and no private burst. -/
def Code.unitCostPath : Code → Bool
  | .whileLt .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.unitCostPath && b.unitCostPath
  | _ => true

/-- The fixed opcode slot count bounds the charged ticks of every successful loop-free,
burst-free path. -/
theorem Runs.cost_le_slots {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.unitCostPath = true) :
    traceCost es ≤ c.slots := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.unitCostPath] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih ih' =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    rw [Transmission.cost_append,Code.slots]
    exact Nat.add_le_add (ih h) (ih' j)
  | ifEq hr ih | ifLt hr ih | choose _ hr ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    have e := ih (by split <;> assumption)
    change 1 + _ ≤ 1 + _ + _
    unfold traceCost at e
    split at e <;> omega
  | whileDone | whileStep => contradiction

/-- Syntactic protection of the low registers, also allowing stores and binary choices. -/
def Code.preservesRange : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (16 < d.val)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b | .choose a b => a.preservesRange && b.preservesRange
  | .whileLt _ _ a => a.preservesRange
  | .call .. => false
  | _ => true

/-- A path whose only destinations are scratch registers preserves the range state,
including on a path with arbitrary loads, stores and private guesses. -/
theorem Runs.sameRange {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.preservesRange = true) :
    Transmission.sameRange s t := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.preservesRange] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha hb
      split at ha <;> rename_i he
      · simp [TeamRAM.Instr.action] at ha
      · simp [TeamRAM.Instr.action] at ha; subst a
        cases bits <;> simp [he,TeamRAM.Instr.advance,TeamRAM.previous] at hb
        rw [← hb.1]
        intro i hi
        exact Function.update_of_ne (by have hh : 16 < d.val := of_decide_eq_true hc; intro e; subst i; omega) ..
    all_goals simp [Code.atom,TeamRAM.Instr.action] at ha
    all_goals subst a
    all_goals cases bits <;> simp [Code.atom,TeamRAM.Instr.advance,TeamRAM.previous] at hb
    all_goals try (rw [← hb.1]; exact fun _ _ => rfl)
    all_goals rw [← hb.1]; intro i hi
    all_goals exact Function.update_of_ne (by have hh := of_decide_eq_true hc; intro e; subst i; omega) ..
  | seq _ _ ih jh =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact fun i hi => (jh j i hi).trans (ih h i hi)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact ih (by split <;> assumption)
  | whileDone => exact fun _ _ => rfl
  | whileStep _ _ _ ih jh => exact fun i hi => (jh hc i hi).trans (ih hc i hi)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionCost.lean
section

/-! # Sparse iteration cost for the physical interval directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Charge each successful iteration separately. In the public directory an unrelated
range has constant cost, even if its width is large. -/
theorem loop_runs {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (cursor bound : Reg) (body : Code) (hi : ℕ) (cost : ℕ → ℕ) (Inv : ℕ → Bank w → Memory w → Prop)
    (fields : ∀ i s m, Inv i s m → (s cursor).val = i ∧ (s bound).val = hi)
    (step : ∀ i < hi, ∀ s m, Inv i s m → ∃ es t mt, Runs pub macros body s m es t mt ∧
      Inv (i+1) t mt ∧ traceCost es ≤ cost i)
    (i : ℕ) (start : i ≤ hi) (s : Bank w) (m : Memory w) (init : Inv i s m) :
    ∃ es t mt, Runs pub macros (.whileLt cursor bound body) s m es t mt ∧
      Inv hi t mt ∧ traceCost es ≤ (∑ j ∈ Finset.Ico i hi, (cost j+1)) + 1 := by
  obtain ⟨hx,hy⟩ := fields i s m init
  by_cases he : i = hi
  · rw [he] at init ⊢
    exact ⟨_,s,m,.whileDone (show ¬ (s cursor).val < (s bound).val by omega),init,by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]⟩
  · have hlt : i < hi := by omega
    obtain ⟨es,t,mt,r,inv,hc⟩ := step i hlt s m init
    obtain ⟨fs,z,mz,rest,last,hc'⟩ := loop_runs cursor bound body hi cost Inv fields step (i+1) hlt t mt inv
    refine ⟨_,z,mz,.whileStep (show (s cursor).val < (s bound).val by omega) r rest,last,?_⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [cost_append, Finset.sum_eq_sum_Ico_succ_bot hlt]
    omega
termination_by hi-i

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.RAMTapeAddressLogValues
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import OAI.Computability.VPVNP.StructuredStackClock
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.Computability.VPVNP.QueryProgram
import OAI.Computability.VPVNP.RAMTapeISASemantics
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Positivity
import OAI.Computability.VPVNP.RAMTapeCeilLogCost
import OAI.Computability.VPVNP.LinearNormalizationTower
import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.Finite
import OAI.Computability.VPVNP.RAMValidatorSuccessor
import OAI.Computability.VPVNP.RAMSortBlockSlices
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.NatAntidiagonal

-- OAI/Computability/VPVNP/RAMTapeAddressLogLoad.lean
section

/-!
# Private log lookup on a fixed finite bit-stack machine

The scan compares each full address against the query, starting at the newest
write. The first hit supplies the output. Exhaustion supplies a width-matched
zero. Rewinding the consumed prefixes restores every occupied entry.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Split after the first matching entry, or after the entire log on a miss. -/
def scanSplit (a : Word w) : WriteLog w → WriteLog w × WriteLog w
  | [] => ([], [])
  | (k, v) :: tail =>
    if a = k then ([(k, v)], tail)
    else let cut := scanSplit a tail; ((k, v) :: cut.1, cut.2)

theorem scanSplit_append (a : Word w) (log : WriteLog w) :
    (scanSplit a log).1 ++ (scanSplit a log).2 = log := by
  induction log with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨k, v⟩ := e
    by_cases h : a = k <;> simp [scanSplit, h, ih]

/-- Cost up to the rewind of the key stream. An unsuccessful final empty
test includes making the zero result and restoring the query. -/
def seekCost (a : Word w) : WriteLog w → ℕ
  | [] => 5 * w + 3
  | (k, _) :: tail => if a = k then 9 * w + 4 else 8 * w + 4 + seekCost a tail

private def start (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  {s with
    q := wordBits a, ks := keys log, vs := values log, marks := List.replicate log.length true,
    sq := [], so := []}

private def finish (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  let cut := scanSplit a log
  {s with
    q := wordBits a, ks := keys cut.2, vs := values cut.2, marks := List.replicate cut.2.length true,
    sq := [], so := (wordBits (WriteLog.memory log a)).reverse,
    sk := (keys cut.1).reverse ++ s.sk, sv := (values cut.1).reverse ++ s.sv,
    sm := List.replicate cut.1.length true ++ s.sm}

private theorem bit_comparison (a k : Word w) :
    (wordBits a == wordBits k) = decide (a = k) := by
  by_cases h : a = k
  · simp [h]
  · have hn : wordBits a ≠ wordBits k := fun eq => h ((RAMSerialization.wordBits w).injective
      (List.ofFn_injective eq))
    simp [h, hn]

private theorem zero_bits : wordBits (0 : Word w) = List.replicate w false := by
  rw [wordBits, ← List.ofFn_const]
  exact congrArg List.ofFn (funext RAMSerialization.wordBits_zero)

private def advanced (s : Bank) (k v : Word w) : Bank :=
  {s with sk := (wordBits k).reverse ++ s.sk, sv := (wordBits v).reverse ++ s.sv, sm := true :: s.sm}

private def afterEntry (a k v : Word w) (tail : WriteLog w) (s : Bank) : Bank :=
  {start a tail (advanced s k v) with so := if a = k then (wordBits v).reverse else []}

/-- One occupancy pop and push, one width-driven comparison, and one value scan. -/
private theorem entryRun (a k v : Word w) (tail : WriteLog w) (s : Bank) :
    StackRuns loadCode (if a = k then 9 * w + 4 else 8 * w + 4)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks := by
  let st : Bank := {start a tail s with sm := true :: s.sm, vs := wordBits v ++ values tail}
  have key := keyRuns true (wordBits a) (wordBits k) (keys tail) st (by simp)
  simp only [length_wordBits, Bool.true_and, bit_comparison, st, start, List.append_nil] at key
  let mid : Bank := {st with q := [], ks := keys tail, sk := (wordBits k).reverse ++ s.sk}
  have val := valueRuns (decide (a = k)) (wordBits a).reverse (wordBits v) (values tail) mid (by simp)
  simp only [List.length_reverse, length_wordBits, List.reverse_reverse, mid, st, start, List.append_nil,
    decide_eq_true_eq] at val
  have pair := key.trans val
  have full : StackRuns loadCode ((4 * w + 1 + ((if a = k then 5 else 4) * w + 1)) + 1 + 1)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks :=
    .cons (stepPop _ (show loadCode .record = _ from rfl))
      (.cons (stepPush _ (show loadCode .saveMark = _ from rfl)) pair)
  convert full using 1
  split <;> omega

private theorem seekRun (a : Word w) (log : WriteLog w) (s : Bank) :
    StackRuns loadCode (seekCost a log) .record (start a log s).stacks
      (.rewind .keys) (finish a log s).stacks := by
  induction log generalizing s with
  | nil =>
    let st := start a [] s
    have z := zeroRuns (wordBits a) st
    simp only [st, start, length_wordBits, List.append_nil] at z
    let mid : Bank := {st with q := [], sq := (wordBits a).reverse, so := List.replicate w false}
    have restore := rewindRuns .query mid
    change StackRuns loadCode (2 * (wordBits a).reverse.length + 1) (.rewind .query) mid.stacks
      (.rewind .keys) ({mid with sq := [], q := (wordBits a).reverse.reverse ++ []} : Bank).stacks at restore
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, length_wordBits] at restore
    have run : StackRuns loadCode ((3 * w + 1 + (2 * w + 1)) + 1) .record st.stacks
        (.rewind .keys) ({mid with sq := [], q := wordBits a} : Bank).stacks :=
      .cons (stepPop _ (show loadCode .record = _ from rfl)) (z.trans restore)
    rw [show 3 * w + 1 + (2 * w + 1) + 1 = 5 * w + 3 by omega] at run
    simpa [st, mid, start, finish, scanSplit, keys, values, zero_bits, seekCost] using run
  | cons e tail ih =>
    obtain ⟨k,v⟩ := e
    have one := entryRun a k v tail s
    by_cases hit : a = k
    · simp only [hit, ↓reduceIte] at one
      simpa [hit, finish, scanSplit, seekCost, afterEntry, start, advanced, keys, values,
        WriteLog.memory_cons] using one
    · simp only [hit, ↓reduceIte, afterEntry] at one
      have run := one.trans (ih (advanced s k v))
      simp only [finish, scanSplit, hit, ↓reduceIte, WriteLog.memory_cons,
        Function.update_of_ne hit, keys, values, List.flatMap_cons, List.reverse_append,
        List.append_assoc, advanced, List.length_cons, List.replicate_succ', List.singleton_append,
        seekCost] at run ⊢
      exact run

/-- The load includes rewinding the visited keys, values, occupancy marks and output. -/
def loadCost (a : Word w) (log : WriteLog w) : ℕ :=
  let n := (scanSplit a log).1.length
  seekCost a log + (2 * (n * w + n * w + n + w) + 4)

private theorem length_keys (log : WriteLog w) : (keys log).length = log.length * w := by
  induction log with
  | nil => simp [keys]
  | cons e log ih => simp [keys, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

private theorem length_values (log : WriteLog w) : (values log).length = log.length * w := by
  induction log with
  | nil => simp [values]
  | cons e log ih => simp [values, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

/-- A lookup preserves the query and the full log, clears its work stacks,
and prepends the encoded result to the output port. -/
theorem load_run (a : Word w) (out : List Bool) (log : WriteLog w) :
    StackRuns loadCode (loadCost a log) .record (bank a out log).stacks
      .done (bank a (wordBits (WriteLog.memory log a) ++ out) log).stacks := by
  let s := bank a out log
  have seek := seekRun a log s
  have restore := restoreRuns (finish a log s)
  have hkeys := congrArg keys (scanSplit_append a log)
  have hvalues := congrArg values (scanSplit_append a log)
  have hlen := congrArg List.length (scanSplit_append a log)
  simp only [keys, List.flatMap_append] at hkeys
  simp only [values, List.flatMap_append] at hvalues
  simp only [List.length_append] at hlen
  have run := seek.trans restore
  simp only [s, bank, start, finish, loadCost, List.append_nil, List.length_reverse,
    List.length_replicate, length_wordBits, length_keys, length_values, List.reverse_reverse,
    List.reverse_replicate, ← List.replicate_add, hlen] at run ⊢
  simpa only [keys, values, hkeys, hvalues] using run

private theorem seekCost_le (a : Word w) (log : WriteLog w) :
    seekCost a log ≤ (9 * w + 4) * log.length + (5 * w + 3) := by
  induction log with
  | nil => simp [seekCost]
  | cons e log ih =>
    obtain ⟨k,v⟩ := e
    by_cases hit : a = k <;> simp [hit, seekCost, Nat.mul_succ] <;> omega

/-- The time bound is linear in the length of the encoded log. -/
theorem loadCost_le (a : Word w) (log : WriteLog w) :
    loadCost a log ≤ (13 * w + 6) * log.length + (7 * w + 7) := by
  have hs := seekCost_le a log
  have he := congrArg List.length (scanSplit_append a log)
  simp only [List.length_append] at he
  have hn : (scanSplit a log).1.length ≤ log.length := by omega
  have hw := Nat.mul_le_mul_right w hn
  dsimp [loadCost]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w log.length] at hs ⊢
  omega

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMClock.lean
section

/-!
# The word-step exponent for parsimonious RAM transcripts

The site loop can charge a linear scan of the private-write log at each
instruction. The sorting term pays for every offset at every comparator
layer. Since the word width and the stage counts are polylogarithmic, their
constants and powers fit the slack in the exponent of Lemma 10.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter

/-- A fixed polynomial in the logarithm fits within the input length,
with a threshold independent of every private computation or message. -/
theorem eventually_polylog_le (A k : ℕ) : ∀ᶠ n : ℕ in atTop, A * (n.log2 + 1)^k ≤ n := by
  have hk := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (r := 2) (by norm_num)).def (c := ((A+1 : ℕ) : ℝ)⁻¹ / 2^k) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hk
  filter_upwards [eventually_ge_atTop (2^(max L 1))] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have hlarge : max L 1 ≤ n.log2 := (Nat.le_log2 hn0.ne').mpr hn
  have hpos : 1 ≤ n.log2 := (le_max_right _ _).trans hlarge
  have hh := hL n.log2 ((le_max_left ..).trans hlarge)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (n.log2 : ℝ) by positivity), abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hh
  have hreal : ((A+1 : ℕ) : ℝ) * 2^k * (n.log2 : ℝ)^k ≤ (2:ℝ)^n.log2 := by
    have hp : 0 < ((A+1 : ℕ) : ℝ) := by positivity
    have htwo : 0 < (2:ℝ)^k := by positivity
    calc
      _ ≤ ((A+1 : ℕ) : ℝ) * 2^k * (((A+1 : ℕ) : ℝ)⁻¹ / 2^k * (2:ℝ)^n.log2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2:ℝ)^n.log2 := by field_simp
  have hnat : (A+1) * 2^k * n.log2^k ≤ 2^n.log2 := by exact_mod_cast hreal
  calc
    A * (n.log2 + 1)^k ≤ (A+1) * (2*n.log2)^k := by gcongr <;> omega
    _ = (A+1) * 2^k * n.log2^k := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^n.log2 := hnat
    _ ≤ n := (Nat.le_log2 hn0.ne').mp le_rfl

/-- The logarithmic number of address bits and the prescribed quartic word
width simultaneously fit the bounds used below. `r ≤ B(log₂ n+1)` includes
the rounded address format of the live and virtual RAMs. -/
theorem eventually_word_stage_le (B D : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r t : ℕ,
    r ≤ B * (n.log2 + 1) → t ≤ D * (n.log2 + 1) →
    (r + 10)^4 ≤ n ∧ t ≤ n := by
  filter_upwards [eventually_polylog_le ((B+10)^4) 4, eventually_polylog_le D 1] with n hw ht
  intro r t hr hts
  constructor
  · have h : r+10 ≤ (B+10)*(n.log2+1) := by
      rw [Nat.add_mul]; omega
    exact (Nat.pow_le_pow_left h 4).trans (by simpa [mul_pow] using hw)
  · simpa using hts.trans (by simpa using ht)

/-- An upper envelope in primitive word steps. Here `stages` is the number
of bitonic phases, `H` the bucket capacity, and `k` a fixed program constant.
Each of the `4H` slots is visited at each sorting layer. -/
def transcriptWorkBound (k w H stages fuel : ℕ) : ℕ :=
  2048 * (w + 1) + 2048 * (H + 1) * (fuel + 1) * (fuel + 1) * (w + k + 2) +
    (stages + 1).choose 2 * (4 * H * (1024 * (w + 1)) + 9)

set_option maxRecDepth 8192 in
/-- The envelope with private fuel `n^u` is within the paper's site clock.
The threshold on the fixed program constant and the polylogarithmic
parameters can be taken before choosing the messages. -/
theorem transcriptWorkBound_le_clock {n u k w H stages : ℕ} (hn : 2048 ≤ n)
    (hk : k+2 ≤ n) (hw : w ≤ n) (hH : H ≤ 2*n) (hstage : stages+1 ≤ n) :
    transcriptWorkBound k w H stages (n^u) ≤ n^(10*u+30) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hs : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn2
  have hw' : w+1 ≤ n^2 := (by omega : w+1 ≤ 2*n).trans hs
  have hk' : w+k+2 ≤ n^2 := (by omega : w+k+2 ≤ 2*n).trans hs
  have hH' : H+1 ≤ n^2 := by
    rw [pow_two]
    exact (by omega : H+1 ≤ 3*n).trans (Nat.mul_le_mul_right n (by omega))
  have hf : n^u + 1 ≤ n^(u+1) := by
    rw [pow_succ]
    have h := Nat.pow_pos (by omega : 0 < n) (n := u)
    exact (by omega : n^u+1 ≤ n^u*2).trans (Nat.mul_le_mul_left _ hn2)
  have hb : 4*H ≤ n^2 := by
    rw [pow_two]
    exact (by omega : 4*H ≤ 8*n).trans (Nat.mul_le_mul_right n (by omega))
  have hc : (stages+1).choose 2 ≤ n^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hstage (by omega))
  have a : 2048*(w+1) ≤ n^3 := by
    calc _ ≤ n*n^2 := Nat.mul_le_mul hn hw'
         _ = _ := by ring
  have b : 2048*(H+1)*(n^u+1)*(n^u+1)*(w+k+2) ≤ n^(2*u+7) := by
    calc _ ≤ n*n^2*n^(u+1)*n^(u+1)*n^2 := by gcongr
         _ = _ := by rw [show 2*u+7 = 1+2+(u+1)+(u+1)+2 by omega]; simp only [pow_add, pow_one]
  have c : 4*H*(1024*(w+1)) ≤ n^5 := by
    calc _ ≤ n^2*(n*n^2) := by gcongr; omega
         _ = _ := by ring
  have cc : (stages+1).choose 2 * (4*H*(1024*(w+1))+9) ≤ n^8 := by
    calc _ ≤ n^2 * n^6 := by
           apply Nat.mul_le_mul hc
           rw [show n^6=n^5*n by ring]
           have hp : 9 ≤ n^5 := (by omega : 9 ≤ n).trans (Nat.le_self_pow (by decide) n)
           exact (by omega : 4*H*(1024*(w+1))+9 ≤ n^5*2).trans (Nat.mul_le_mul_left _ hn2)
         _ = _ := by ring
  have ha := a.trans (Nat.pow_le_pow_right hn1 (show 3 ≤ 2*u+8 by omega))
  have hbb := b.trans (Nat.pow_le_pow_right hn1 (show 2*u+7 ≤ 2*u+8 by omega))
  have hcc := cc.trans (Nat.pow_le_pow_right hn1 (show 8 ≤ 2*u+8 by omega))
  calc
    transcriptWorkBound k w H stages (n^u) ≤ n^(2*u+8)*3 := by unfold transcriptWorkBound; omega
    _ ≤ n^(2*u+8)*n := Nat.mul_le_mul_left _ (by omega)
    _ = n^(2*u+9) := (pow_succ n (2*u+8)).symm
    _ ≤ n^(10*u+30) := Nat.pow_le_pow_right hn1 (by omega)

/-- With `S=2^d`, `H=2^e`, a logarithmic site identifier and
`H ≤ 2n`, the site-clock estimate holds eventually and uniformly over all
permitted choices of the parameters. -/
theorem eventually_transcriptWorkBound_le_clock (B D k u : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r d e : ℕ, r ≤ B * (n.log2 + 1) → d ≤ D * (n.log2 + 1) →
      2^e ≤ 2*n →
      transcriptWorkBound k ((r+10)^4) (2^e) (2+e+d) (n^u) ≤ n^(10*u+30) := by
  filter_upwards [eventually_ge_atTop 2048, eventually_ge_atTop (k+2),
    eventually_word_stage_le B (D+4)] with n hn hk hparams
  intro r d e hr hd hH
  have hn0 : n ≠ 0 := by omega
  have he := (Nat.le_log2 (by omega : 2*n ≠ 0)).mpr hH
  rw [Nat.log2_two_mul hn0] at he
  have ht : 2+e+d+1 ≤ (D+4)*(n.log2+1) := by rw [Nat.add_mul]; omega
  obtain ⟨hw, hstage⟩ := hparams r _ hr ht
  exact transcriptWorkBound_le_clock hn hk hw hH hstage

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSiteBounds.lean
section

/-!
# Processor strings and counters at large lengths

The logarithmic address and quartic word width can be fixed before selecting
a successful circuit length. The shared messages fit in the processor input
under the live bucket's strictly sublinear growth. The same word width holds
every counter bounded by a fixed polynomial in the input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter RAMLayout

theorem polynomial_lt_wordModulus {n r a : ℕ} (hn : 0 < n) (hr : n.log2 ≤ r) (ha : a ≤ r+1) :
    n^a < 2^((r+10)^4) := by
  have h := (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self n.log2)
  have he : (n.log2+1)*a < (r+10)^4 := by
    have hle := Nat.mul_le_mul (Nat.succ_le_succ hr) ha
    have hsq : (r+1)^2 < (r+10)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hsq' : (r+1)*(r+1) < (r+10)^2 := by simpa only [pow_two] using hsq
    exact lt_of_le_of_lt hle (hsq'.trans_le
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)))
  exact (Nat.pow_le_pow_left h.le a).trans_lt (by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) he)

/-- Any fixed power eventually fits a word, uniformly in all address
widths at least `log₂ n`. -/
theorem eventually_polynomial_lt_wordModulus (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r, n.log2 ≤ r → n^a < 2^((r+10)^4) := by
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  intro r hr
  apply polynomial_lt_wordModulus hn0 hr
  have := (Nat.le_log2 hn0.ne').mpr hn
  omega

/-- Any fixed log-polynomial factor fits inside an arbitrarily small
positive power. This handles the overhead from words, stages and field tags. -/
theorem eventually_polylog_le_rpow (A k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((A * (n.log2+1)^k : ℕ) : ℝ) ≤ (n : ℝ)^δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hm' : 0 < (m : ℝ) := lt_trans (inv_pos.mpr hδ) hm
  have hmd : 1 < δ * m := by
    have := mul_lt_mul_of_pos_left hm hδ
    rwa [mul_inv_cancel₀ hδ.ne'] at this
  filter_upwards [eventually_polylog_le (A^m) (k*m), eventually_ge_atTop 1] with n hp hn
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((A * (n.log2 + 1)^k : ℕ) : ℝ)^m)
    (show ((A * (n.log2+1)^k : ℕ) : ℝ)^m ≤ n from by
      exact_mod_cast (show (A * (n.log2+1)^k)^m ≤ n from by simpa [mul_pow, ← pow_mul] using hp))
    (inv_nonneg.mpr hm'.le)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    ((A * (n.log2+1)^k : ℕ) : ℝ) = (((A * (n.log2+1)^k : ℕ) : ℝ)^m)^((m:ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hm'.ne', Real.rpow_one]
    _ ≤ _ := h
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' ((inv_le_iff_one_le_mul₀ hm').mpr
      (by simpa [mul_comm] using hmd.le))

/-- A whole site uses only a fixed log-polynomial overhead per bucket
entry. Here `L` is the program-prefix length. -/
private theorem site_length_bound (L B d H t : ℕ) (ht : 1 ≤ t) (hH : 1 ≤ H) (hd : d ≤ B*t) :
    L + (d+4+width d H ((d+10)^4)) ≤
      (L+B+4 + 16*(B+10)^4 + 40*(B+10)^4*(B+1)^2) * H * t^6 := by
  have hl : 1 ≤ H * t^6 := Nat.mul_pos hH (Nat.pow_pos ht)
  have ht6 : t ≤ H*t^6 :=
    (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ hH)
  have hs : d+10 ≤ (B+10)*t := by rw [Nat.add_mul]; omega
  have h1 : d+1 ≤ (B+1)*t := by rw [Nat.add_mul]; omega
  have hw : (d+10)^4 ≤ (B+10)^4 * t^4 := by simpa [mul_pow] using Nat.pow_le_pow_left hs 4
  have h4 : t^4 ≤ H*t^6 := (Nat.pow_le_pow_right ht (by decide : 4 ≤ 6)).trans
    (Nat.le_mul_of_pos_left _ hH)
  have hch : (d+1).choose 2 ≤ (B+1)^2 * t^2 := by
    rw [Nat.choose_two_right, ← mul_pow, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul h1 (by omega))
  have hd' := hd.trans (Nat.mul_le_mul_left B ht6)
  have hw' := hw.trans (Nat.mul_le_mul_left _ h4)
  rw [width_eq]
  calc
    _ ≤ L*(H*t^6) + (B*(H*t^6)+4*(H*t^6) +
      (16*((B+10)^4*(H*t^6)) + 40*H*((B+10)^4*t^4)*((B+1)^2*t^2))) := by
        gcongr
        · exact Nat.le_mul_of_pos_right _ hl
        · exact Nat.le_mul_of_pos_right _ hl
    _ = _ := by ring

/-- Section 10's live processor layout fits all its fields in `n` input
bits, for any fixed `δ > 0`, prefix, and logarithmic address multiplier. -/
theorem eventually_processorInputFits (p : UniversalMachine.Program) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ d e : ℕ, d ≤ B * (n.log2+1) →
      (2:ℝ)^e ≤ 2*(n:ℝ)^(1-δ) → ProcessorInput.Fits p n d (2^e) ((d+10)^4) := by
  let L := (UniversalMachine.programPrefix p).length
  let K := L+B+4 + 16*(B+10)^4 + 40*(B+10)^4*(B+1)^2
  filter_upwards [eventually_polylog_le_rpow (2*K) 6 hδ, eventually_ge_atTop 1] with n hpoly hn
  intro d e hd hH
  have hlen := site_length_bound L B d (2^e) (n.log2+1) (by omega) (Nat.two_pow_pos e) hd
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have htotal : ((K * 2^e * (n.log2+1)^6 : ℕ) : ℝ) ≤ n := by
    push_cast
    calc
      _ ≤ (K : ℝ)*(2*n^(1-δ))*(n.log2+1)^6 := by gcongr
      _ = (((2*K)*(n.log2+1)^6 : ℕ) : ℝ) * (n:ℝ)^(1-δ) := by push_cast; ring
      _ ≤ n^δ * (n:ℝ)^(1-δ) := mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = n := by rw [← Real.rpow_add hn', add_sub_cancel, Real.rpow_one]
  exact hlen.trans (by exact_mod_cast htotal)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMParameters.lean
section

/-!
# Integer computations of the transcript parameters

The prescribed rational multiples of the binary logarithm can be rounded
using only integer powers and integer logarithms. In particular a processor
need not compute any real-valued function to determine its field widths.
The virtual site count is the least power of two satisfying the budget
inequality of Section 11.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

/-- Ceiling of a nonnegative rational multiple of `log₂ n` computed over
integers. For fixed numerator and positive denominator the powers have
`O(log n)` bits. -/
def roundedUp (p q n : ℕ) : ℕ := Nat.clog (2^q) (n^p)

/-- Floor used for the number of compression blocks. -/
def roundedDown (p q n : ℕ) : ℕ := Nat.log (2^q) (n^p)

private theorem scaled_log (p q n : ℕ) :
    Real.logb ((2^q : ℕ) : ℝ) ((n^p : ℕ) : ℝ) = ((p:ℝ)/q) * Real.logb 2 n := by
  push_cast
  simp only [Real.logb, Real.log_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem roundedUp_eq (p q n : ℕ) :
    roundedUp p q n = Compression.bucketExponent ((p:ℝ)/q) n := by
  rw [roundedUp, Compression.bucketExponent, ← Real.natCeil_logb_natCast, scaled_log]

theorem roundedDown_eq (p q n : ℕ) :
    roundedDown p q n = Compression.blockCount ((p:ℝ)/q) n := by
  rw [roundedDown, Compression.blockCount, ← Real.natFloor_logb_natCast, scaled_log]

/-- The rounding of the live address width from §9.1. -/
def addressWidth (B n : ℕ) : ℕ := B * Nat.clog 2 n

theorem clog_le_log2_succ (n : ℕ) : Nat.clog 2 n ≤ n.log2 + 1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  cases n with
  | zero => simp
  | succ n => exact ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)).le

theorem log2_le_addressWidth {B : ℕ} (hB : 1 ≤ B) (n : ℕ) : n.log2 ≤ addressWidth B n := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_le_clog 2 n).trans (Nat.le_mul_of_pos_left _ hB)

/-- Binary site count for the virtual group in §11. -/
def virtualSiteExponent (r n : ℕ) : ℕ :=
  Nat.clog 2 (2^r * n * Nat.clog 2 n) - roundedUp 1 4 n

/-- The chosen number of virtual sites is exactly the least permitted power of
two, including cases in which a single bucket covers the entire budget. -/
theorem virtualSiteExponent_le_iff (r n d : ℕ) :
    virtualSiteExponent r n ≤ d ↔ 2^r * n * Nat.clog 2 n ≤ 2^d * 2^(roundedUp 1 4 n) := by
  rw [virtualSiteExponent, Nat.sub_le_iff_le_add, Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]

/-- For the actual live choices of Section 9, the whole literal and shared
input is available to the coefficient program at every sufficiently large
length. -/
theorem eventually_liveInputFits (program : UniversalMachine.Program) (B : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ProcessorInput.Fits program n (addressWidth B n) (Compression.liveBucket δ n)
        ((addressWidth B n + 10)^4) := by
  filter_upwards [eventually_processorInputFits program B hδ, Filter.eventually_ge_atTop 1] with n h hn
  apply h (addressWidth B n) (Compression.bucketExponent (1-δ) n)
  · exact Nat.mul_le_mul_left _ (clog_le_log2_succ _)
  · simpa [Compression.liveBucket] using (Compression.liveBucket_bounds hδ' hn).2

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMValidatorBoundaryWord.lean
section

/-!
# Word tests for the boundary records of a RAM transcript

A read uses the preceding slot's value exactly when that slot is occupied and has
its address. At a successor edge the sender also compares the entire transmitted
slot with its final slot. Both word programs respect the parser on all input tuples.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open BurstRAM RAMMemory RAMSort RAMSort.WordCompare RAMSerialization

/-- A transcript slot after decoding, either empty or holding a word-valued RAM record. -/
abbrev Slot (w : ℕ) := Option (Record (Word w))
/-- Five machine words making up a physical slot before occupancy and record fields are
decoded. -/
abbrev RawSlot (w : ℕ) := Fin 5 → Word w

private abbrev Fields := Fin 5 → ℕ

private def occupied (side : Bool) : Expr :=
  .select (.eq (.field side 0) (.const 0)) (.const 0) (.le (.field side 0) (.const 3))

private def sameField (i : Fin 5) : Expr := .eq (.field false i) (.field true i)

private def readProgram : Expr :=
  .select (.eq (.field true 0) (.const 2))
    (.eq (.field true 2) (.select (occupied false)
      (.select (sameField 1) (.field false 2) (.const 0)) (.const 0)))
    (.const 1)

private def requireSame (i : Fin 5) (rest : Expr) : Expr :=
  .select (sameField i) rest (.const 0)

private def equalProgram : Expr :=
  .select (occupied false)
    (requireSame 0 (requireSame 1 (requireSame 2 (requireSame 3 (sameField 4)))))
    (.select (occupied true) (.const 0) (.const 1))

variable {w : ℕ}

private def typedRun (e : Expr) (a b : Slot w) : Bool × ℕ :=
  (decide (e.eval (inputs (slotWords ⟨a⟩) (slotWords ⟨b⟩)) ≠ 0), e.steps)

/-- Check the value of an occupied read against the preceding physical slot. -/
def readOK (prev curr : Slot w) : Bool × ℕ := typedRun readProgram prev curr

/-- Compare two physical slots, including the timestamp and ordinal of a probe. -/
def equalSlot (a b : Slot w) : Bool × ℕ := typedRun equalProgram a b

theorem readOK_cost (prev curr : Slot w) : (readOK prev curr).2 ≤ 35 := by
  change readProgram.steps ≤ 35
  decide

theorem equalSlot_cost (a b : Slot w) : (equalSlot a b).2 ≤ 55 := by
  change equalProgram.steps ≤ 55
  decide

private def Used (x : Fields) := 0 < x 0 ∧ x 0 ≤ 3

private instance (x : Fields) : Decidable (Used x) :=
  inferInstanceAs (Decidable (0 < x 0 ∧ x 0 ≤ 3))

private theorem occupied_eval (x : Input) (side : Bool) :
    (occupied side).eval x = if Used (x side) then 1 else 0 := by
  by_cases hz : x side 0 = 0
  · simp [occupied, Expr.eval, Used, hz]
  · simp [occupied, Expr.eval, Used, hz, Nat.pos_of_ne_zero hz]

private theorem read_eval (a b : Fields) :
    readProgram.eval (inputs a b) ≠ 0 ↔
      (b 0 = 2 → b 2 = if Used a ∧ a 1 = b 1 then a 2 else 0) := by
  by_cases hr : b 0 = 2 <;> by_cases ha : Used a <;> by_cases he : a 1 = b 1 <;>
    simp [readProgram, sameField, Expr.eval, occupied_eval, inputs, hr, ha, he]

private theorem requireSame_eval (i : Fin 5) (tail : Expr) (a b : Fields) :
    (requireSame i tail).eval (inputs a b) ≠ 0 ↔ a i = b i ∧ tail.eval (inputs a b) ≠ 0 := by
  by_cases h : a i = b i <;> simp [requireSame, sameField, Expr.eval, inputs, h]

private theorem equal_eval (a b : Fields) :
    equalProgram.eval (inputs a b) ≠ 0 ↔
      if Used a then a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 else ¬Used b := by
  have hleft : (occupied false).eval (inputs a b) = if Used a then 1 else 0 :=
    occupied_eval ..
  have hright : (occupied true).eval (inputs a b) = if Used b then 1 else 0 :=
    occupied_eval ..
  by_cases ha : Used a
  · simp only [equalProgram, Expr.eval, hleft, ite_eq_left ha, one_ne_zero, ite_false,
      requireSame_eval]
    by_cases h : a 4 = b 4 <;> simp [sameField, Expr.eval, inputs, h]
  · by_cases hb : Used b <;> simp [equalProgram, Expr.eval, hleft, hright, ha, hb]

private theorem words_none : slotWords (⟨none⟩ : OrderedSlot (Word w)) = fun _ ↦ 0 := rfl

private theorem words_some (r : Record (Word w)) :
    slotWords ⟨some r⟩ = ![r.kind.code + 1, r.address, r.value.val, r.startCost, r.ordinal] := by
  rcases r with ⟨k, _, _, _, _⟩
  cases k <;> rfl

theorem readOK_spec (prev curr : Slot w) : (readOK prev curr).1 = true ↔
    ∀ r ∈ curr, r.kind = .read → r.value = previousValue prev r.address := by
  simp only [readOK, typedRun, decide_eq_true_eq, read_eval]
  rcases curr with _ | ⟨k, a, v, c, j⟩
  · simp [words_none]
  · cases k <;> rcases prev with _ | ⟨k', a', v', c', j'⟩
    all_goals first | cases k' | skip
    all_goals simp [words_none, words_some, Used, Kind.code, previousValue]
    all_goals split_ifs <;> first | exact Fin.ext_iff.symm | simp

theorem equalSlot_spec (a b : Slot w) : (equalSlot a b).1 = true ↔ a = b := by
  simp only [equalSlot, typedRun, decide_eq_true_eq, equal_eval]
  rcases a with _ | ⟨k, _, _, _, _⟩ <;> rcases b with _ | ⟨k', _, _, _, _⟩
  all_goals first | cases k | skip
  all_goals first | cases k' | skip
  all_goals simp [words_none, words_some, Used, Kind.code]
  all_goals intros; exact Fin.ext_iff.symm

private def rawRun (hw : 2 ≤ w) (e : Expr) (a b : RawSlot w) : Bool × ℕ :=
  let output := e.runWord hw (fun side ↦ if side then b else a)
  (decide (output.1.val ≠ 0), output.2)

/-- Execute the predecessor test on two arbitrary five-word tuples. -/
def readRaw (hw : 2 ≤ w) (prev curr : RawSlot w) : Bool × ℕ := rawRun hw readProgram prev curr

/-- Execute whole-slot equality on two arbitrary five-word tuples. -/
def equalRaw (hw : 2 ≤ w) (a b : RawSlot w) : Bool × ℕ := rawRun hw equalProgram a b

private def values (a : RawSlot w) : Fields := fun i ↦ (a i).val

private theorem rawRun_eq (hw : 2 ≤ w) (e : Expr) (a b : RawSlot w) :
    rawRun hw e a b = (decide (e.eval (inputs (values a) (values b)) ≠ 0), e.steps) := by
  have spec := e.runWord_spec hw (fun side ↦ if side then b else a)
  have h : (fun side i ↦ ((if side then b else a) i).val) = inputs (values a) (values b) := by
    funext side i
    cases side <;> rfl
  simp only [rawRun, spec.1, spec.2, h]

private def normalize (x : Fields) : Fields := if Used x then x else fun _ ↦ 0

private theorem words_parsed (hw : 2 ≤ w) (a : RawSlot w) :
    slotWords ⟨(parsedSlot hw a).record⟩ = normalize (values a) := by
  by_cases h : Used (values a)
  · rw [normalize, ite_eq_left h]
    change 0 < (a 0).val ∧ (a 0).val ≤ 3 at h
    have ht : (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by omega
    rcases ht with ht | ht | ht <;> funext i <;> fin_cases i <;>
      simp [parsedSlot, recordFormat, WordRecord.record, words_some, Kind.code, ht, values]
  · rw [normalize, ite_eq_right h]
    change ¬(0 < (a 0).val ∧ (a 0).val ≤ 3) at h
    have h₁ : (a 0).val ≠ 1 := by omega
    have h₂ : (a 0).val ≠ 2 := by omega
    have h₃ : (a 0).val ≠ 3 := by omega
    simp [parsedSlot, recordFormat, words_none]

private theorem zero_unused : ¬Used (fun _ ↦ 0) := by simp [Used]

private theorem read_normalize (a b : Fields) :
    readProgram.eval (inputs a b) ≠ 0 ↔ readProgram.eval (inputs (normalize a) (normalize b)) ≠ 0 := by
  rw [read_eval, read_eval]
  by_cases hb : Used b
  · by_cases ha : Used a <;> simp [normalize, ha, hb, zero_unused]
  · have hread : b 0 ≠ 2 := fun ht ↦ hb (by simp [Used, ht])
    simp [normalize, hb, hread]

private theorem equal_normalize (a b : Fields) :
    equalProgram.eval (inputs a b) ≠ 0 ↔ equalProgram.eval (inputs (normalize a) (normalize b)) ≠ 0 := by
  rw [equal_eval, equal_eval]
  by_cases ha : Used a <;> by_cases hb : Used b
  · simp [normalize, ha, hb]
  · have hne : a 0 ≠ b 0 := fun h ↦ hb (by simpa [Used, ← h] using ha)
    have hnz : a 0 ≠ 0 := Nat.ne_of_gt ha.1
    simp [normalize, ha, hb, hnz, hne]
  · simp [normalize, ha, hb, zero_unused]
  · simp [normalize, ha, hb, zero_unused]

theorem readRaw_eq (hw : 2 ≤ w) (prev curr : RawSlot w) :
    readRaw hw prev curr = readOK (parsedSlot hw prev).record (parsedSlot hw curr).record := by
  simp only [readRaw, rawRun_eq, readOK, typedRun, words_parsed]
  exact Prod.ext (decide_eq_decide.mpr (read_normalize _ _)) rfl

theorem equalRaw_eq (hw : 2 ≤ w) (a b : RawSlot w) :
    equalRaw hw a b = equalSlot (parsedSlot hw a).record (parsedSlot hw b).record := by
  simp only [equalRaw, rawRun_eq, equalSlot, typedRun, words_parsed]
  exact Prod.ext (decide_eq_decide.mpr (equal_normalize _ _)) rfl

end RAMBoundary

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeInputParametersBucket.lean
section

/-!
# Computing a unary bucket size from the rounded binary exponent

The denominator is fixed in the finite control. For each nonempty block of at
most `q` input bits the machine doubles its unary output, using a third stack
temporarily. Every instruction reads or writes a single stack bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputBucket

/-- Stack labels for the logarithm marks, unary bucket, and temporary doubling stack. -/
inductive Port
  | src | out | tmp
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.src, .out, .tmp}, fun p => by cases p <;> simp⟩

/-- States that double the unary bucket once per block and count the remaining skips within a
block of size at most the fixed denominator. -/
inductive State (q : ℕ)
  | init | block | copy | pushFirst | pushSecond | restore | putBack | skip (r : Fin q) | done
  deriving DecidableEq, Fintype

/-- Start with one bucket mark and double its unary value once for every nonempty block of at
most the denominator’s number of input marks. -/
def code (q : ℕ) (hq : 0 < q) : StackCode Port (State q)
  | .init => .push .out true .block
  | .block => .pop .src (fun b => b.elim .done (fun _ => .copy))
  | .copy => .pop .out (fun b => b.elim .restore (fun _ => .pushFirst))
  | .pushFirst => .push .tmp true .pushSecond
  | .pushSecond => .push .tmp true .copy
  | .restore => .pop .tmp (fun b => b.elim (.skip ⟨q - 1, by omega⟩) (fun _ => .putBack))
  | .putBack => .push .out true .restore
  | .skip r => if r.val = 0 then .goto .block else
      .pop .src (fun b => b.elim .block (fun _ => .skip ⟨r.val - 1, by have := r.isLt; omega⟩))
  | .done => .halt true

/-- Represent the input, output, and scratch tallies of the bucket routine as stacks of true
bits. -/
def store (src out tmp : ℕ) : Stacks Port
  | .src => List.replicate src true
  | .out => List.replicate out true
  | .tmp => List.replicate tmp true

private theorem set_store (src out tmp v : ℕ) (k : Port) :
    Function.update (store src out tmp) k (List.replicate v true) = match k with
      | .src => store v out tmp
      | .out => store src v tmp
      | .tmp => store src out v := by
  cases k <;> funext j <;> cases j <;> simp [store]

variable {q : ℕ} (hq : 0 < q)

private theorem pop_src_succ {n a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .src f) :
    StackStep (code q hq) s (store (n + 1) a t) (f (some true)) (store n a t) := by
  simpa only [store, List.replicate_succ, List.head?_cons, List.tail_cons, set_store]
    using StackStep.pop (s := store (n + 1) a t) h

private theorem pop_src_zero {a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .src f) :
    StackStep (code q hq) s (store 0 a t) (f none) (store 0 a t) := by
  have he := StackStep.pop (s := store 0 a t) h
  change StackStep _ _ _ (f none) (Function.update (store 0 a t) .src (List.replicate 0 true)) at he
  simpa only [set_store] using he

private theorem pop_out_succ {n a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .out f) :
    StackStep (code q hq) s (store n (a + 1) t) (f (some true)) (store n a t) := by
  simpa only [store, List.replicate_succ, List.head?_cons, List.tail_cons, set_store]
    using StackStep.pop (s := store n (a + 1) t) h

private theorem pop_tmp_succ {n a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .tmp f) :
    StackStep (code q hq) s (store n a (t + 1)) (f (some true)) (store n a t) := by
  simpa only [store, List.replicate_succ, List.head?_cons, List.tail_cons, set_store]
    using StackStep.pop (s := store n a (t + 1)) h

private theorem push_tmp {n a t : ℕ} {s s' : State q} (h : code q hq s = .push .tmp true s') :
    StackStep (code q hq) s (store n a t) s' (store n a (t + 1)) := by
  have he := StackStep.push (s := store n a t) h
  change StackStep _ _ _ _ (Function.update (store n a t) .tmp (List.replicate (t+1) true)) at he
  simpa only [set_store] using he

private theorem push_out {n a t : ℕ} {s s' : State q} (h : code q hq s = .push .out true s') :
    StackStep (code q hq) s (store n a t) s' (store n (a + 1) t) := by
  have he := StackStep.push (s := store n a t) h
  change StackStep _ _ _ _ (Function.update (store n a t) .out (List.replicate (a+1) true)) at he
  simpa only [set_store] using he

private theorem copy_run (n a t : ℕ) :
    StackRuns (code q hq) (3*a+1) .copy (store n a t) .restore (store n 0 (t+2*a)) := by
  induction a generalizing t with
  | zero =>
    have he := StackStep.pop (s := store n 0 t) (show code q hq .copy = .pop .out _ from rfl)
    change StackStep (code q hq) _ _ .restore (Function.update (store n 0 t) .out (List.replicate 0 true)) at he
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, set_store] using
      StackRuns.cons he (StackRuns.nil _ _)
  | succ a ih =>
    have h := StackRuns.cons (pop_out_succ hq (show code q hq .copy = .pop .out _ from rfl))
      (StackRuns.cons (push_tmp hq (show code q hq .pushFirst = .push .tmp true _ from rfl))
      (StackRuns.cons (push_tmp hq (show code q hq .pushSecond = .push .tmp true _ from rfl))
      (ih (t + 1 + 1))))
    convert h using 1
    congr 1
    omega

private theorem restore_run (n a t : ℕ) :
    StackRuns (code q hq) (2*t+1) .restore (store n a t) (.skip ⟨q-1, by omega⟩) (store n (a+t) 0) := by
  induction t generalizing a with
  | zero =>
    have he := StackStep.pop (s := store n a 0) (show code q hq .restore = .pop .tmp _ from rfl)
    change StackStep (code q hq) _ _ (.skip ⟨q-1, by omega⟩)
      (Function.update (store n a 0) .tmp (List.replicate 0 true)) at he
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, set_store] using
      StackRuns.cons he (StackRuns.nil _ _)
  | succ t ih =>
    have h := StackRuns.cons (pop_tmp_succ hq (show code q hq .restore = .pop .tmp _ from rfl))
      (StackRuns.cons (push_out hq (show code q hq .putBack = .push .out true _ from rfl)) (ih (a+1)))
    convert h using 1
    congr 1
    omega

private theorem skip_run (r : Fin q) (n a : ℕ) : ∃ u ≤ r.val + 1,
    StackRuns (code q hq) u (.skip r) (store n a 0) .block (store (n-r.val) a 0) := by
  obtain ⟨r,hr⟩ := r
  induction r generalizing n with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    exact .cons (.goto (by simp [code])) (.nil ..)
  | succ r ih =>
    have hc : code q hq (.skip ⟨r+1,hr⟩) = .pop .src
        (fun b => b.elim .block (fun _ => .skip ⟨r, by omega⟩)) := by simp [code]
    cases n with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      simp only [Nat.zero_sub]
      exact .cons (pop_src_zero hq hc) (.nil ..)
    | succ n =>
      obtain ⟨u, hu, run⟩ := ih n (by omega)
      refine ⟨u+1, by simp at hu ⊢; omega, ?_⟩
      simpa using StackRuns.cons (pop_src_succ hq hc) run

private def rounds (k q : ℕ) := (k + (q - 1)) / q

private theorem rounds_zero (hq : 0 < q) : rounds 0 q = 0 := by
  simp only [rounds, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

private theorem rounds_succ (hq : 0 < q) (k : ℕ) : rounds (k+1) q = rounds (k - (q-1)) q + 1 := by
  unfold rounds
  by_cases h : q - 1 ≤ k
  · have h₁ : k + 1 + (q - 1) = k + q := by omega
    have h₂ : k - (q - 1) + (q - 1) = k := by omega
    rw [h₁, h₂, Nat.add_div_right _ hq]
  · have h₁ : k + 1 + (q - 1) = k + q := by omega
    have h₂ : k - (q - 1) = 0 := by omega
    rw [h₁, h₂, Nat.zero_add, Nat.add_div_right _ hq, Nat.div_eq_of_lt (by omega : k < q),
      Nat.div_eq_of_lt (by omega : q-1 < q)]

private theorem loop_run (k a : ℕ) : ∃ t ≤ (k+1)*(q+10)*(a * 2^rounds k q+1),
    StackRuns (code q hq) t .block (store k a 0) .done (store 0 (a * 2^rounds k q) 0) := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    cases k with
    | zero =>
      rw [rounds_zero hq, pow_zero, Nat.mul_one]
      refine ⟨1, Nat.succ_le_iff.mpr (by positivity), ?_⟩
      exact .cons (pop_src_zero hq (show code q hq .block = .pop .src _ from rfl)) (.nil ..)
    | succ k =>
      let r := k - (q-1)
      have hr : r < k+1 := by dsimp [r]; omega
      obtain ⟨s, hs, scan⟩ := skip_run hq ⟨q-1, by omega⟩ k (2*a)
      have hfirst := StackRuns.cons (pop_src_succ hq (show code q hq .block = .pop .src _ from rfl))
        (((copy_run hq k a 0).trans (by simpa using restore_run hq k 0 (2*a))).trans scan)
      obtain ⟨t,ht,run⟩ := ih r hr (2*a)
      have he : a*2^rounds (k+1) q = (2*a)*2^rounds r q := by
        rw [rounds_succ hq, pow_succ]; dsimp [r]; ring
      rw [he]
      refine ⟨_, ?_, hfirst.trans run⟩
      have hs' : s ≤ q := by change s ≤ q-1+1 at hs; omega
      let A := (2*a)*2^rounds r q+1
      have ha : a ≤ A := by
        have he' := Nat.mul_le_mul_left (2*a) (Nat.one_le_two_pow (n := rounds r q))
        dsimp [A]
        omega
      have hround : (3*a+1 + (2*(2*a)+1) + s + 1) ≤ (q+10)*A := by
        have h₁ := Nat.mul_le_mul_left 10 ha
        have h₂ := Nat.mul_le_mul_left q (by dsimp [A]; omega : 1 ≤ A)
        rw [Nat.add_mul]
        dsimp [A] at *
        omega
      have hremain : t ≤ (k+1)*(q+10)*A :=
        ht.trans (Nat.mul_le_mul_right A (Nat.mul_le_mul_right (q+10) (by omega)))
      calc
        _ ≤ (q+10)*A + (k+1)*(q+10)*A := Nat.add_le_add hround hremain
        _ = _ := by ring

/-- From initially empty work stacks, compute the unary bucket size and clear the input. -/
theorem bucket_run (q k : ℕ) (hq : 0 < q) :
    ∃ t ≤ (k+1)*(q+10)*(2^((k+(q-1))/q)+1)+1,
      StackRuns (code q hq) t .init (store k 0 0) .done (store 0 (2^((k+(q-1))/q)) 0) := by
  obtain ⟨t, ht, h⟩ := loop_run hq k 1
  simp only [Nat.one_mul, rounds] at ht h
  exact ⟨t+1, Nat.add_le_add_right ht 1,
    .cons (push_out hq (show code q hq .init = .push .out true _ from rfl)) h⟩

end RAMTape.InputBucket

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMFinite.lean
section

/-!
# Finite path counts for burst RAMs

The fuel bound makes the event history of an individual call finite. The
charge for starting a call also bounds the number of calls in an accepting
execution. These two bounds suffice even when the set of private machine
configurations is infinite. Fixing all shared bits leaves an independent
choice of a valid report list at each site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

deriving instance Fintype for Event

/-- A report list with boundedly many calls, each of which fits its instruction fuel. -/
abbrev BoundedReports (w fuel maxCalls : ℕ) :=
  {rs : List (Report w) // rs.length ≤ maxCalls ∧ ∀ r ∈ rs, r.events.length < fuel}

private theorem finite_shortReports (w fuel : ℕ) :
    Finite {r : Report w // r.events.length < fuel} := by
  let : Finite {es : List (Event w) // es.length < fuel} := List.finite_length_lt _ _
  let encode (r : {r : Report w // r.events.length < fuel}) :
      {es : List (Event w) // es.length < fuel} × Option (Word w) :=
    (⟨r.val.events, r.property⟩, r.val.result)
  apply Finite.of_injective encode
  rintro ⟨⟨es, s⟩, _⟩ ⟨⟨fs, t⟩, _⟩ h
  simpa [encode] using h

instance (w fuel maxCalls : ℕ) : Finite (BoundedReports w fuel maxCalls) := by
  let Short := {r : Report w // r.events.length < fuel}
  let : Finite Short := finite_shortReports w fuel
  let : Finite {rs : List Short // rs.length ≤ maxCalls} := List.finite_length_le _ _
  let encode (rs : BoundedReports w fuel maxCalls) : {rs : List Short // rs.length ≤ maxCalls} :=
    ⟨rs.val.attachWith _ rs.property.2, List.length_attachWith.le.trans rs.property.1⟩
  apply Finite.of_injective encode
  intro rs ts he
  apply Subtype.ext
  simpa [encode, Short] using congrArg (fun xs => xs.val.map (Subtype.val : Short → Report w)) he

/-- Every locally replayed call obeys its own instruction bound. -/
theorem localSegment_event_bound {P : Program w C} {fuel s rs}
    (h : LocalSegment P fuel s rs) : ∀ r ∈ rs, r.events.length < fuel := by
  induction rs generalizing s with
  | nil => simp
  | cons a rs ih =>
    cases s with
    | none => contradiction
    | some s =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact h.1.length_lt
      · exact ih h.2 _ hmem

/-- The cost cap bounds the total number of calls, including calls without probes. -/
theorem boundedReports_of_localSegment {P : Program w C} {fuel maxCalls s rs}
    (h : LocalSegment P fuel s rs) (hc : RAMBuckets.cost Report.probes rs ≤ maxCalls) :
    rs.length ≤ maxCalls ∧ ∀ r ∈ rs, r.events.length < fuel := by
  rw [RAMBuckets.cost_eq_length_add_probes] at hc
  exact ⟨by omega, localSegment_event_bound h⟩

theorem finite_verifiedReports {P : Program w C} {fuel initial m withinCaps maxCalls}
    (hcap : ∀ rs, withinCaps rs → RAMBuckets.cost Report.probes rs ≤ maxCalls) :
    Finite (VerifiedReports P fuel initial m withinCaps) := by
  let encode (r : VerifiedReports P fuel initial m withinCaps) : BoundedReports w fuel maxCalls :=
    ⟨r.val, boundedReports_of_localSegment r.property.1 (hcap _ r.property.2.2.2)⟩
  exact Finite.of_injective encode fun _ _ he => Subtype.ext (congrArg (fun t : BoundedReports w fuel maxCalls => t.val) he)

theorem finite_actualPaths {P : Program w C} {fuel initial m withinCaps maxCalls}
    (hcap : ∀ rs, withinCaps rs → RAMBuckets.cost Report.probes rs ≤ maxCalls) :
    Finite (ActualPaths P fuel initial m withinCaps) := by
  let := finite_verifiedReports (P := P) (fuel := fuel) (initial := initial) (m := m) hcap
  exact Finite.of_equiv _ (reportEquiv P fuel initial m withinCaps).symm

/-- Pairing a shared assignment with separate local witnesses enforces precisely
all the local checks on the pair. -/
def siteWitnessEquiv {Shared Site : Type*} {Local : Site → Type*}
    (valid : Shared → (i : Site) → Local i → Prop) :
    {t : Shared × ((i : Site) → Local i) // ∀ i, valid t.1 i (t.2 i)} ≃
      ((b : Shared) × ((i : Site) → {r : Local i // valid b i r})) where
  toFun t := ⟨t.val.1, fun i => ⟨t.val.2 i, t.property i⟩⟩
  invFun t := ⟨⟨t.1, fun i => (t.2 i).val⟩, fun i => (t.2 i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Counting independent local witnesses after fixing the shared assignment
turns the number of transcripts into a sum of products. -/
theorem card_siteWitnesses {Shared Site : Type*} [Fintype Shared] [Fintype Site]
    {Local : Site → Type*} [∀ i, Finite (Local i)] (valid : Shared → (i : Site) → Local i → Prop) :
    Nat.card {t : Shared × ((i : Site) → Local i) // ∀ i, valid t.1 i (t.2 i)} =
      ∑ b, ∏ i, Nat.card {r : Local i // valid b i r} := by
  rw [Nat.card_congr (siteWitnessEquiv valid), Nat.card_sigma]
  simp only [Nat.card_pi]

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMValidatorRecords.lean
section

/-!
# Materializing the site's initial sorting block

The site reserves space for four slots per unit of bucket capacity and writes
its header and probe records there in chronological order. Every event is
visited once. The write pointer supplies the probe count of a completed call.
Unwritten slots read as padding.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

variable {w : ℕ}

private abbrev Buffer (w : ℕ) := Array (Record (Word w))

/-- Append five words on a probe, leaving private instructions and choices out
of the sorting block. The work includes the event test and loop control. -/
private def appendEvents (start : ℕ) : ℕ → List (Event w) → Buffer w → Buffer w × ℕ
  | _, [], buf => (buf, 1)
  | j, .read a x :: es, buf =>
    let next := appendEvents start (j + 1) es (buf.push ⟨.read, a.val, x, start, j⟩)
    (next.1, 12 + next.2)
  | j, .write a x :: es, buf =>
    let next := appendEvents start (j + 1) es (buf.push ⟨.write, a.val, x, start, j⟩)
    (next.1, 12 + next.2)
  | j, _ :: es, buf =>
    let next := appendEvents start j es buf
    (next.1, 4 + next.2)

private theorem appendEvents_data (start j : ℕ) (es : List (Event w)) (buf : Buffer w) :
    (appendEvents start j es buf).1.toList = buf.toList ++ eventRecords start j es := by
  induction es generalizing j buf with
  | nil => simp [appendEvents, eventRecords]
  | cons e es ih => cases e <;> simp [appendEvents, eventRecords, ih, List.append_assoc]

private theorem appendEvents_work (start j : ℕ) (es : List (Event w)) (buf : Buffer w) :
    (appendEvents start j es buf).2 ≤ 12 * es.length + 1 := by
  induction es generalizing j buf with
  | nil => simp [appendEvents]
  | cons e es ih =>
    cases e <;> simp only [appendEvents, List.length_cons, Nat.mul_add] <;>
      apply le_trans (Nat.add_le_add_left (ih _ _) _) <;> omega

private def appendCalls : ℕ → List (Report w) → Buffer w → Buffer w × ℕ
  | _, [], buf => (buf, 1)
  | start, r :: rs, buf =>
    let step := appendEvents start 0 r.events buf
    let next := appendCalls (start + (1 + (step.1.size - buf.size))) rs step.1
    (next.1, 8 + step.2 + next.2)

private theorem appendCalls_data (start : ℕ) (rs : List (Report w)) (buf : Buffer w) :
    (appendCalls start rs buf).1.toList = buf.toList ++ probeRecords start rs := by
  induction rs generalizing start buf with
  | nil => simp [appendCalls, probeRecords]
  | cons r rs ih =>
    have h := congrArg List.length (appendEvents_data start 0 r.events buf)
    simp only [Array.length_toList, List.length_append, length_eventRecords] at h
    simp [appendCalls, ih, appendEvents_data, h, Report.probes, probeRecords, List.append_assoc]

private theorem appendCalls_work (start fuel : ℕ) (rs : List (Report w)) (buf : Buffer w)
    (hs : ∀ r ∈ rs, r.events.length < fuel) :
    (appendCalls start rs buf).2 ≤ rs.length * (12 * fuel + 9) + 1 := by
  induction rs generalizing start buf with
  | nil => simp [appendCalls]
  | cons r rs ih =>
    simp only [List.forall_mem_cons] at hs
    have he := appendEvents_work start 0 r.events buf
    simp only [appendCalls, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hr := ih (start + (1 + ((appendEvents start 0 r.events buf).1.size - buf.size)))
      (appendEvents start 0 r.events buf).1 hs.2
    omega

/-- The array view uses a single constant-time indexed lookup. Missing slots
have the same zero-padding meaning as the full length-`4H` representation. -/
def recordBuffer (e v : ℕ) (header : Word w) (start : ℕ) (rs : List (Report w)) :
    Wires (2 + e) (OrderedSlot (Word w)) × ℕ :=
  let init := (Array.emptyWithCapacity (4 * 2 ^ e)).push (initRecord (fun _ => header) v)
  let result := appendCalls start rs init
  (fun j => ⟨result.1[j.val]?⟩, 16 + result.2)

private theorem get_padded {α : Type*} (l : List α) (k j : ℕ) :
    (l.map some ++ List.replicate k none)[j]?.getD none = l[j]? := by
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map,
      List.getElem?_eq_getElem hj]
    rfl
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hj),
      List.getElem?_eq_none (Nat.le_of_not_gt hj)]
    by_cases hk : j - l.length < k <;> simp [hk]

theorem recordBuffer_data (e v : ℕ) (header : ℕ → Word w) (start : ℕ) (rs : List (Report w)) :
    (recordBuffer e v (header v) start rs).1 = localRecords header e v start rs := by
  funext j
  apply congrArg OrderedSlot.mk
  unfold siteRecordBlock
  rw [← Array.getElem?_toList, appendCalls_data, get_padded]
  rfl

/-- On all report lists returned by the site, the single-pass collection takes
at most a constant number of word operations per simulated instruction. -/
theorem recordBuffer_work {C : Type*} {P : Program w C} {fuel S e v : ℕ}
    {input : Cut w} {rs : List (Report w)} (header : Word w)
    (hs : SiteRun P fuel S (2 ^ e) v input rs) :
    (recordBuffer e v header input.cost rs).2 ≤ 17 + (2 * 2 ^ e) * (12 * fuel + 9) := by
  obtain ⟨hl, he⟩ := boundedReports_of_localSegment hs.calls (hs.cost_lt (Nat.two_pow_pos e)).le
  have h := appendCalls_work input.cost fuel rs
    ((Array.emptyWithCapacity (4 * 2 ^ e)).push (initRecord (fun _ => header) v)) he
  have hr := Nat.mul_le_mul_right (12 * fuel + 9) hl
  dsimp only [recordBuffer]
  omega

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortScanMessages.lean
section

/-!
# Costed sorting replay on the validator's physical messages

The linear-address scan inspects the exact incident bit intervals allocated
to the site's own sort sends and to its partner's sends. Its acceptance
therefore checks canonicality of both physical fields and exactly the typed
send constraints. Its output recovers the typed validator's sorted block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMLayout RAMSerialization RAMMemory RAMSort

variable {d e w : ℕ}

private abbrev layers (e d : ℕ) := phases ((2+e)+d) ((2+e)+d) le_rfl

private def physicalLayer (s : Stage ((2+e)+d)) (hs : 2+e ≤ s.stride) :=
  (crossStageEquiv (2+e) d).symm ⟨s, hs⟩

private theorem rawSlice (b : SendArrays d (2^e) w) (v : Fin (2^d)) (s : Stage ((2+e)+d))
    (hs : 2+e ≤ s.stride) (dir : Fin 2) (i : Fin (2^(2+e))) :
    (fun bit : Fin (5*w) ↦ sortIncident b v
      ((fieldStart (2+e) w s.phase s.stride dir i.val).eval + bit.val)) =
      recordSlice (2^e) w
        (b.2 (physicalLayer s hs) (if dir = 0 then v else (physicalLayer s hs).partner v))
        (recordPosition e i) := by
  funext bit
  rw [fieldStart_physical (record_width e) s hs dir i bit, sortIncident_offset]
  have hv : dir.val = 0 ∨ dir.val = 1 := by have := dir.isLt; omega
  rcases hv with he | he
  · obtain rfl : dir = 0 := Fin.ext he
    simp only [ite_true]
    exact incident_send b (.inr (physicalLayer s hs, v, _))
  · obtain rfl : dir = 1 := Fin.ext he
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact incident_receive_sort ..

/-- Both blocks actually incident at this site in each cross-layer have
canonical record encoding. -/
def SortCanonical (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  ∀ l, b.2 l v = (messageBits hw hc (parseMessages hw hc b)).2 l v ∧
    b.2 l (l.partner v) = (messageBits hw hc (parseMessages hw hc b)).2 l (l.partner v)

private theorem readSlot_of_canonical (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Fin (2^d)) (s : Stage ((2+e)+d)) (hs : 2+e ≤ s.stride)
    (dir : Fin 2) (i : Fin (2^(2+e))) (hcan : SortCanonical hw hc b v) :
    (readSlot hw (sortIncident b v) s dir i).1 =
      some ((unpackMessages (parseMessages hw hc b)).memory.sortSends (physicalLayer s hs)
        (if dir = 0 then v else (physicalLayer s hs).partner v) i) := by
  let l := physicalLayer s hs
  let u := if dir = 0 then v else l.partner v
  let records := (parseMessages hw hc b).2 l u
  have hbits : b.2 l u = (blockFormat (2^e) hw).encode records := by
    dsimp only [records, u]
    split
    · exact (hcan l).1
    · exact (hcan l).2
  have hslice : recordSlice (2^e) w (b.2 l u) (recordPosition e i) =
      (recordFormat hw).encode (records (recordPosition e i)) :=
    (congrArg (fun y ↦ recordSlice (2^e) w y (recordPosition e i)) hbits).trans (blockEncode_slice ..)
  simp only [readSlot, rawSlice b v s hs dir i, decodeSlot_eq]
  rw [show (recordFormat hw).decode (recordSlice (2^e) w (b.2 l u) (recordPosition e i)) =
    some (records (recordPosition e i)) from ((recordFormat hw).decode_iff ..).mpr hslice]
  rfl

private theorem loadsOfStages {h : ℕ} (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Fin (2^d))
    (f : ∀ s : Stage (h+d), Sends h d s (OrderedSlot (Word w)))
    (hf : ∀ s, Loads hw raw s (f s) v) (ss : List (Stage (h+d))) (hn : ss.Nodup) :
    LoadsStages hw raw v ss ((fieldsOfStages ss hn) (fun s _ ↦ f s)) := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨hf s, ih hn.of_cons⟩

private theorem loadsMessages (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (hcan : SortCanonical hw hc b v) :
    LoadsStages hw (sortIncident b v) v (layers e d)
      (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends) := by
  apply loadsOfStages hw _ v
    (fun s hs ↦ (unpackMessages (parseMessages hw hc b)).memory.sortSends (physicalLayer s hs))
  intro s hs i
  constructor
  · simpa using readSlot_of_canonical hw hc b v s hs 0 i hcan
  · rw [sourceSite_eq_physical]
    simpa [physicalLayer] using readSlot_of_canonical hw hc b v s hs 1 i hcan
  exact phases_nodup le_rfl

private theorem canonicalOfScan (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w)))
    (hp : (scanStages hw (sortIncident b v) v (layers e d) input).ok = true) :
    SortCanonical hw hc b v := by
  intro l
  let s := (crossStageEquiv (2+e) d) l
  have hl : physicalLayer s.val s.property = l := (crossStageEquiv (2+e) d).symm_apply_apply l
  have hall (dir : Fin 2) :
      ∀ k, ∃ r, recordSlice (2^e) w (b.2 l (if dir = 0 then v else l.partner v)) k =
        (recordFormat hw).encode r := by
    intro k
    obtain ⟨i, rfl⟩ := (recordPosition e).surjective k
    obtain ⟨r, hr⟩ := scanStages_canonical hw (sortIncident b v) v _ input hp s.val (mem_fullPhases _)
      s.property dir i
    rw [rawSlice b v s.val s.property dir i, hl] at hr
    exact ⟨r, hr⟩
  constructor
  · exact (blockCanonical_iff (2^e) hw _).mpr (by simpa using hall 0)
  · exact (blockCanonical_iff (2^e) hw _).mpr (by simpa using hall 1)

/-- Exact acceptance criterion for the costed local sorting scan on an
arbitrary raw assignment. -/
theorem sortScan_messages (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w))) :
    (scanStages hw (sortIncident b v) v (layers e d) input).ok = true ↔
      SortCanonical hw hc b v ∧ checks v (layers e d)
        (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends)
        input := by
  constructor
  · intro hp
    have hcan := canonicalOfScan hw hc b v input hp
    exact ⟨hcan, ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).2).mp hp⟩
  · rintro ⟨hcan, hp⟩
    exact ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).2).mpr hp

/-- With canonically parsed sorting fields, the record array handed to the
predecessor check is the exact `outputAt` array of the typed validator. -/
theorem sortScan_output (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w))) (hcan : SortCanonical hw hc b v) :
    (fun i ↦ ((scanStages hw (sortIncident b v) v (layers e d) input).block i).record) =
      outputAt (unpackMessages (parseMessages hw hc b)).memory v input :=
  congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) ↦ fun i ↦ (f i).record)
    ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).1)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ScalarDescent.lean
section

/-!
# Descent of exact polynomial computations

Section 1 of *VP and VNP differ over every field* passes from a circuit over an
arbitrary field to the same circuit topology over the algebraic closure of the prime
field. Each scalar input of the topology can first be replaced by a parameter. The
coefficients of the resulting formal output are polynomials in these parameters.
Hilbert's Nullstellensatz descends the simultaneous coefficient equations to any
algebraically closed extension of the base field.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {k F K σ υ : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [IsAlgClosed K] [Finite σ]

/-- A polynomial system in finitely many unknowns that has a solution in an extension
field of `k` has a solution in every algebraically closed extension of `k`. -/
theorem polynomialSystem_descent (S : Set (MvPolynomial σ k)) (a : σ → F)
    (ha : ∀ p ∈ S, aeval a p = 0) :
    ∃ b : σ → K, ∀ p ∈ S, aeval b p = 0 := by
  have hproper : Ideal.span S ≠ ⊤ := by
    have hle : Ideal.span S ≤ vanishingIdeal k {a} :=
      Ideal.span_le.mpr fun p hp ↦ (mem_vanishingIdeal_singleton_iff a p).mpr (ha p hp)
    exact fun h ↦ (inferInstance : (vanishingIdeal k {a}).IsPrime).ne_top <|
      top_unique (h ▸ hle)
  obtain ⟨M, hM, hSM⟩ := Ideal.exists_le_maximal (Ideal.span S) hproper
  obtain ⟨b, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  exact ⟨b, fun p hp ↦ (mem_vanishingIdeal_singleton_iff b p).mp
    (hSM (Ideal.subset_span hp))⟩

/-- An exact specialization of a formal output polynomial over a parameter ring descends
simultaneously in all its coefficients. This applies to a circuit with any degree of
intermediate cancellation, using its scalar inputs as the parameters. -/
theorem formalOutput_descent (P : MvPolynomial υ (MvPolynomial σ k)) (f : MvPolynomial υ k)
    (a : σ → F) (ha : map (aeval a).toRingHom P = map (algebraMap k F) f) :
    ∃ b : σ → K, map (aeval b).toRingHom P = map (algebraMap k K) f := by
  let eqn (m : υ →₀ ℕ) : MvPolynomial σ k := P.coeff m - C (f.coeff m)
  obtain ⟨b, hb⟩ := polynomialSystem_descent (K := K) (Set.range eqn) a (by
    rintro _ ⟨m, rfl⟩
    have h := congrArg (fun p : MvPolynomial υ F ↦ p.coeff m) ha
    simpa [eqn, sub_eq_zero, coeff_map] using h)
  refine ⟨b, MvPolynomial.ext _ _ fun m ↦ ?_⟩
  have h := hb (eqn m) (Set.mem_range_self m)
  simpa [eqn, sub_eq_zero, coeff_map] using h

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GradedComponents.lean
section

/-! # Homogeneous components of the circuit grammar

In the grammar of Section 8.1 the degree-one states are arbitrary linear forms, and a
multiplication gate of degree `d` convolves the component lists of its input gates.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-`d` component of a product uses precisely the degree splits `i + j = d`. -/
theorem homogeneousComponent_mul (d : ℕ) (p q : MvPolynomial σ R) :
    homogeneousComponent d (p * q) = ∑ ij ∈ Finset.antidiagonal d,
      homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  classical
  let A := homogeneousSubmodule σ R
  have component (p : MvPolynomial σ R) (i : ℕ) :
      (DirectSum.decompose A p i : MvPolynomial σ R) = homogeneousComponent i p :=
    decomposition.decompose'_apply p i
  simp_rw [← component]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply]
  apply Finset.sum_subset
  · intro ij hij
    exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2
  · intro ij hsum hout
    have h : ij.1 ∉ (DirectSum.decompose A p).support ∨
        ij.2 ∉ (DirectSum.decompose A q).support := by
      by_contra! hin
      exact hout (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hin,
        Finset.mem_antidiagonal.mp hsum⟩)
    rcases h with h | h <;> simp [DFinsupp.notMem_support_iff.mp h]

/-- The linear component is the linear combination of the individual variables with
coefficients given by their degree-one monomials. -/
theorem homogeneousComponent_one_eq_sum [Fintype σ] (p : MvPolynomial σ R) :
    homogeneousComponent 1 p = ∑ x, C (p.coeff (Finsupp.single x 1)) * X x := by
  classical
  ext1 m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases h : m.degree = 1
  · have hc : (Finsupp.toMultiset m).card = 1 := by rw [Finsupp.card_toMultiset]; exact h
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hc
    have hm : m = Finsupp.single x 1 := by
      simpa using congrArg Multiset.toFinsupp hx
    subst m
    simp [coeff_X, Finsupp.single_left_inj one_ne_zero]
  · have hx (x : σ) : Finsupp.single x 1 ≠ m := by
      rintro rfl
      exact h (Finsupp.degree_single _ _)
    simp [h, coeff_X, hx]

end VPVNP
end Computability
end OAI

end

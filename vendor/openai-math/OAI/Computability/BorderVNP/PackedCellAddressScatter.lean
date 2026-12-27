-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISACompactDecode
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.QuantumFactoring.WordResize
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import Mathlib.Data.Nat.ModEq
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.BranchCurveComponentField
import OAI.Computability.BorderVNP.CellProfileWeaken
import OAI.Computability.BorderVNP.PackedCellAddressRead
import OAI.Computability.BorderVNP.PackedChoiceMux

-- OAI/Computability/BorderVNP/RoutingISACompactFrame.lean
section

/-! # Word packing for the compact private cell input

The outer team stores the generator descriptor as little-endian machine words.
A presence bit precedes each payload digit. A zero terminator ends the descriptor,
and the last word is padded with zeros up to the machine width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM ExactQuantumFactoring

private theorem frame_length (bs : List Bool) :
    (frameBits bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frameBits, CellMacro.FieldDecoder.frame] at ih ⊢; omega

/-- Number of physical words occupied by the terminated, padded input descriptor. -/
def wordCount (w : ℕ) (payload : List Bool) := (2*payload.length+1+w-1)/w

/-- Unused bits in the final word of the packed descriptor. -/
def padding (w : ℕ) (payload : List Bool) := wordCount w payload * w - (2*payload.length+1)

private theorem room {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    2*payload.length+1 ≤ wordCount w payload * w ∧
      wordCount w payload * w < 2*payload.length+1+w := by
  let l := 2*payload.length+1
  have h := Nat.div_add_mod (l+w-1) w
  rw [Nat.mul_comm] at h
  have hmod := Nat.mod_lt (l+w-1) hw
  change l ≤ (l+w-1)/w*w ∧ (l+w-1)/w*w < l+w
  omega

/-- The canonical packing uses fewer than one word of zero padding. -/
theorem padding_lt {w : ℕ} (hw : 0 < w) (payload : List Bool) : padding w payload < w := by
  have h := room hw payload
  unfold padding
  omega

private def firstWord (w : ℕ) (bs : List Bool) : Word w :=
  (bitsValue (fun j : Fin w => bs[j.val]?.getD false)).toFin

private def blocks (w : ℕ) : ℕ → List Bool → List (Word w)
  | 0, _ => []
  | n+1, bs => firstWord w bs :: blocks w n (bs.drop w)

private theorem length_blocks (w n : ℕ) (bs : List Bool) : (blocks w n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [blocks,ih]

private theorem firstWord_bits (w : ℕ) (bs : List Bool) (hw : w ≤ bs.length) :
    List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) = bs.take w := by
  have val (j : Fin w) : (firstWord w bs).val.testBit j.val = bs[j.val]?.getD false := bitsValue_bit _ j
  apply List.ext_getElem
  · simp [Nat.min_eq_left hw]
  · intro j h₁ _
    have hj : j < w := by simpa using h₁
    simp [val, List.getElem?_eq_getElem (hj.trans_le hw)]

private theorem unpack_blocks (w n : ℕ) (bs : List Bool) (fit : bs.length = n*w) :
    TeamPrivateCall.inputBits (blocks w n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    have h : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst bs
    rfl
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    change List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) ++
      TeamPrivateCall.inputBits (blocks w n (bs.drop w)) = bs
    rw [firstWord_bits w bs (by omega), ih _ (by simp [fit]), List.take_append_drop]

/-- Store the framed payload in consecutive words with the least significant bit first. -/
def pack (w : ℕ) (payload : List Bool) : List (Word w) :=
  blocks w (wordCount w payload) (frameBits payload ++ List.replicate (padding w payload) false)

/-- The physical read interval uses exactly the ceiling of the framed bit length divided by width. -/
theorem length_pack (w : ℕ) (payload : List Bool) :
    (pack w payload).length = (2*payload.length+1+w-1)/w := length_blocks ..

/-- The genuine private input operation recovers every prefix marker, digit and padding bit. -/
theorem inputBits_pack {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    TeamPrivateCall.inputBits (pack w payload) =
      frameBits payload ++ List.replicate (padding w payload) false := by
  apply unpack_blocks
  simp only [List.length_append, List.length_replicate, frame_length, padding]
  have h := (room hw payload).1
  omega

/-- On the actual word burst the fixed parser consumes the input, leaves the ordered
payload in the destination, and takes at most three steps per input bit. -/
theorem decode_packed {K : Type} [DecidableEq K] {src dst : K} (different : src ≠ dst)
    {w : ℕ} (hw : 0 < w) (payload : List Bool) (s : VPVNP.RAMTape.Stacks K)
    (input : s src = TeamPrivateCall.inputBits (pack w payload)) (empty : s dst = []) :
    ∃ t ≤ 3*((pack w payload).length*w), (decode src dst).Runs t s
      (Function.update (Function.update s src []) dst payload) := by
  refine ⟨_,?_,decode_run different payload (padding w payload) s (input.trans (inputBits_pack hw payload)) empty⟩
  have n := TeamPrivateCall.inputBits_length (pack w payload)
  rw [inputBits_pack hw, List.length_append, frame_length, List.length_replicate] at n
  omega

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPrivateBudget.lean
section

/-! # Private cell input and execution bounds at the physical word interface

The expanded incidence weight and the delivered input bits have different exponents in
Proposition 7.2. A quadratic contribution in the incidence weight still fits the private
input allowance. Fixed polynomial costs in binary index lengths are absorbed by the choice
of the batch exponent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales RoutingISA

/-- A nonempty word width uses at most one physical word per framed input bit. -/
theorem packed_words_le_framed {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    (CompactFrame.pack w payload).length ≤ 2*payload.length+1 := by
  rw [CompactFrame.length_pack, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw]
  let l := 2*payload.length+1
  change l+w-1 < l.succ*w
  have := Nat.mul_le_mul_left l (show 1 ≤ w from hw)
  rw [Nat.mul_one] at this
  rw [Nat.succ_mul]
  omega

private theorem logWidth_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have h : 2 ≤ 2*(n:ℝ)*r := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    nlinarith
  have : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr h
  have hceil : (1:ℝ) ≤ logWidth r n := this.trans (Nat.le_ceil _)
  exact_mod_cast hceil

private theorem compact_scale {M E n : ℕ} (hn : 1 ≤ n) (hM : M ≤ width n (1/5))
    (hE : E ≤ width n (1/4)) :
    ((M:ℝ)+1)^2+E+1 ≤ 6*(n:ℝ)^(2/5:ℝ) ∧
      ((M:ℝ)+E+1)^96 ≤ 3^96*(n:ℝ)^(24:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hm : (M:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (Nat.cast_le.mpr hM).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have he : (E:ℝ) ≤ (n:ℝ)^(1/4:ℝ) :=
    (Nat.cast_le.mpr hE).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/5)
  have h25 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/5:ℝ) ≤ 1/4)
  have h40 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/4:ℝ) ≤ 2/5)
  constructor
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+1)
      (show (M:ℝ)+1 ≤ 2*(n:ℝ)^(1/5:ℝ) by linarith) 2
    rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/5:ℝ)) 2, ← Real.rpow_mul hnpos.le] at h
    norm_num at h
    linarith
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+E+1)
      (show (M:ℝ)+E+1 ≤ 3*(n:ℝ)^(1/4:ℝ) by linarith) 96
    rwa [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/4:ℝ)) 96, ← Real.rpow_mul hnpos.le,
      show (1/4:ℝ)*(96:ℕ) = 24 by norm_num] at h

/-- One batch exponent works for every fixed coefficient. The work input includes generation,
the final reversal of the bytecode, and the interpreter. The conclusion accounts for the
framed word decoder and the factor of two for native tape steps as well. -/
theorem eventually_private_budget (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) →
      0 < w → w ≤ n → ∀ (payload : List Bool) (work : ℕ),
      payload.length ≤ A*((M+1)^2+E+1)*(logWidth r n+1)^D →
      work ≤ A*(M+E+1)^96*(logWidth r n+1)^D →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w)+work) ≤ n^25 := by
  obtain ⟨ω,hω,hp⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/100)
  refine ⟨ω,hω,fun A => ?_⟩
  let c : ℝ := A*2^D
  have hs := eventually_rpow_gap (by norm_num : (2/5:ℝ)+1/100 < 1/2) (12*c+1)
  have ht := eventually_rpow_gap (by norm_num : (24:ℝ)+1/100 < 25) (6+2*c*3^96)
  filter_upwards [hp,hs,ht,eventually_ge_atTop 1] with n hp hs ht hn
  intro r M E w hr hrω hM hE hw hwn payload work hpayload hwork
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hl : (1:ℝ) ≤ logWidth r n := by exact_mod_cast logWidth_pos hn hr
  have hlog : ((logWidth r n:ℝ)+1)^D ≤ 2^D*(n:ℝ)^(1/100:ℝ) := by
    calc _ ≤ (2*(logWidth r n:ℝ))^D := pow_le_pow_left₀ (by positivity) (by linarith) _
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hp r hr hrω) (by positivity)
  obtain ⟨hcompact,hrun⟩ := compact_scale hn hM hE
  have hpl : (payload.length:ℝ) ≤ (A:ℝ)*(((M:ℝ)+1)^2+E+1)*((logWidth r n:ℝ)+1)^D := by
    exact_mod_cast hpayload
  have hc : (payload.length:ℝ) ≤ 6*c*(n:ℝ)^((2/5:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(6*(n:ℝ)^(2/5:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hpl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwds : (CompactFrame.pack w payload).length ≤ width n (1/2) := by
    apply (packed_words_le_framed hw payload).trans (Nat.le_floor ?_)
    push_cast
    have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 2/5+1/100)
    linarith only [hc,hs,h1]
  refine ⟨hwds,?_⟩
  have hwds' : (CompactFrame.pack w payload).length ≤ n := by
    apply hwds.trans
    have := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ) ≤ 1))
    simpa only [width, Real.rpow_one, Nat.floor_natCast] using this
  have hwl : (work:ℝ) ≤ (A:ℝ)*((M:ℝ)+E+1)^96*((logWidth r n:ℝ)+1)^D := by exact_mod_cast hwork
  have hc' : (work:ℝ) ≤ c*3^96*(n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(3^96*(n:ℝ)^(24:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hwl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwords : ((CompactFrame.pack w payload).length:ℝ)*w ≤ (n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (n:ℝ)^2 := by rw [pow_two]; exact mul_le_mul (Nat.cast_le.mpr hwds')
                                                (Nat.cast_le.mpr hwn) (by positivity) (by positivity)
         _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  rw [show (25:ℝ) = (25:ℕ) by norm_num, Real.rpow_natCast] at ht
  exact_mod_cast (show (2:ℝ)*(3*(((CompactFrame.pack w payload).length:ℝ)*w)+work) ≤ (n:ℝ)^25 by
    linarith only [ht,hwords,hc'])

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactWriteBits.lean
section

/-! # Individual bits of the packed cell descriptor

Even positions before the terminator contain one tags, and odd positions hold
the payload bits. At and beyond the terminator the stream is all zero. Reading
a bit by its word quotient and little-endian remainder gives this same stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM

/-- The infinite zero extension of the terminated bit frame. -/
def letter (xs : List Bool) (j : ℕ) : Bool := (frameBits xs)[j]?.getD false

/-- The word containing bit address `j`, with zero beyond the packed array. -/
def atWord (w : ℕ) (xs : List Bool) (j : ℕ) : Word w := ((pack w xs)[j/w]?).getD 0

private theorem letter_cons (b : Bool) (xs : List Bool) (j : ℕ) :
    letter (b :: xs) (j+2) = letter xs j := rfl

/-- Each payload digit starts with a one tag. -/
theorem letter_tag (xs : List Bool) {i : ℕ} (hi : i < xs.length) : letter xs (2*i) = true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i => rw [Nat.mul_succ, letter_cons, ih (by simpa using hi)]

/-- Immediately after its tag comes the original payload digit. -/
theorem letter_data (xs : List Bool) {i : ℕ} (hi : i < xs.length) : letter xs (2*i+1) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 2*(i+1)+1 = (2*i+1)+2 by omega, letter_cons]
      exact ih (by simpa using hi)

/-- The terminator and all remaining positions are zero. -/
theorem letter_end (xs : List Bool) {j : ℕ} (hj : 2*xs.length ≤ j) : letter xs j = false := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    exact (letter_cons b xs k).trans (ih (by omega))

private theorem input_bit {w : ℕ} (words : List (Word w)) (row col : ℕ) (hc : col < w) :
    (TeamPrivateCall.inputBits words)[row*w+col]?.getD false = (words[row]?.getD 0).val.testBit col := by
  induction words generalizing row with
  | nil => simp [TeamPrivateCall.inputBits]
  | cons x xs ih =>
    change ((List.ofFn (fun i : Fin w => x.val.testBit i.val)) ++ TeamPrivateCall.inputBits xs)[row*w+col]?.getD false = _
    cases row with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some]
      rw [List.getElem?_append_left (by simpa using hc)]
      simp [hc]
    | succ row =>
      rw [Nat.succ_mul, List.getElem?_append_right (by simp; omega), List.length_ofFn,
        show row*w+w+col-w = row*w+col by omega]
      exact ih row

private theorem padded_letter (xs : List Bool) (pad j : ℕ) :
    (frameBits xs ++ List.replicate pad false)[j]?.getD false = letter xs j := by
  by_cases h : j < (frameBits xs).length
  · exact congrArg (fun o => o.getD false) (List.getElem?_append_left h)
  · have hz : (frameBits xs)[j]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by omega), letter, hz, List.getElem?_replicate]
    split <;> rfl

/-- Row and lane addressing reads the corresponding position of the original frame. -/
theorem packed_word_bit {w : ℕ} (hw : 0 < w) (xs : List Bool) (row col : ℕ) (hc : col < w) :
    (((pack w xs)[row]?).getD 0).val.testBit col = letter xs (row*w+col) := by
  rw [← input_bit _ row col hc, inputBits_pack hw, padded_letter]

/-- Quotient and remainder select the actual word and the little-endian lane. -/
theorem atWord_bit {w : ℕ} (hw : 0 < w) (xs : List Bool) (j : ℕ) :
    (atWord w xs j).val.testBit (j%w) = letter xs j := by
  rw [atWord, packed_word_bit hw xs (j/w) (j%w) (Nat.mod_lt j hw),
    Nat.mul_comm (j/w), Nat.div_add_mod]

/-- The packed interval includes the word holding the terminator, even at a word boundary. -/
theorem wordCount_terminator {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    wordCount w xs = (2*xs.length)/w + 1 := by
  unfold wordCount
  rw [show 2*xs.length+1+w-1 = 2*xs.length+w by omega, Nat.add_div_right _ hw]

/-- Every data and tag position, as well as the terminator, has a word in the array. -/
theorem word_in_range {w : ℕ} (hw : 0 < w) (xs : List Bool) (j : ℕ) (hj : j ≤ 2*xs.length) :
    j/w < (pack w xs).length := by
  rw [length_pack, ← wordCount, wordCount_terminator hw]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right hj)

/-- No high bits of the final word need writing. At a word boundary this says
the entire last word, containing the terminator and padding, is zero. -/
theorem last_partial {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    (atWord w xs (2*xs.length)).val % 2^(2*xs.length%w) = (atWord w xs (2*xs.length)).val := by
  apply Nat.mod_eq_of_lt
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases lane : i < w
  · rw [atWord, packed_word_bit hw xs _ _ lane]
    apply letter_end
    have h := Nat.div_add_mod (2*xs.length) w
    rw [Nat.mul_comm] at h
    omega
  · apply Nat.testBit_lt_two_pow
    exact (atWord w xs (2*xs.length)).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactWriteLoop.lean
section

/-!
# Reading a payload word and writing its two framed bits

The native iteration checks that the word read from shared memory is a Boolean
digit, emits a tag and that digit, and advances its source index. Disjoint
source and output intervals keep earlier stores from changing the next read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM

/-- Natural values of the target packed words, extended by zero. -/
def targetWords (w : ℕ) (xs : List Bool) (k : ℕ) : ℕ := (((CompactFrame.pack w xs)[k]?).getD 0).val

/-- One Boolean-valued source word for each payload digit, in input order. -/
def Source {w : ℕ} (original : Memory w) (src : ℕ) (xs : List Bool) : Prop :=
  ∀ i (hi : i < xs.length), (original (src+i)).val = xs[i].toNat

/-- The half-open source and destination intervals are separated in either order. -/
def Disjoint (src n dst count : ℕ) : Prop := src+n ≤ dst ∨ dst+count ≤ src

private def readDigit : List Code :=
  [.binary .add 12 3 6, .load 11 12, .ifEq 11 0 .nop (requireEq 11 1)]

private def writeDigit : List Code := [emit 1, emit 11, .binary .add 6 6 1]

private theorem read_run {w src dst i : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (xs : List Bool) (original : Memory w) (hw : 0 < w)
    (hi : i < xs.length) (source : Source original src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (h : Ready w src xs.length dst i (.ofWords s m))
    (a : At w dst (targetWords w xs) (readings original) (2*i) (.ofWords s m)) :
    BoundedRun pub macros (.block readDigit) s m (Code.block readDigit).slots (fun z =>
      Ready w src xs.length dst i z ∧ At w dst (targetWords w xs) (readings original) (2*i) z ∧
        z.reg 11 = xs[i].toNat) := by
  let z := NatState.ofWords s m
  let env := readings pub
  have fit : src+i < 2^w := by omega
  have outside : ¬ (dst ≤ src+i ∧ src+i-dst < (2*i)/w) := by
    have bound := CompactFrame.word_in_range hw xs (2*i) (by omega)
    rcases separate with left | right <;> omega
  have bit : z.mem (src+i) = xs[i].toNat := by
    change (NatState.ofWords s m).mem (src+i) = _
    rw [a.memory, image, ite_eq_right outside]
    exact source i hi
  have hz : z.reg 0 = 0 := h.zero
  have ho : z.reg 1 = 1 := h.one
  have hs : z.reg 3 = src := h.source
  have hi' : z.reg 6 = i := h.index
  let result : NatState := ⟨Function.update (Function.update z.reg 12 (src+i)) 11 xs[i].toNat, z.mem⟩
  have spec : (Code.block readDigit).fixedSafe w env z ∧ (Code.block readDigit).fixedEval env z = result := by
    cases hb : xs[i] <;> simp (config := {decide := true}) [readDigit, Code.block, requireEq,
      Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
      hz, ho, hs, hi', fit, bit, hb, result]
  apply (Code.runFixed (.block readDigit) pub macros s m spec.1).mono le_rfl
  rintro _ rfl
  change Ready w src xs.length dst i ((Code.block readDigit).fixedEval env z) ∧ _
  rw [spec.2]
  constructor
  · constructor <;> simp (config := {decide := true}) [result, h.zero, h.one, h.width, h.source,
      h.length, h.destination, h.index, z]
  · constructor
    · constructor <;> simp (config := {decide := true}) [result, z, a.address, a.used, a.value, a.place, a.memory]
    · simp [result]

private theorem increment_run {w src n dst i j : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (words original : ℕ → ℕ) (more : i < n)
    (h : Ready w src n dst i (.ofWords s m)) (a : At w dst words original j (.ofWords s m)) :
    BoundedRun pub macros (.binary .add 6 6 1) s m (Code.binary .add 6 6 1).slots
      (fun z => Ready w src n dst (i+1) z ∧ At w dst words original j z) := by
  have fit := h.length.symm.trans_lt (s 4).isLt
  have safe : (Code.binary .add 6 6 1).fixedSafe w (readings pub) (.ofWords s m) := by
    change (NatState.ofWords s m).reg 6 + (NatState.ofWords s m).reg 1 < 2^w
    rw [h.index, h.one]
    omega
  apply (Code.runFixed _ pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor <;> simp (config := {decide := true}) [Code.fixedEval, Code.evalNat, addressOp,
      h.zero, h.one, h.width, h.source, h.length, h.destination, h.index]
  · constructor <;> simp (config := {decide := true}) [Code.fixedEval, Code.evalNat,
      a.address, a.used, a.value, a.place, a.memory]

/-- One physical loop iteration reads a genuine source digit and emits its
presence tag followed by its value. The exact packed-word prefix and register
invariants advance by two bits and one input word. -/
theorem step_run {w src dst i : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (xs : List Bool) (original : Memory w)
    (hw : 0 < w) (hi : i < xs.length) (source : Source original src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w)
    (h : Ready w src xs.length dst i (.ofWords s m))
    (a : At w dst (targetWords w xs) (readings original) (2*i) (.ofWords s m)) :
    BoundedRun pub macros step s m step.slots (fun z =>
      Ready w src xs.length dst (i+1) z ∧ At w dst (targetWords w xs) (readings original) (2*(i+1)) z) := by
  let words := targetWords w xs
  have fits (k : ℕ) : words k < 2^w := (((CompactFrame.pack w xs)[k]?).getD 0).isLt
  have room (j : ℕ) (hj : j ≤ 2*xs.length) : dst+j/w < 2^w := by
    have bound := CompactFrame.word_in_range hw xs j hj
    omega
  have bits (j : ℕ) : (words (j/w)).testBit (j%w) = CompactFrame.letter xs j :=
    CompactFrame.atWord_bit hw xs j
  let read := read_run (pub := pub) (macros := macros) xs original hw hi source separate srcFit h a
  have next (u : Bank w) (mu : Memory w) (hu : Ready w src xs.length dst i (.ofWords u mu))
      (au : At w dst words (readings original) (2*i) (.ofWords u mu)) (data : (u 11).val = xs[i].toNat) :
      BoundedRun pub macros (.block writeDigit) u mu (Code.block writeDigit).slots (fun z =>
        Ready w src xs.length dst (i+1) z ∧ At w dst words (readings original) (2*(i+1)) z) := by
    have tag : (u 1).val = ((words ((2*i)/w)).testBit ((2*i)%w)).toNat := by
      rw [bits, CompactFrame.letter_tag xs hi]
      exact hu.one
    apply (emit_run (pub := pub) (macros := macros) 1 words _ hw (fits _) (room _ (by omega)) hu au tag).seq
    rintro v mv ⟨hv, av, saved⟩
    have digit : (v 11).val = ((words ((2*i+1)/w)).testBit ((2*i+1)%w)).toNat := by
      rw [bits, CompactFrame.letter_data xs hi]
      exact saved.trans data
    apply (emit_run (pub := pub) (macros := macros) 11 words _ hw (fits _) (room _ (by omega)) hv av digit).seq
    rintro b mb ⟨hb, ab, _⟩
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    exact increment_run words _ hi hb ab
  obtain ⟨es, t, mt, run, bound, post⟩ := read.seq (fun u mu hr => next u mu hr.1 hr.2.1 hr.2.2)
  exact ⟨es, t, mt, (Runs.block_append_iff (a := readDigit) (b := writeDigit) (by decide) (by decide)).2 run,
    bound, post⟩

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketFinishCount.lean
section

/-! # Computing a packed descriptor's burst length in fixed-width registers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM

private theorem length_pack_split {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    (CompactFrame.pack w xs).length = xs.length / w + xs.length / w + 1 +
      (if xs.length % w < w - xs.length % w then 0 else 1) := by
  rw [CompactFrame.length_pack, show 2 * xs.length + 1 + w - 1 = xs.length + xs.length + w by omega,
    Nat.add_div_right _ hw]
  have rem := Nat.mod_lt xs.length hw
  by_cases carry : xs.length % w < w - xs.length % w
  · rw [ite_eq_left carry, Nat.add_div_eq_of_add_mod_lt (by omega : xs.length % w + xs.length % w < w)]
  · rw [ite_eq_right carry, Nat.add_div_eq_of_le_mod_add_mod (by omega : w ≤ xs.length % w + xs.length % w) hw]

/-- Count the framed words by doubling the quotient of the payload length and comparing
the remainder with its complement. The full framed bit length need never fit in a register. -/
def countBurst : Code := .block [.constant 1 1, .binary .div 15 4 2, .binary .mod 16 4 2,
  .binary .sub 17 2 16, .binary .add 15 15 15, .binary .add 15 15 1,
  .ifLt 16 17 .nop (.binary .add 15 15 1)]

/-- The native counter returns the packed length while preserving the burst base and memory.
Only the final length must fit, even if twice the original bit length overflows. -/
theorem countBurst_run {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (payload : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (length : readings s 4 = payload.length)
    (fit : (CompactFrame.pack w payload).length < 2^w) :
    BoundedRun pub macros countBurst s m 9 (fun z =>
      z.reg 15 = (CompactFrame.pack w payload).length ∧ z.reg 5 = readings s 5 ∧ z.mem = readings m) := by
  rw [length_pack_split hw] at fit ⊢
  have one := Nat.one_lt_two_pow hw.ne'
  have rem := Nat.mod_lt payload.length hw
  by_cases carry : payload.length % w < w - payload.length % w <;>
    simp only [carry, ↓reduceIte, Nat.add_zero] at fit ⊢
  all_goals
    have safe : countBurst.fixedSafe w (readings pub) (.ofWords s m) := by
      simp (config := {decide := true}) [countBurst, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, NatState.ofWords, length, width, carry]
      omega
    apply (countBurst.runFixed pub macros s m safe).mono le_rfl
    rintro _ rfl
    simp (config := {decide := true}) [countBurst, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, length, width, carry]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAExternalBank.lean
section

/-!
# Seeding a cell's actual external assignment bank

The incoming boundary, delivery and subtotal bits occur in address order in the cell's
external bank. A fixed literal command for each bit, emitted in reverse order, places
that bank in precisely the state expected by the private assignment checker. This
initialization makes no nondeterministic choices and contributes positive sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellSparse CellMacro CellMacro.Generator

/-- Emit literal pushes in the specified chronological order, then enter the body. -/
def pushLiterals : List Bool → Stmt → Stmt
  | [], s => s
  | b :: bs, s => .seq (.fixed (.literal b)) (pushLiterals bs s)

/-- Install an address-ordered external stack before the private-cell body starts. -/
def withExternal (external : List Bool) (body : Stmt) : Stmt := pushLiterals external.reverse body

/-- The physical command encoding of one fixed literal. Its only varying digit is at offset ten. -/
def literalRecord (b : Bool) : List Bool :=
  [true,false,false,false,false,false,false,false,false,false,b,true]

/-- Chronological compact literal records supplied to the private generator by the outer team. -/
def externalRecords (external : List Bool) : List Bool := external.reverse.flatMap literalRecord

private theorem serialized_push (d : ℕ) (bits : List Bool) (s : Stmt) :
    serialized d (pushLiterals bits s) = bits.flatMap literalRecord ++ serialized d s := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    change literalRecord b ++ serialized d (pushLiterals bits s) = _
    rw [ih, List.flatMap_cons, List.append_assoc]

/-- Serialization stores the private directory body once after the ordered external records. -/
theorem serialized_withExternal (d : ℕ) (external : List Bool) (s : Stmt) :
    serialized d (withExternal external s) = externalRecords external ++ serialized d s :=
  serialized_push ..

private theorem length_literalRecords (bits : List Bool) :
    (bits.flatMap literalRecord).length = 12*bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
    exact Nat.add_comm 12 _

/-- Adding one external assignment bit costs twelve bits in the compact descriptor. -/
theorem length_externalRecords (external : List Bool) : (externalRecords external).length = 12*external.length := by
  rw [externalRecords, length_literalRecords, List.length_reverse]

/-- The actual expansion emits one chronological literal instruction per specified bit. -/
theorem expand_push (bits : List Bool) (s : Stmt) (env : List ℕ) :
    (pushLiterals bits s).expand env = bits.map Op.literal ++ s.expand env := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [pushLiterals,Stmt.expand,ih]

private theorem value_literal_stack (bits : List Bool) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (bits.map Op.literal ++ ops) f bank = value ops f (bits.reverse ++ bank) := by
  induction bits generalizing bank with
  | nil => rfl
  | cons b bits ih => simp [value, Op.effect, ih]

/-- The literal records reconstruct the specified bank without changing either Boolean flag. -/
theorem value_withExternal (external : List Bool) (s : Stmt) (env : List ℕ) (f : Flags) :
    value ((withExternal external s).expand env) f [] = value (s.expand env) f external := by
  rw [withExternal,expand_push,value_literal_stack,List.reverse_reverse,List.append_nil]

/-- The actual seeded sparse cell computes the sum over its private assignments, retaining
the exact supplied boundary values at their original offsets. -/
theorem value_external_directory (D : Directory) (privateWires : ℕ) (external : List Bool) (env : List ℕ) :
    value ((withExternal external (D.program privateWires)).expand env) ⟨true,false⟩ [] =
      ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  rw [value_withExternal, D.value_program]

private theorem fits_push (bits : List Bool) (s : Stmt) (d h : ℕ) :
    (pushLiterals bits s).FitsDepth d h ↔ s.FitsDepth d h := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [pushLiterals,Stmt.FitsDepth,ih]

/-- Literal commands consume no address or lexical depth of the fixed interpreter. -/
theorem fits_withExternal (external : List Bool) (s : Stmt) (d h : ℕ) :
    (withExternal external s).FitsDepth d h ↔ s.FitsDepth d h := fits_push ..

private theorem ticks_push (bits : List Bool) (s : Stmt) (cl : Clocks) (d : ℕ) (env : List ℕ) :
    scanCost (jobs cl d (pushLiterals bits s) env) = 104*bits.length + scanCost (jobs cl d s env) := by
  induction bits with
  | nil => simp [pushLiterals]
  | cons b bits ih =>
    change 104 + ((jobs cl d (pushLiterals bits s) env).map _).sum + 1 = _
    change _ = 104*(bits.length+1) + _
    rw [Nat.mul_succ]
    change ((jobs cl d (pushLiterals bits s) env).map _).sum + 1 = _ at ih
    omega

/-- A literal row costs exactly 104 elementary steps in the generator's scan allowance. -/
theorem scanCost_withExternal (external : List Bool) (s : Stmt) (cl : Clocks) (d : ℕ) (env : List ℕ) :
    scanCost (jobs cl d (withExternal external s) env) = 104*external.length + scanCost (jobs cl d s env) := by
  rw [withExternal,ticks_push,List.length_reverse]

private theorem byte_push (bits : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((pushLiterals bits s).expand env)).length =
        2*bits.length + (stream (s.expand env)).length ∧
      budget ((pushLiterals bits s).expand env) = 3*bits.length + budget (s.expand env) := by
  induction bits with
  | nil => simp [pushLiterals]
  | cons b bits ih =>
    obtain ⟨x,y⟩ := ih
    change ((Op.literal b).bits ++ stream ((pushLiterals bits s).expand env)).length = _ ∧
      (3+(((pushLiterals bits s).expand env).map Op.ticks).sum)+2 = _
    rw [List.length_append, show (Op.literal b).bits.length = 2 from rfl, List.length_cons]
    change (((pushLiterals bits s).expand env).map Op.ticks).sum+2 = _ at y
    omega

/-- Two emitted bits and three interpreter ticks suffice for each supplied external bit. -/
theorem byteCosts_withExternal (external : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((withExternal external s).expand env)).length =
        2*external.length + (stream (s.expand env)).length ∧
      budget ((withExternal external s).expand env) = 3*external.length + budget (s.expand env) := by
  simpa only [withExternal, List.length_reverse] using byte_push external.reverse s env

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellProfileTermFold.lean
section

/-! # The two passes emitting a right fold of Boolean cell terms

Each operand is written at its actual temporary-stack offset in the forward pass.
The terminal literal and one fixed NAND fragment per operand finish the fold.
The identity applies to the framed stream consumed by the private generator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.TermFold

open CellMacro CellMacro.Generator

/-- The Boolean operator used by a right fold. -/
def join (disj : Bool) : Term → Term → Term := if disj then .or else .and

/-- Bytes following each left operand in the forward pass. -/
def between (depth : ℕ) (disj : Bool) : List Bool :=
  if disj then serialized depth flip else []

/-- Bytes returning from a right operand to its caller. -/
def finish (depth : ℕ) (disj : Bool) : List Bool :=
  if disj then serialized depth flip ++ serialized depth (.fixed .nand)
  else serialized depth (.fixed .nand) ++ serialized depth flip

private theorem emit_join (depth tmp : ℕ) (disj : Bool) (a b : Term) :
    serialized depth ((join disj a b).emit tmp) =
      (serialized depth (a.emit tmp) ++ between depth disj) ++
        serialized depth (b.emit (tmp+1)) ++ finish depth disj := by
  cases disj <;>
    simp only [join, between, finish, Bool.false_eq_true, ↓reduceIte, Term.emit,
      sequence, List.foldr_cons, List.foldr_nil, serialized, wire, records_append,
      records, List.append_nil, List.append_assoc]

private theorem emit_range' (depth tmp start count : ℕ) (disj terminal : Bool) (f : ℕ → Term) :
    serialized depth ((((List.range' start count).map f).foldr (join disj)
      (.lit terminal)).emit (tmp+start)) =
    (List.range' start count).flatMap (fun i =>
      serialized depth ((f i).emit (tmp+i)) ++ between depth disj) ++
    serialized depth (.fixed (.literal terminal)) ++
    (List.range count).flatMap (fun _ => finish depth disj) := by
  induction count generalizing start with
  | zero => simp [Term.emit]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.foldr_cons, emit_join]
    rw [Nat.add_assoc, ih, List.flatMap_cons, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Exact serialization as two flat maps; the depth of the fold does not duplicate
any previously emitted partial word. -/
theorem emit_range (depth tmp count : ℕ) (disj terminal : Bool) (f : ℕ → Term) :
    serialized depth ((((List.range count).map f).foldr (join disj)
      (.lit terminal)).emit tmp) =
    (List.range count).flatMap (fun i =>
      serialized depth ((f i).emit (tmp+i)) ++ between depth disj) ++
    serialized depth (.fixed (.literal terminal)) ++
    (List.range count).flatMap (fun _ => finish depth disj) := by
  simpa only [← List.range_eq_range',Nat.add_zero] using emit_range' depth tmp 0 count disj terminal f

private theorem wordIs_range' (start count j : ℕ) (a : ℕ → NatExpr) :
    wordIs ((List.range' start count).map a) (j >>> start) =
    ((List.range' start count).map (fun i => (Term.wire (a i)).equal (.lit (j.testBit i)))).foldr
      Term.and (.lit (decide (j >>> (start+count) = 0))) := by
  induction count generalizing start with
  | zero => simp [wordIs]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, List.foldr_cons, wordIs]
    have hd : (j >>> start)/2 = j >>> (start+1) := by
      rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (j >>> start)]
    rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero, hd, ih]
    rw [show start+1+n = start+(n+1) by omega]

/-- Word equality is the right fold of the actual digit tests. Its terminal bit
rejects any remaining high digits, including when the declared width is zero. -/
theorem wordIs_range (count j : ℕ) (a : ℕ → NatExpr) :
    wordIs ((List.range count).map a) j =
    ((List.range count).map (fun i => (Term.wire (a i)).equal (.lit (j.testBit i)))).foldr
      Term.and (.lit (decide (j.size ≤ count))) := by
  have hz : j >>> count = 0 ↔ j.size ≤ count := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity), Nat.size_le]
  simpa only [← List.range_eq_range', Nat.shiftRight_zero, Nat.zero_add,hz] using
    wordIs_range' 0 count j a

end CellSparse.Packet.TermFold

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellAddressPhysical.lean
section

/-! # The batched address scan on the actual adaptive network

A positive-width row in the scan is either a real internal cable, one real site
staging slab, one crossing incidence, or one external port. Zero-width holes
and markers contribute no slots. Site ownership is read through the actual
sparse pointers of the public input, including pointers that change between epochs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddressCircuit CellAddresses ParseBatchSort Function
open private endRow from OAI.Computability.BorderVNP.DiagonalPostInputMap
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Sparse raw input fields for the given branch, with zero widths in all unused rows. -/
structure Represents (x : σ → Bool) : Prop where
  /-- A placed site stores its current cell. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Each live source pointer names the actual source. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Each live destination pointer names the actual destination. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- A live port names the site to which it is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- The physical cable width register. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- The per-site staging width. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- The port width register. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Reserved cable holes have no live lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Reserved site holes have no staging words. -/
  stageHole : ∀ i, i ∉ Set.range siteID → value (x ∘ F.auxWidth i) = 0
  /-- Reserved port holes have no supplied bits. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

variable {x : σ → Bool}

private theorem srcKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inl (edgeID e))) = (F.cells (cell (N.src e))).val :=
  (labels_value F x _ _ (h.src e)).trans (h.owner _)

private theorem dstKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inr (edgeID e))) = (F.cells (cell (N.dst e))).val :=
  (labels_value F x _ _ (h.dst e)).trans (h.owner _)

private theorem portKey (h : Represents N cell aux siteID edgeID portID F x) (p : P) :
    (data F x).loc (.inr (portID p)) = (F.cells (cell (N.attach p))).val :=
  (labels_value F x _ _ (h.attach p)).trans (h.owner _)

variable (c : Fin C)

/-- The three kinds of live local word, ordered by their region in the bank. -/
abbrev Local := (N.InsideEdge cell c ⊕ {v : N.Site // cell v = c}) ⊕ Supplied N cell c

/-- The physical bit width of a local row. -/
def localWidth : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (fun e => N.width e.val) (fun v => aux v.val)) (suppliedWidth N cell c)

/-- Every local row occurs once in the static sparse address circuit. -/
noncomputable def localRow : Local N cell c ↪ Row s m n C :=
  (((((Embedding.subtype _).trans edgeID).trans Embedding.inl).sumMap
    (((Embedding.subtype _).trans siteID).trans Embedding.inl)).sumMap
    (((endRow N cell c edgeID).sumMap ((Embedding.subtype _).trans portID)).trans Embedding.inl))

omit [Fintype σ] in
private theorem code_ne {u v : Fin C} (hn : u ≠ v) : (F.cells u).val ≠ (F.cells v).val :=
  fun h => hn (F.cells.injective (Fin.ext h))

private theorem sourceRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) = c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inl (edgeID e.val.val)))) := by
  simp [localRow,endRow,hs]

private theorem destRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) ≠ c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inr (edgeID e.val.val)))) := by
  simp [localRow,endRow,hs]

private theorem row_key_width (h : Represents N cell aux siteID edgeID portID F x) (u : Local N cell c) :
    (data F x).address (fun v => (F.cells v).val) (localRow N cell siteID edgeID portID c u) = (F.cells c).val ∧
    (data F x).weight (localRow N cell siteID edgeID portID c u) = localWidth N cell aux c u := by
  rcases u with (e|v) | (e|p)
  · change (data F x).loc (.inl (.inl (edgeID e.val))) = _ ∧
      (if (data F x).loc (.inl (.inl (edgeID e.val))) = (data F x).loc (.inl (.inr (edgeID e.val)))
        then (data F x).edge (edgeID e.val) else 0) = _
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      e.property.1,e.property.2,ite_eq_left rfl]
    exact ⟨rfl,h.edge _⟩
  · exact ⟨(h.owner _).trans (congrArg (fun t => (F.cells t).val) v.property),h.stage _⟩
  · rcases e.property with hs | hd
    · rw [sourceRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hs,h.edge _⟩
    · have hs : cell (N.src e.val.val) ≠ c := fun eqn => e.val.property (eqn.trans hd.symm)
      rw [destRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hd,h.edge _⟩
  · exact ⟨(portKey N cell aux siteID edgeID portID F h _).trans (congrArg (fun t => (F.cells t).val) p.property), h.port _⟩

private theorem covered (h : Represents N cell aux siteID edgeID portID F x) (t : Row s m n C)
    (ht : (data F x).weight t ≠ 0) : ∃ c, t ∈ Set.range (localRow N cell siteID edgeID portID c) := by
  rcases t with ((i|v)|(u|v)) | (((i|i)|p)|v)
  all_goals try (exact (ht rfl).elim)
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact ⟨cell (N.src e),.inl (.inl ⟨e,rfl,eqn.symm⟩),rfl⟩
    · have hn := code_ne F eqn
      exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,hn])).elim
  · have hr : u ∈ Set.range siteID := by
      by_contra hn
      exact ht (h.stageHole u hn)
    obtain ⟨v,rfl⟩ := hr
    exact ⟨cell v,.inl (.inr ⟨v,rfl⟩),rfl⟩
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.src e),.inr (.inl ⟨⟨e,eqn⟩,.inl rfl⟩),?_⟩
      simp [localRow,endRow]
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.dst e),.inr (.inl ⟨⟨e,eqn⟩,.inr rfl⟩),?_⟩
      simp [localRow,endRow,eqn]
  · have hr : p ∈ Set.range portID := by
      by_contra hn
      exact ht (h.portHole p hn)
    obtain ⟨p,rfl⟩ := hr
    exact ⟨cell (N.attach p),.inr (.inr ⟨p,rfl⟩),rfl⟩

variable [Fintype P]

/-- Reindex the circuit's positive-width rows in one cell by the actual network words there. -/
theorem physical_sum (h : Represents N cell aux siteID edgeID portID F x) (pick : Row s m n C → Prop)
    [DecidablePred pick] :
    (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val ∧ pick r
      then (data F x).weight r else 0) =
    ∑ u : Local N cell c, if pick (localRow N cell siteID edgeID portID c u) then localWidth N cell aux c u else 0 := by
  symm
  let row := localRow N cell siteID edgeID portID c
  apply Fintype.sum_of_injective row row.injective
  · intro t hnot
    by_cases hz : (data F x).weight t = 0
    · simp [hz]
    obtain ⟨c',u,rfl⟩ := covered N cell aux siteID edgeID portID F h t hz
    have hne : c' ≠ c := fun he => by subst c'; exact hnot ⟨u,rfl⟩
    have hk := (row_key_width N cell aux siteID edgeID portID F c' h u).1
    simp [hk, code_ne F hne]
  · intro u
    obtain ⟨hk,hw⟩ := row_key_width N cell aux siteID edgeID portID F c h u
    simp [row,hk,hw]

/-- Total bit count in the compact cell stack, before any padding. -/
theorem sum_width : (∑ u : Local N cell c, localWidth N cell aux c u) =
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  simp only [guessedSize,siteSize,suppliedSize,Fintype.sum_sum_type,localWidth,Sum.elim_inl,Sum.elim_inr]
  congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The actual scan computes the prefix of the compact physical bits in this cell.
Only the capacity of the actual live cell banks has to fit the machine word. -/
theorem physical_prefix (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (r : Row s m n C) (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      ∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
        then localWidth N cell aux c u else 0 := by
  have hf (t : ℕ) : (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = t
      then (data F x).weight r else 0) < 2^w := by
    by_cases hn : ∃ c, (F.cells c).val = t
    · obtain ⟨v,rfl⟩ := hn
      have heq := physical_sum N cell aux siteID edgeID portID F v h (fun _ => True)
      simp only [and_true,ite_true,sum_width] at heq
      rw [heq]
      exact fit v
    · have zero (r : Row s m n C) :
          (if (data F x).address (fun v => (F.cells v).val) r = t then (data F x).weight r else 0) = 0 := by
        by_cases hz : (data F x).weight r = 0
        · simp [hz]
        obtain ⟨v,u,rfl⟩ := covered N cell aux siteID edgeID portID F h r hz
        simp [(row_key_width N cell aux siteID edgeID portID F v h u).1,show (F.cells v).val ≠ t from fun hh => hn ⟨v,hh⟩]
      simp [zero]
  rw [frame_value F x hf,hr]
  exact physical_sum N cell aux siteID edgeID portID F c h (fun t => order s m n C t < order s m n C r)

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellAddressStarts.lean
section

/-! # Public prefix words are the compact absolute bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddresses CellAddressCircuit ParseBatchSort Function

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) (c : Fin C)

omit [Fintype P] in
private theorem guessOrd (e : N.InsideEdge cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inl e)))).val = (edgeID e.val).val := rfl

omit [Fintype P] in
private theorem siteOrd (v : {v : N.Site // cell v = c}) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inr v)))).val =
      (m+C)+(siteID v.val).val := rfl

omit [Fintype P] in
private theorem suppliedOrd (u : Supplied N cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inr u))).val =
      ((m+C)+(s+C)) + suppliedRow N cell c edgeID portID u := by cases u <;> rfl

/-- Canonical address of a private wire, site staging slab, or supplied word. -/
noncomputable def absolute : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (CellSlabs.start (guessedRow N cell c edgeID) (fun e => N.width e.val))
    (siteBase N cell c siteID aux))
    (fun u => externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u)

private theorem prefix_eq (r : Row s m n C) :
    (∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
      then localWidth N cell aux c u else 0) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fin.lt_def,guessOrd,siteOrd,suppliedOrd,localWidth,Sum.elim_inl,Sum.elim_inr]

private theorem prior (r : Row s m n C) {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) :=
  (physical_prefix N cell aux siteID edgeID portID F c h fit r hr).trans (prefix_eq N cell aux siteID edgeID portID c r)

omit [Fintype P] in
private theorem supplyBound (u : Supplied N cell c) : suppliedRow N cell c edgeID portID u < (m+m)+n := by
  unfold suppliedRow
  exact Fin.isLt _

variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit in
/-- Every live physical wire, site and port receives its exact absolute bank start. -/
theorem frame_absolute (u : Local N cell c) :
    value (fun j => (frame F).eval x (localRow N cell siteID edgeID portID c u,j)) =
      absolute N cell aux siteID edgeID portID c u := by
  rw [prior N cell aux siteID edgeID portID F c _ h fit (row_key_width N cell aux siteID edgeID portID F c h u).1]
  rcases u with (e|v)|p
  · rw [guessOrd]
    have noSite (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    simp only [noSite,noSup,ite_false,Finset.sum_const_zero,add_zero]
    rfl
  · rw [siteOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < (m+C)+(siteID v.val).val := by have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (m+C)+(siteID v.val).val := by
      have := (siteID v.val).isLt; omega
    simp only [old,ite_true,noSup,ite_false,Finset.sum_const_zero,add_zero,Nat.add_lt_add_iff_left]
    change _ = guessedSize N cell c + _
    congr 1
    · exact congrArg (fun t => Finset.sum t _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    · unfold CellSlabs.start
      apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro t _
      rfl
  · rw [suppliedOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (siteID v.val).isLt; omega
    simp only [old,vs,ite_true,Nat.add_lt_add_iff_left,absolute,Sum.elim_inr,externalBase,CellSlabs.start,siteSize,guessedSize]
    congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- Marker rows after the internal wires, after the private staging words, and after the supplied ports. -/
def marker : Fin 3 → Fin C → Row s m n C
  | 0, c => .inl (.inl (.inr c))
  | 1, c => .inl (.inr (.inr c))
  | 2, c => .inr (.inr c)

include h fit in
/-- The three returned region ends count actual live bits with no unused padding in the cell. -/
theorem frame_marker (j : Fin 3) :
    value (fun b => (frame F).eval x (marker j c,b)) =
      guessedSize N cell c + (if j = 0 then 0 else siteSize N cell c aux) +
        (if j = 2 then suppliedSize N cell c else 0) := by
  have hm : (data F x).address (fun v => (F.cells v).val) (marker (s := s) (m := m) (n := n) j c) = (F.cells c).val := by
    fin_cases j <;> rfl
  rw [prior N cell aux siteID edgeID portID F c _ h fit hm]
  fin_cases j
  · change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < m+c.val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < m+c.val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < m+c.val := by have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < m+c.val := by have := c.isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val := by have := c.isLt; omega
    simp [old,vs,us,guessedSize]
    congr 6; exact Subsingleton.elim _ _
  · let lim := (m+C)+(s+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by dsimp [lim]; have := c.isLt; omega
    simp [old,vs,us,guessedSize,siteSize]
    congr 6 <;> exact Subsingleton.elim _ _
  · let lim := ((m+C)+(s+C))+(((m+m)+n)+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by
      dsimp [lim]; have := supplyBound N cell edgeID portID c u; omega
    simp [old,vs,us,guessedSize,siteSize,suppliedSize]
    congr 6 <;> exact Subsingleton.elim _ _

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellAddressViews.lean
section

/-! # Compiled site, port and wire views of the cell assignment bank

A private wire has a single start shared by both endpoints. A crossing wire
has one supplied start at each endpoint. The circuit chooses between these
cases from the resolved site cells, and exports the start in physical wire order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord eqWord_eval eqWord_size from OAI.Computability.BorderVNP.GeometryFrameEncoding

/-- Wire and port starts, then staging slab starts and the three per-cell region ends. -/
abbrev View (s m n C : ℕ) := End m n ⊕ (Fin s ⊕ (Fin 3 × Fin C))

private abbrev Join (s m n C k w : ℕ) := (Row s m n C × Fin w) ⊕ (End m n × Fin k)

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private noncomputable def joined : Frame σ (Join s m n C k w) :=
  parallelFrame (CellAddressCircuit.frame F) (labels F)

private def equalCells (e : Fin m) : Expr (Join s m n C k w) :=
  eqWord (fun j => .input (.inr (.inl (.inl e),j))) (fun j => .input (.inr (.inl (.inr e),j)))

private def read (r : Row s m n C) (b : Fin w) : Expr (Join s m n C k w) := .input (.inl (r,b))

private def endpoint (e : Fin m) (side : Fin m ⊕ Fin m) (b : Fin w) : Expr (Join s m n C k w) :=
  mux (equalCells e) (read (.inl (.inl (.inl e))) b) (read (.inr (.inl (.inl side))) b)

private def select : View s m n C × Fin w → Expr (Join s m n C k w)
  | (.inl (.inl (.inl e)),b) => endpoint e (.inl e) b
  | (.inl (.inl (.inr e)),b) => endpoint e (.inr e) b
  | (.inl (.inr p),b) => read (.inr (.inl (.inr p))) b
  | (.inr (.inl v),b) => read (.inl (.inr (.inl v))) b
  | (.inr (.inr (region,c)),b) => read (marker region c) b

/-- The public output frame used to relocate the site-local sparse row records. -/
noncomputable def frame : Frame σ (View s m n C × Fin w) := (joined F).step select

/-- Actual scan row selected by the resolved endpoint labels. -/
def row (a : Data s m n) : View s m n C → Row s m n C
  | .inl (.inl (.inl e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inl e)))
  | .inl (.inl (.inr e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inr e)))
  | .inl (.inr p) => .inr (.inl (.inr p))
  | .inr (.inl v) => .inl (.inr (.inl v))
  | .inr (.inr (region,c)) => marker region c

/-- Every view returns the corresponding physical prefix, sharing internal addresses at both ends. -/
theorem frame_eval (x : σ → Bool) (v : View s m n C) (b : Fin w) :
    (frame F).eval x (v,b) = (CellAddressCircuit.frame F).eval x (row (data F x) v,b) := by
  have he (e : Fin m) :
      (equalCells e).eval ((joined F).eval x) = true ↔
        (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) := by
    rw [equalCells,eqWord_eval]
    simp only [wordValue,StatementCircuit.Expr.eval,joined,parallelFrame_eval_inr,data]
  rcases v with ((e|e)|p)|(v|⟨r,c⟩)
  all_goals try (simp [frame,select,read,joined,row,StatementCircuit.Expr.eval]; done)
  all_goals
    simp only [frame,Frame.step_eval,select,endpoint,mux_eval,he,row]
    split <;> simp [*,read,joined,StatementCircuit.Expr.eval]

/-- Both joint frames, and one local word comparator and multiplexer per returned bit. -/
theorem frame_size :
    (frame F).size ≤ gateBound s m n C d k w + labelBound s m n d k +
      Fintype.card (View s m n C)*w*(60*k+16) := by
  have he (e : Fin m) : (equalCells (s := s) (n := n) (C := C) (k := k) (w := w) e).size ≤ 30*k+3 :=
    eqWord_size _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  have bound (ij : View s m n C × Fin w) : (select (k := k) ij).size ≤ 60*k+16 := by
    rcases ij with ⟨((e|e)|p)|(v|⟨r,c⟩),b⟩
    all_goals simp only [select,endpoint,mux,read,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he e; omega)
  have h := Frame.step_size_le (joined F) select _ bound
  simp only [joined,parallelFrame_size,Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add (CellAddressCircuit.frame_size F) (labels_size F)) _)

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellAddressOutputs.lean
section

/-! # Checked canonical outputs of the sparse cell allocation program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressPhysical ParseBatchSort CellAddressCircuit
open OAI.Computability.BorderVNP.Packing.CellAddressPhysical (srcKey dstKey sourceRow destRow)
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The site-view column gives the beginning of the private staging slab in its current cell. -/
theorem site_value (v : N.Site) :
    value (fun j => (frame F).eval x (.inr (.inl (siteID v)),j)) =
      siteBase N cell (cell v) siteID aux ⟨v,rfl⟩ := by
  simp only [frame_eval,row]
  exact frame_absolute N cell aux siteID edgeID portID F (cell v) h fit (.inl (.inr ⟨v,rfl⟩))

/-- The port-view column gives the absolute position of its attached supplied word. -/
theorem port_value (p : P) :
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
      portBase N cell (cell (N.attach p)) edgeID portID aux ⟨N.attach p,rfl⟩ ⟨p,rfl⟩ := by
  simp only [frame_eval,row]
  apply (frame_absolute N cell aux siteID edgeID portID F (cell (N.attach p)) h fit (.inr (.inr ⟨p,rfl⟩))).trans
  simp only [absolute,Sum.elim_inr,portBase,CellSlabs.start]
  congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The source sees the unique private cable word or its own crossing endpoint. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
      wireBase N cell (cell (N.src e)) edgeID portID aux ⟨N.src e,rfl⟩ ⟨e,.inl rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,rfl,hs.symm⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.src e)) := ⟨⟨e,hs⟩,.inl rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [sourceRow N cell siteID edgeID portID _ u rfl] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The destination sees precisely the same compact private word in the internal case. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
      wireBase N cell (cell (N.dst e)) edgeID portID aux ⟨N.dst e,rfl⟩ ⟨e,.inr rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,hs,rfl⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.dst e)) := ⟨⟨e,hs⟩,.inr rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [destRow N cell siteID edgeID portID _ u hs] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- A returned marker is the exact compact end of its region. -/
theorem marker_value (c : Fin C) (i : Fin 3) :
    value (fun j => (frame F).eval x (.inr (.inr (i,c)),j)) =
      guessedSize N cell c + (if i = 0 then 0 else siteSize N cell c aux) +
        (if i = 2 then suppliedSize N cell c else 0) := by
  simp only [frame_eval,row]
  exact frame_marker N cell aux siteID edgeID portID F c h fit i

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCellAddressScatter.lean
section

/-! # Supplied input buffer addresses of crossing and argument bits

The local macro prepends its guessed words to the supplied input buffer.
Subtracting the private end from a compiled absolute address gives the live
slot in the external buffer, including at width-one and zero-width boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Every bit of the supplied buffer belongs to exactly one crossing incidence or argument port. -/
theorem supplied_unique (i : Fin (suppliedSize N cell c)) :
    ∃! q : Σ u : Supplied N cell c, Fin (suppliedWidth N cell c u),
      suppliedOrdinal N cell c edgeID portID q.1 q.2 = i := by
  let f := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
  exact ⟨f.symm i, f.apply_symm_apply i, fun q h => f.injective (h.trans (f.apply_symm_apply i).symm)⟩

end Packing.CellAddresses

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

/-- Compiled external input address after stripping the private prefix of its cell. -/
noncomputable def suppliedSlot (x : σ → Bool) (c : Fin C) (view : View s m n C) (lane : ℕ) : ℕ :=
  value (fun j => (frame F).eval x (view,j)) + lane -
    value (fun j => (frame F).eval x (.inr (.inr (1,c)),j))

include h fit

/-- Scattering a crossing word to its source cell fills exactly that incidence's external bits. -/
theorem source_slot (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.src e.val)
    suppliedSlot F x c (.inl (.inl (.inl (edgeID e.val)))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inl rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,source_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [wireBase,e.property,dite_false,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

/-- The destination has its own supplied slot, even when a source and a destination number coincide across cells. -/
theorem dest_slot (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.dst e.val)
    suppliedSlot F x c (.inl (.inl (.inr (edgeID e.val)))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inr rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,dest_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [wireBase,e.property,dite_false,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

/-- Every bit delivered to an external port lands at its exact typed position in the supplied buffer. -/
theorem port_slot (p : P) (i : Fin (bits p)) :
    let c := cell (N.attach p)
    suppliedSlot F x c (.inl (.inr (portID p))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inr ⟨p,rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,port_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [portBase,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

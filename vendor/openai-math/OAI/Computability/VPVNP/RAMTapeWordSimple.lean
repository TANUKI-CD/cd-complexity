-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMSortPulse
import OAI.Computability.VPVNP.LinearNormalizationTower
import Mathlib.Data.Nat.Bitwise
import OAI.Computability.VPVNP.RAMTapeCeilLogCost
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Tactic.DeriveFintype

-- OAI/Computability/VPVNP/PrimedCounterBits.lean
section

/-!
# Fixed-width binary choices for a primed node

The root degree on the stack determines how many words to read. Each location,
split or child state has one little-endian encoding. A choice word outside its
required range, or a call with excess or missing bits, is rejected.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open BurstRAM ParseGrammar

variable {n m s w : ℕ}

/-- Canonical little-endian representation of an in-range natural. -/
def digits (w k : ℕ) : List Bool := wordBits (Fin.ofNat (2^w) k)

/-- Consume a word and check the upper bound on its value. -/
def takeBounded (w bound : ℕ) (bits : List Bool) : Option (Fin bound × List Bool) := do
  let (v, tail) ← takeWord w bits
  if hv : v.val < bound then return (⟨v.val, hv⟩, tail) else none

theorem takeBounded_eq (bound : ℕ) (hfit : bound ≤ 2^w) (bits : List Bool)
    (i : Fin bound) (tail : List Bool) :
    takeBounded w bound bits = some (i, tail) ↔ bits = digits w i.val ++ tail := by
  constructor
  · intro h
    cases hr : takeWord w bits with
    | none => simp [takeBounded, hr] at h
    | some v =>
      obtain ⟨v, rest⟩ := v
      by_cases hv : v.val < bound
      · simp [takeBounded, hr, hv] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa [digits] using (takeWord_eq_some_iff ..).1 hr
      · simp [takeBounded, hr, hv] at h
  · rintro rfl
    let a : Word w := ⟨i.val, i.isLt.trans_le hfit⟩
    have ha : Fin.ofNat (2^w) i.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have hr : takeWord w (digits w i.val ++ tail) = some (a,tail) :=
      (takeWord_eq_some_iff ..).2 (by rw [digits, ha])
    simp [takeBounded, hr, a, i.isLt]

/-- Exactly the branch bits consumed in one node call. No discriminator is guessed. -/
def encodeToken (w : ℕ) : Token m (Fin s) → List Bool
  | .terminal j => digits w j.val
  | .binary b i j => digits w b ++ digits w i.val ++ digits w j.val

theorem length_encodeToken_le (t : Token m (Fin s)) : (encodeToken w t).length ≤ 3 * w := by
  cases t <;> simp [encodeToken, digits] <;> omega

/-- The dynamic range check at a node. -/
def Legal (d : ℕ) : Token m (Fin s) → Prop
  | .terminal _ => d = 0
  | .binary b _ _ => b < d

/-- Each call must exhaust precisely the choices for its pending node. -/
def readToken (w m s d : ℕ) (bits : List Bool) : Option (Token m (Fin s)) := do
  if d = 0 then
    let (j, rest) ← takeBounded w m bits
    if rest.isEmpty then return .terminal j else none
  else
    let (b, bits) ← takeBounded w d bits
    let (i, bits) ← takeBounded w s bits
    let (j, rest) ← takeBounded w s bits
    if rest.isEmpty then return .binary b.val i j else none

theorem readToken_sound (hm : m ≤ 2^w) (hs : s ≤ 2^w) {d : ℕ} (hd : d ≤ 2^w)
    {bs : List Bool} {t : Token m (Fin s)} (hr : readToken w m s d bs = some t) :
    Legal d t ∧ bs = encodeToken w t := by
  by_cases hz : d = 0
  · cases hh : takeBounded w m bs with
    | none => simp [readToken, hz, hh] at hr
    | some v =>
      obtain ⟨j, rest⟩ := v
      simp [readToken, hz, hh] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hz, by simpa [encodeToken] using (takeBounded_eq m hm bs j []).1 hh⟩
  · cases hb : takeBounded w d bs with
    | none => simp [readToken, hz, hb] at hr
    | some v =>
      obtain ⟨b, xs⟩ := v
      cases hi : takeBounded w s xs with
      | none => simp [readToken, hz, hb, hi] at hr
      | some v =>
        obtain ⟨i, ys⟩ := v
        cases hj : takeBounded w s ys with
        | none => simp [readToken, hz, hb, hi, hj] at hr
        | some v =>
          obtain ⟨j, rest⟩ := v
          simp [readToken, hz, hb, hi, hj] at hr
          obtain ⟨rfl, rfl⟩ := hr
          rw [(takeBounded_eq d hd bs b xs).1 hb, (takeBounded_eq s hs xs i ys).1 hi,
            (takeBounded_eq s hs ys j []).1 hj]
          simp [Legal, encodeToken]

theorem readToken_encode (hm : m ≤ 2^w) (hs : s ≤ 2^w) {d : ℕ} (hd : d ≤ 2^w)
    (t : Token m (Fin s)) (hl : Legal d t) :
    readToken w m s d (encodeToken w t) = some t := by
  cases t with
  | terminal j =>
    subst d
    have hr := (takeBounded_eq m hm (digits w j.val) j []).2 (by simp)
    simp [readToken, encodeToken, hr]
  | binary b i j =>
    let split : Fin d := ⟨b, hl⟩
    have hz : d ≠ 0 := by change b < d at hl; omega
    have hb := (takeBounded_eq d hd (encodeToken w (.binary b i j : Token m (Fin s))) split
      (digits w i.val ++ digits w j.val)).2 (by simp [encodeToken, split, List.append_assoc])
    have hi := (takeBounded_eq s hs (digits w i.val ++ digits w j.val) i (digits w j.val)).2 rfl
    have hj := (takeBounded_eq s hs (digits w j.val) j []).2 (by simp)
    simp [readToken, hz, hb, hi, hj, split]

/-- A successful stack operation requires a legal node choice. -/
theorem legal_of_step {x : Fin m → Bool} {f : Frame n (Fin s)} {t : Token m (Fin s)}
    {out : Label n m (Fin s) × List (Frame n (Fin s))} (hh : step x f t = some out) : Legal f.1.val t := by
  obtain ⟨⟨k, hk⟩, h⟩ := f
  cases k <;> cases t <;> simp_all [step, Legal]
  exact hh.choose

/-- Binary decoding and stack traversal together, with one branch-bit list per call. -/
def decodeVisits (w : ℕ) (x : Fin m → Bool) :
    List (Frame n (Fin s)) → List (List Bool) → Option (List (Token m (Fin s)))
  | [], [] => some []
  | [], _ :: _ | _ :: _, [] => none
  | f :: stack, bs :: more => do
    let t ← readToken w m s f.1.val bs
    let (_, children) ← step x f t
    let ts ← decodeVisits w x (children ++ stack) more
    return t :: ts

theorem decodeVisits_sound (hm : m ≤ 2^w) (hs : s ≤ 2^w) (hn : n ≤ 2^w)
    (x : Fin m → Bool) (stack : List (Frame n (Fin s))) (bs : List (List Bool))
    (ts : List (Token m (Fin s))) (hd : decodeVisits w x stack bs = some ts) :
    bs = ts.map (encodeToken w) ∧ (scan x stack ts).isSome := by
  induction bs generalizing stack ts with
  | nil =>
    cases stack <;> simp [decodeVisits] at hd
    subst ts
    exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases stack with
    | nil => simp [decodeVisits] at hd
    | cons f stack =>
      cases hr : readToken w m s f.1.val b with
      | none => simp [decodeVisits, hr] at hd
      | some t =>
        cases hstep : step x f t with
        | none => simp [decodeVisits, hr, hstep] at hd
        | some v =>
          obtain ⟨a, children⟩ := v
          cases hrest : decodeVisits w x (children ++ stack) bs with
          | none => simp [decodeVisits, hr, hstep, hrest] at hd
          | some rest =>
            simp [decodeVisits, hr, hstep, hrest] at hd
            subst ts
            obtain ⟨he, hscan⟩ := ih _ _ hrest
            have he' := (readToken_sound hm hs (f.1.isLt.le.trans hn) hr).2
            refine ⟨by simp [he', he], ?_⟩
            cases hsc : scan x (children ++ stack) rest <;> simp_all [scan]

theorem decodeVisits_encode (hm : m ≤ 2^w) (hs : s ≤ 2^w) (hn : n ≤ 2^w)
    (x : Fin m → Bool) (stack : List (Frame n (Fin s))) (ts : List (Token m (Fin s)))
    (hsc : (scan x stack ts).isSome) : decodeVisits w x stack (ts.map (encodeToken w)) = some ts := by
  induction ts generalizing stack with
  | nil => cases stack <;> simp_all [scan, decodeVisits]
  | cons t ts ih =>
    cases stack with
    | nil => simp [scan] at hsc
    | cons f stack =>
      cases hh : step x f t with
      | none => simp [scan, hh] at hsc
      | some v =>
        obtain ⟨a, children⟩ := v
        have hs' : (scan x (children ++ stack) ts).isSome := by
          cases h : scan x (children ++ stack) ts <;> simp_all [scan]
        have hr := readToken_encode hm hs (f.1.isLt.le.trans hn) t (legal_of_step hh)
        simp [decodeVisits, hr, hh, ih _ hs']

end PrimedCounter

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWord.lean
section

/-!
# Little-endian bit scans for the word RAM

A word occupies one stack cell per bit. The elementary binary transducers
scan two equal-length stacks from low to high, remembering one carry or
borrow bit in their finite control. The final carry or borrow certifies the
arithmetic even when the result wraps around.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Unsigned value of a little-endian list of bits, with the empty list representing zero. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: xs => b.toNat + 2 * value xs

theorem value_lt (xs : List Bool) : value xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> simp only [value, Bool.toNat_true, Bool.toNat_false, List.length_cons, pow_succ] <;> omega

theorem value_ofFn (w : ℕ) (d : Fin w → Bool) :
    value (List.ofFn d) = ∑ i, (d i).toNat * 2 ^ i.val := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    rw [List.ofFn_succ, value, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← Nat.mul_assoc,
      ← Finset.sum_mul]
    rw [Nat.mul_comm]

theorem value_wordBits {w : ℕ} (a : BurstRAM.Word w) : value (BurstRAM.wordBits a) = a.val := by
  let d := RAMSerialization.wordBits w a
  have he : ((RAMSerialization.wordBits w).symm d).val =
      ∑ i, (finTwoEquiv.symm (d i)).val * 2 ^ i.val := finFunctionFinEquiv_apply _
  have hd (i : Fin w) : (finTwoEquiv.symm (d i)).val = (d i).toNat := by cases d i <;> rfl
  rw [show (RAMSerialization.wordBits w).symm d = a from Equiv.symm_apply_apply _ _] at he
  simpa only [BurstRAM.wordBits, value_ofFn, hd] using he.symm

theorem eq_of_length_value {xs ys : List Bool} (hlen : xs.length = ys.length)
    (hval : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons b xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons d ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases b <;> cases d <;> simp only [value, Bool.toNat_true, Bool.toNat_false] at hval <;>
        first | exact congrArg (_ :: ·) (ih hlen (by omega)) | omega

/-- A synchronous transducer. When the inputs are equally long it reads one
bit from each stack per emitted bit and leaves its final control state. -/
def scan (step : Bool → Bool → Bool → Bool × Bool) : Bool → List Bool → List Bool → List Bool × Bool
  | c, b :: bs, d :: ds =>
    let (out, next) := step c b d
    let (rest, final) := scan step next bs ds
    (out :: rest, final)
  | c, _, _ => ([], c)

theorem length_scan (step : Bool → Bool → Bool → Bool × Bool) (c : Bool) (x y : List Bool)
    (hlen : x.length = y.length) : (scan step c x y).1.length = x.length := by
  induction x generalizing c y with
  | nil => rfl
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds => simp [scan, ih _ _ (Nat.succ.inj hlen)]

/-- Compute the sum bit and outgoing carry for two operand bits and an incoming carry. -/
def addBit (c b d : Bool) : Bool × Bool :=
  ((b ^^ d) ^^ c, (b && d) || (c && (b ^^ d)))

/-- Compute the difference bit and outgoing borrow for two operand bits and an incoming borrow. -/
def subBit (c b d : Bool) : Bool × Bool :=
  ((b ^^ d) ^^ c, (!b && d) || (c && !(b ^^ d)))

/-- Scan paired little-endian bits with a carry and return the sum bits and final carry when
either input ends. -/
abbrev addScan := scan addBit
/-- Scan paired little-endian bits with a borrow and return the difference bits and final
borrow when either input ends. -/
abbrev subScan := scan subBit

theorem length_addScan {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (addScan c x y).1.length = x.length := length_scan _ _ _ _ hlen

theorem length_subScan {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (subScan c x y).1.length = x.length := length_scan _ _ _ _ hlen

theorem addScan_spec {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    value (addScan c x y).1 + 2 ^ x.length * (addScan c x y).2.toNat =
      value x + value y + c.toNat := by
  induction x generalizing c y with
  | nil => cases y <;> simp_all [addScan, scan, value]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have h := ih (c := (addBit c b d).2) (Nat.succ.inj hlen)
      have hlow : (addBit c b d).1.toNat + 2 * (addBit c b d).2.toNat =
          b.toNat + d.toNat + c.toNat := by cases c <;> cases b <;> cases d <;> decide
      simp only [addScan] at h
      simp only [addScan, scan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
      omega

theorem subScan_spec {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    value (subScan c x y).1 + value y + c.toNat =
      value x + 2 ^ x.length * (subScan c x y).2.toNat := by
  induction x generalizing c y with
  | nil => cases y <;> simp_all [subScan, scan, value]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have h := ih (c := (subBit c b d).2) (Nat.succ.inj hlen)
      have hlow : (subBit c b d).1.toNat + d.toNat + c.toNat =
          b.toNat + 2 * (subBit c b d).2.toNat := by cases c <;> cases b <;> cases d <;> decide
      simp only [subScan] at h
      simp only [subScan, scan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
      omega

/-- Parallel Boolean operations use the same scan with a single dummy state. -/
abbrev logicScan (op : Bool → Bool → Bool) := scan (fun _ b d => (op b d, false)) false

theorem logicScan_spec {op : Bool → Bool → Bool} (hzero : op false false = false)
    {x y : List Bool} (hlen : x.length = y.length) :
    value (logicScan op x y).1 = Nat.bitwise op (value x) (value y) := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [value, logicScan, scan]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have hbit (e : Bool) (n : ℕ) : Nat.bit e n = e.toNat + 2 * n := by
        cases e <;> simp [Nat.bit, Nat.add_comm]
      simp only [logicScan, scan, value]
      rw [← hbit b, ← hbit d, Nat.bitwise_bit hzero, hbit, ← ih (Nat.succ.inj hlen)]

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordSlice.lean
section

/-!
# Low and high parts of a little-endian word
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

theorem value_append (xs ys : List Bool) :
    value (xs ++ ys) = value xs + 2 ^ xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    simp only [List.cons_append, value, List.length_cons, pow_succ, ih]
    ring

@[simp] theorem value_zeros (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n <;> simp [List.replicate_succ, value, *]

theorem value_take_mod (xs : List Bool) (n : ℕ) :
    value (xs.take n) = value xs % (2 ^ n) := by
  by_cases hn : n ≤ xs.length
  · have hlen : (xs.take n).length = n := by simp [List.length_take, hn]
    rw [← List.take_append_drop n xs, value_append, List.take_left' hlen, hlen,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simpa [hlen] using value_lt (xs.take n))]
  · have htake : xs.take n = xs := List.take_of_length_le (by omega)
    rw [htake, Nat.mod_eq_of_lt ((value_lt xs).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem value_take_of_lt {xs : List Bool} {n : ℕ} (h : value xs < 2 ^ n) :
    value (xs.take n) = value xs := by rw [value_take_mod, Nat.mod_eq_of_lt h]

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeUnaryWordValue.lean
section

/-!
# Binary word increment for the unary input routine

Reading one unary mark adds one to a fixed-width little-endian word. The scan
keeps a single carry bit in finite control, including the carry out of the
highest bit. The input-length and unit words both fit the allocated width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.UnaryWord

open BurstRAM TapeWord

/-- Add the incoming carry to a little-endian bit list and retain the overflow bit. -/
def incScan : Bool → List Bool → List Bool × Bool
  | carry, [] => ([], carry)
  | carry, b :: bits =>
    let (rest, final) := incScan (b && carry) bits
    ((b ^^ carry) :: rest, final)

theorem incScan_length (carry : Bool) (bits : List Bool) :
    (incScan carry bits).1.length = bits.length := by
  induction bits generalizing carry with
  | nil => rfl
  | cons b bits ih => simp [incScan, ih]

theorem incScan_value (carry : Bool) (bits : List Bool) :
    value (incScan carry bits).1 + 2 ^ bits.length * (incScan carry bits).2.toNat =
      value bits + carry.toNat := by
  induction bits generalizing carry with
  | nil => simp [incScan, value]
  | cons b bits ih =>
    have h := ih (b && carry)
    have hdigit : (b ^^ carry).toNat + 2 * (b && carry).toNat = b.toNat + carry.toNat := by
      cases b <;> cases carry <;> decide
    simp only [incScan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    omega

/-- If the increment fits in the allocated word, the result retains its full value. -/
theorem incScan_value_of_lt (carry : Bool) (bits : List Bool)
    (hfit : value bits + carry.toNat < 2 ^ bits.length) :
    value (incScan carry bits).1 = value bits + carry.toNat := by
  have h := incScan_value carry bits
  cases hc : (incScan carry bits).2 <;> simp [hc] at h <;> omega

theorem zeros_value (k : ℕ) : value (List.replicate k false) = 0 :=
  TapeWord.value_zeros k

/-- Allocated word width for a program parameter `p` and unary input length `n`. -/
def width (p n : ℕ) : ℕ := (p + 1) * (n + 1)

theorem width_pos (p n : ℕ) : 0 < width p n := Nat.mul_pos (by omega) (by omega)

/-- The encoded length fits even for a zero program parameter. -/
def inputWord (p n : ℕ) : Word (width p n) :=
  ⟨n, by
    have hn : n + 1 ≤ width p n := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.lt_of_succ_le hn).trans (Nat.lt_pow_self (by decide))⟩

@[simp] theorem inputWord_val (p n : ℕ) : (inputWord p n).val = n := rfl

/-- The word one is available for every input, including the empty input. -/
def unitWord (p n : ℕ) : Word (width p n) :=
  ⟨1, lt_of_le_of_lt (width_pos p n) (Nat.lt_pow_self (by decide))⟩

@[simp] theorem unitWord_val (p n : ℕ) : (unitWord p n).val = 1 := rfl

theorem zeros_wordBits (w : ℕ) : List.replicate w false = wordBits (0 : Word w) :=
  eq_of_length_value (by simp) (by simp [value_wordBits])

theorem unit_wordBits (p n : ℕ) :
    true :: List.replicate (width p n - 1) false = wordBits (unitWord p n) := by
  apply eq_of_length_value
  · simp only [List.length_cons, List.length_replicate, length_wordBits]
    have := width_pos p n
    omega
  · simp [value, value_wordBits]

end RAMTape.UnaryWord

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordDivision.lean
section

/-!
# Restoring binary division on a word tape

Process the dividend from its most significant bit to its least significant
bit. At each iteration one subtract-with-borrow scan of width `w+1`
determines the quotient bit. The next remainder is the low `w` bits of the
difference or of the restored candidate. Zero divisor follows the natural
word convention of the RAM instruction table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Return the quotient bit and new remainder. The high zero on the divisor
allows the left-shifted candidate to use its carry bit. -/
def divideStep (d : List Bool) (b : Bool) (r : List Bool) : Bool × List Bool :=
  let candidate := b :: r
  let trial := subScan false candidate (d ++ [false])
  if trial.2 then (false, candidate.take d.length) else (true, trial.1.take d.length)

theorem divideStep_spec {d r : List Bool} (b : Bool)
    (hlen : r.length = d.length) (hr : value r < value d) :
    let t := divideStep d b r
    t.2.length = d.length ∧ value t.2 < value d ∧
      value d * t.1.toNat + value t.2 = b.toNat + 2 * value r := by
  let x := b :: r
  let y := d ++ [false]
  let trial := subScan false x y
  have hxy : x.length = y.length := by simp [x, y, hlen]
  have ht : trial.1.length = d.length + 1 := by simpa [trial, x, hlen] using length_subScan hxy
  have he := subScan_spec (c := false) hxy
  change value trial.1 + value y + false.toNat = value x + 2 ^ x.length * trial.2.toNat at he
  have hy : value y = value d := by simp [y, value_append, value]
  have hx : value x = b.toNat + 2 * value r := rfl
  have hbl : b.toNat ≤ 1 := by cases b <;> decide
  have htrial := value_lt trial.1
  have hd := value_lt d
  rw [ht] at htrial
  rw [hy, show x.length = d.length + 1 by simp [x, hlen]] at he
  dsimp only
  cases hb : trial.2 with
  | false =>
    simp only [hb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at he
    have hv : value trial.1 < value d := by omega
    have hout : divideStep d b r = (true, trial.1.take d.length) := by
      unfold divideStep
      change (if trial.2 then _ else _ : Bool × List Bool) = _
      simp [hb]; rfl
    rw [hout]
    rw [value_take_of_lt (hv.trans hd)]
    exact ⟨by simp [ht], hv, by simp only [Bool.toNat_true, Nat.mul_one]; omega⟩
  | true =>
    simp only [hb, Bool.toNat_false, Nat.add_zero, Bool.toNat_true, Nat.mul_one] at he
    have hv : value x < value d := by omega
    have hout : divideStep d b r = (false, x.take d.length) := by
      unfold divideStep
      change (if trial.2 then _ else _ : Bool × List Bool) = _
      simp [hb]; rfl
    rw [hout]
    have hlen' : d.length ≤ x.length := by simp [x, hlen]
    rw [value_take_of_lt (hv.trans hd)]
    exact ⟨by simp [hlen'], hv, by simp [hx]⟩

/-- The recursive result on the tail is the result on the already consumed
higher-order prefix. Quotient bits are consed in little-endian order. -/
def dividePass (d : List Bool) : List Bool → List Bool × List Bool
  | [] => ([], List.replicate d.length false)
  | b :: xs =>
    let old := dividePass d xs
    let next := divideStep d b old.2
    (next.1 :: old.1, next.2)

theorem dividePass_spec (d xs : List Bool) (hd : 0 < value d) :
    let t := dividePass d xs
    t.1.length = xs.length ∧ t.2.length = d.length ∧ value t.2 < value d ∧
      value d * value t.1 + value t.2 = value xs := by
  induction xs with
  | nil => simp [dividePass, value, hd]
  | cons b xs ih =>
    obtain ⟨hq, hr, hlt, he⟩ := ih
    obtain ⟨hlen, hlt', hstep⟩ := divideStep_spec b hr hlt
    simp only [dividePass, List.length_cons, hq, hlen, hlt', value, true_and, Nat.mul_add]
    rw [← he]
    simp only [Nat.mul_add, Nat.mul_left_comm (value d) 2]
    omega

theorem anyBit_iff (xs : List Bool) : xs.any id = true ↔ 0 < value xs := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih => cases b <;> simp [value, ih]

/-- Both outputs have the width of the input words. For division by zero the
quotient is all zeros and the remainder is the original dividend. -/
def divideWords (x d : List Bool) : List Bool × List Bool :=
  if d.any id then dividePass d x else (List.replicate x.length false, x)

theorem divideWords_spec (x d : List Bool) (hlen : x.length = d.length) :
    let t := divideWords x d
    t.1.length = x.length ∧ t.2.length = x.length ∧
      value t.1 = value x / value d ∧ value t.2 = value x % value d := by
  unfold divideWords
  split
  · rename_i h
    have hd := (anyBit_iff d).mp h
    obtain ⟨hq, hr, hlt, he⟩ := dividePass_spec d x hd
    refine ⟨hq, hr.trans hlen.symm, ?_, ?_⟩
    · rw [← he, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero]
    · rw [← he, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · rename_i h
    have hd : value d = 0 := by have := (anyBit_iff d).not.mp h; omega
    simp [hd]

open BurstRAM PrivateRAM in
/-- The output bit stacks are the words returned by the RAM's division and
remainder opcodes, including at zero width. -/
theorem divideWords_wordBits {w : ℕ} (x d : Word w) :
    divideWords (wordBits x) (wordBits d) =
      (wordBits (BinaryOp.div.eval x d), wordBits (BinaryOp.mod.eval x d)) := by
  obtain ⟨hq, hr, hdiv, hmod⟩ := divideWords_spec (wordBits x) (wordBits d) (by simp)
  simp only [value_wordBits] at hdiv hmod
  have hd : x.val / d.val < 2 ^ w := (Nat.div_le_self ..).trans_lt x.isLt
  have hm : x.val % d.val < 2 ^ w := (Nat.mod_le ..).trans_lt x.isLt
  apply Prod.ext
  · apply eq_of_length_value (by simpa using hq)
    simpa [value_wordBits, BinaryOp.eval, Fin.ofNat, Nat.mod_eq_of_lt hd] using hdiv
  · apply eq_of_length_value (by simpa using hr)
    simpa [value_wordBits, BinaryOp.eval, Fin.ofNat, Nat.mod_eq_of_lt hm] using hmod

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeDivisionCore.lean
section

/-!
# Fixed stack control for restoring division

The control reverses the dividend to expose its most significant bit, tests
the divisor for zero, and initializes a zero remainder of the same width. A
forward scan saves the divisor, candidate bits and trial difference on three
scratch stacks. The restore scan puts the divisor back and uses the final
borrow to choose the new remainder.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

/-- Ports for the dividend, its reversed feed, divisor, quotient, remainder, and three
trial-subtraction stacks. -/
inductive Port where
  | input | feed | divisor | remainder | quotient | saved | original | difference
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control of restoring division, including dividend reversal, zero-divisor handling, trial
subtraction, and quotient-bit emission. -/
inductive State where
  | reverseInput | saveInput (b : Bool)
  | init (nonzero : Bool) | saveInit (d nonzero : Bool) | initZero (nonzero : Bool)
  | restoreInit (nonzero : Bool) | putInit (d nonzero : Bool)
  | clearRemainder | zeroLoop | zeroQuot (b : Bool) | zeroRem (b : Bool)
  | outer
  | forward (borrow prev : Bool) | readR (borrow prev d : Bool)
  | saveD (d orig result borrow prev : Bool) | saveOrig (orig result borrow prev : Bool)
  | saveDiff (result borrow prev : Bool)
  | restore (borrow : Bool) | putD (d borrow : Bool)
  | readOrig (borrow : Bool) | readDiff (orig borrow : Bool)
  | putR (b borrow : Bool) | digit (borrow : Bool)
  | done | reject
  deriving DecidableEq, Fintype

/-- Perform binary restoring division from the most significant dividend bit. For a zero
divisor emit a zero quotient and return the dividend as the remainder. -/
def code : StackCode Port State
  | .reverseInput => .pop .input (fun | none => .init false | some b => .saveInput b)
  | .saveInput b => .push .feed b .reverseInput
  | .init nonzero => .pop .divisor
      (fun | none => .restoreInit nonzero | some d => .saveInit d (nonzero || d))
  | .saveInit d nonzero => .push .saved d (.initZero nonzero)
  | .initZero nonzero => .push .remainder false (.init nonzero)
  | .restoreInit nonzero => .pop .saved
      (fun | none => if nonzero then .outer else .clearRemainder | some d => .putInit d nonzero)
  | .putInit d nonzero => .push .divisor d (.restoreInit nonzero)
  | .clearRemainder => .pop .remainder (fun | none => .zeroLoop | some _ => .clearRemainder)
  | .zeroLoop => .pop .feed (fun | none => .done | some b => .zeroQuot b)
  | .zeroQuot b => .push .quotient false (.zeroRem b)
  | .zeroRem b => .push .remainder b .zeroLoop
  | .outer => .pop .feed (fun | none => .done | some b => .forward false b)
  | .forward borrow prev => .pop .divisor
      (fun | none => .restore (subBit borrow prev false).2 | some d => .readR borrow prev d)
  | .readR borrow prev d => .pop .remainder (fun
      | none => .reject
      | some r =>
        let t := subBit borrow prev d
        .saveD d prev t.1 t.2 r)
  | .saveD d orig result borrow prev => .push .saved d (.saveOrig orig result borrow prev)
  | .saveOrig orig result borrow prev => .push .original orig (.saveDiff result borrow prev)
  | .saveDiff result borrow prev => .push .difference result (.forward borrow prev)
  | .restore borrow => .pop .saved (fun | none => .digit borrow | some d => .putD d borrow)
  | .putD d borrow => .push .divisor d (.readOrig borrow)
  | .readOrig borrow => .pop .original (fun | none => .reject | some b => .readDiff b borrow)
  | .readDiff orig borrow => .pop .difference (fun
      | none => .reject
      | some diff => .putR (if borrow then orig else diff) borrow)
  | .putR b borrow => .push .remainder b (.restore borrow)
  | .digit borrow => .push .quotient (!borrow) .outer
  | .done => .halt true
  | .reject => .halt false

/-- Bit stacks for restoring division, including the trial remainder and difference used to
resolve each quotient digit. -/
structure Data where
  /-- Dividend bits before reversal into most-significant-first order. -/
  input : List Bool
  /-- Remaining dividend bits in the order in which division consumes them. -/
  feed : List Bool
  /-- Divisor word restored after every trial subtraction. -/
  divisor : List Bool
  /-- Current partial remainder of the division. -/
  remainder : List Bool
  /-- Quotient digits accumulated as the dividend bits are consumed. -/
  quotient : List Bool
  /-- Divisor bits held temporarily during initialization or trial subtraction. -/
  saved : List Bool
  /-- Candidate remainder bits saved before subtraction for the borrow case. -/
  original : List Bool
  /-- Trial-difference bits saved for the case in which subtraction succeeds. -/
  difference : List Bool

/-- Read the division bank by its stack port. -/
def Data.stacks (s : Data) : Stacks Port
  | .input => s.input
  | .feed => s.feed
  | .divisor => s.divisor
  | .remainder => s.remainder
  | .quotient => s.quotient
  | .saved => s.saved
  | .original => s.original
  | .difference => s.difference

/-- Replace one of the eight division stacks. -/
def Data.set (s : Data) : Port → List Bool → Data
  | .input, x => {s with input := x}
  | .feed, x => {s with feed := x}
  | .divisor, x => {s with divisor := x}
  | .remainder, x => {s with remainder := x}
  | .quotient, x => {s with quotient := x}
  | .saved, x => {s with saved := x}
  | .original, x => {s with original := x}
  | .difference, x => {s with difference := x}

theorem Data.set_stacks (s : Data) (i : Port) (xs : List Bool) :
    (s.set i xs).stacks = Function.update s.stacks i xs := by
  funext j
  cases i <;> cases j <;> rfl

/-- One deterministic transition, written using concrete record projections
to simplify the verified word-level macros. -/
def tick (q : State) (s : Data) : Option (State × Data) :=
  match code q with
  | .pop k f => some (f (s.stacks k).head?, s.set k (s.stacks k).tail)
  | .push k b next => some (next, s.set k (b :: s.stacks k))
  | .goto next => some (next, s)
  | .choose _ _ | .halt _ => none

/-- An execution of the division control between two states and banks in exactly the given
number of stack steps. -/
abbrev Run (n : ℕ) (q : State) (s : Data) (q' : State) (t : Data) :=
  StackRuns code n q s.stacks q' t.stacks

theorem stepOfTick {q q' : State} {s t : Data} (h : tick q s = some (q', t)) :
    StackStep code q s.stacks q' t.stacks := by
  unfold tick at h
  cases hc : code q with
  | push k b next =>
    rw [hc] at h
    cases h
    rw [Data.set_stacks]
    exact .push hc
  | pop k f =>
    rw [hc] at h
    cases h
    rw [Data.set_stacks]
    exact .pop hc
  | goto next => rw [hc] at h; cases h; exact .goto hc
  | choose | halt => simp [hc] at h

theorem prepend {q q' t : State} {s s' u : Data} {n : ℕ}
    (h : tick q s = some (q', s')) (tail : Run n q' s' t u) : Run (n + 1) q s t u :=
  .cons (stepOfTick h) tail

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeDivisionForward.lean
section

/-!
# Forward scan of a restoring division step

The control holds the next shifted candidate bit in `prev`. For each low
position it saves the divisor, candidate and difference bits. At the high
position it subtracts the zero extension of the divisor to obtain the final
borrow. Only the low positions occupy the three scratch stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

private theorem forwardBit (feed q d r saved orig diff : List Bool) (c prev a b : Bool) :
    Run 5 (.forward c prev) ⟨[], feed, a :: d, b :: r, q, saved, orig, diff⟩
      (.forward (subBit c prev a).2 b)
      ⟨[], feed, d, r, q, a :: saved, prev :: orig, (subBit c prev a).1 :: diff⟩ := by
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  exact .nil ..

private theorem forwardAux (feed q d r saved orig diff : List Bool)
    (c prev : Bool) (hlen : r.length = d.length) :
    let candidate := prev :: r
    let trial := subScan c candidate (d ++ [false])
    Run (5 * d.length + 1) (.forward c prev) ⟨[], feed, d, r, q, saved, orig, diff⟩
      (.restore trial.2)
      ⟨[], feed, [], [], q, d.reverse ++ saved, (candidate.take d.length).reverse ++ orig,
        (trial.1.take d.length).reverse ++ diff⟩ := by
  induction d generalizing r c prev saved orig diff with
  | nil =>
    have hr : r = [] := List.length_eq_zero_iff.mp hlen
    subst r
    apply prepend (by rfl)
    exact .nil ..
  | cons a d ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      have tail := ih r (a :: saved) (prev :: orig) ((subBit c prev a).1 :: diff)
        (subBit c prev a).2 b (Nat.succ.inj hlen)
      have run := (forwardBit feed q d r saved orig diff c prev a b).trans tail
      dsimp only at run ⊢
      simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm, List.cons_append, subScan, scan, List.take_succ_cons, List.reverse_cons,
        List.append_assoc, List.nil_append] using run

/-- A full forward pass saves the three reversed low words and branches on
the same final borrow as subtraction of the zero-extended divisor. -/
theorem forwardRun (feed q d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    let cand := b :: r
    let tr := subScan false cand (d ++ [false])
    Run (5 * d.length + 1) (.forward false b) ⟨[], feed, d, r, q, [], [], []⟩
      (.restore tr.2)
      ⟨[], feed, [], [], q, d.reverse, (cand.take d.length).reverse, (tr.1.take d.length).reverse⟩ := by
  simpa only [List.append_nil] using forwardAux feed q d r [] [] [] false b hlen

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeDivisionInit.lean
section

/-!
# Initialization and division by zero on bit stacks

Reversing the input exposes the dividend in most-significant-bit order.
While saving the divisor the machine records whether any bit is set and
allocates a zero remainder cell for each divisor bit. Restoring the saved
divisor then branches on the computed nonzero flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

private theorem reverseInputRun (x feed d : List Bool) :
    Run (2 * x.length + 1) .reverseInput ⟨x, feed, d, [], [], [], [], []⟩
      (.init false) ⟨[], x.reverse ++ feed, d, [], [], [], [], []⟩ := by
  induction x generalizing feed with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 2 * xs.length + 2 + 1 = (2 * xs.length + 1 + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc] using ih (b :: feed)

private theorem saveInitRun (flag : Bool) (feed d rem saved : List Bool) :
    Run (3 * d.length + 1) (.init flag) ⟨[], feed, d, rem, [], saved, [], []⟩
      (.restoreInit (flag || d.any id))
      ⟨[], feed, [], List.replicate d.length false ++ rem, [], d.reverse ++ saved, [], []⟩ := by
  induction d generalizing flag rem saved with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.any_nil,
      Bool.or_false, List.replicate_zero, List.nil_append, List.reverse_nil]
    apply prepend (by rfl)
    exact .nil ..
  | cons b ds ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 3 * ds.length + 3 + 1 = ((3 * ds.length + 1 + 1) + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.any_cons, Bool.or_assoc, List.append_assoc, List.replicate_succ']
      using ih (flag || b) (false :: rem) (b :: saved)

private theorem restoreInitRun (flag : Bool) (feed d rem saved : List Bool) :
    Run (2 * saved.length + 1) (.restoreInit flag) ⟨[], feed, d, rem, [], saved, [], []⟩
      (if flag then .outer else .clearRemainder) ⟨[], feed, saved.reverse ++ d, rem, [], [], [], []⟩ := by
  induction saved generalizing d with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b ds ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 2 * ds.length + 2 + 1 = (2 * ds.length + 1 + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc] using ih (b :: d)

/-- The initial scans detect a zero divisor at every width, including zero.
They consume the dividend stack, restore the divisor, and prepare a zero
remainder of exactly the divisor's width. -/
theorem initRun (x d : List Bool) :
    Run (2 * x.length + 5 * d.length + 3) .reverseInput ⟨x, [], d, [], [], [], [], []⟩
      (if d.any id then .outer else .clearRemainder)
      ⟨[], x.reverse, d, List.replicate d.length false, [], [], [], []⟩ := by
  have h₁ := reverseInputRun x [] d
  have h₂ := saveInitRun false x.reverse d [] []
  have h₃ := restoreInitRun (d.any id) x.reverse [] (List.replicate d.length false) d.reverse
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse, Bool.false_or] at h₁ h₂ h₃
  convert (h₁.trans h₂).trans h₃ using 1
  omega

private theorem clearRemainderRun (feed d rem : List Bool) :
    Run (rem.length + 1) .clearRemainder ⟨[], feed, d, rem, [], [], [], []⟩
      .zeroLoop ⟨[], feed, d, [], [], [], [], []⟩ := by
  induction rem with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b rs ih =>
    apply prepend (by rfl)
    exact ih

private theorem zeroLoopRun (feed d rem quot : List Bool) :
    Run (3 * feed.length + 1) .zeroLoop ⟨[], feed, d, rem, quot, [], [], []⟩
      .done ⟨[], [], d, feed.reverse ++ rem, List.replicate feed.length false ++ quot, [], [], []⟩ := by
  induction feed generalizing rem quot with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 3 * bs.length + 3 + 1 = ((3 * bs.length + 1 + 1) + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc, List.replicate_succ'] using ih (b :: rem) (false :: quot)

/-- After zero-divisor detection the machine returns an all-zero quotient
and the original dividend as remainder, both at the dividend's width. -/
theorem zeroRun (x d : List Bool) :
    Run (d.length + 3 * x.length + 2) .clearRemainder
      ⟨[], x.reverse, d, List.replicate d.length false, [], [], [], []⟩
      .done ⟨[], [], d, x, List.replicate x.length false, [], [], []⟩ := by
  have h₁ := clearRemainderRun x.reverse d (List.replicate d.length false)
  have h₂ := zeroLoopRun x.reverse d [] []
  simp only [List.length_replicate, List.length_reverse, List.reverse_reverse,
    List.append_nil] at h₁ h₂
  convert h₁.trans h₂ using 1
  omega

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeDivisionRestore.lean
section

/-!
# Restore scan for binary division

Each iteration restores one divisor bit and consumes the corresponding bits
of both possible remainders. The borrow from the forward scan determines
which bit is written. Reversing the three scratch stacks in this way puts
the resulting words back in least-significant-bit-first order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

private theorem restoreAux (feed q ds os ts d r : List Bool) (borrow : Bool)
    (ho : os.length = ds.length) (ht : ts.length = ds.length) :
    Run (5 * ds.length + 1) (.restore borrow) ⟨[], feed, d, r, q, ds, os, ts⟩
      (.digit borrow) ⟨[], feed, ds.reverse ++ d,
        (if borrow then os else ts).reverse ++ r, q, [], [], []⟩ := by
  induction ds generalizing os ts d r with
  | nil =>
    have hos : os = [] := List.length_eq_zero_iff.mp ho
    have hts : ts = [] := List.length_eq_zero_iff.mp ht
    subst os ts
    simp only [ite_self, List.reverse_nil, List.nil_append]
    exact prepend rfl (.nil ..)
  | cons b bs ih =>
    cases os with
    | nil => simp at ho
    | cons a as =>
      cases ts with
      | nil => simp at ht
      | cons c cs =>
        have tail := ih as cs (b :: d) ((if borrow then a else c) :: r)
          (Nat.succ.inj ho) (Nat.succ.inj ht)
        have selected : (if borrow then a :: as else c :: cs) =
            (if borrow then a else c) :: (if borrow then as else cs) := by cases borrow <;> rfl
        simp only [selected, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.length_cons, Nat.mul_succ]
        exact prepend rfl (prepend rfl (prepend rfl (prepend rfl (prepend rfl tail))))

/-- Restore the divisor and select the low word of the old or trial
remainder. The final empty pop transfers control to the quotient digit. -/
theorem restoreRun (feed q d original diff : List Bool) (borrow : Bool)
    (h₁ : original.length = d.length) (h₂ : diff.length = d.length) :
    Run (5 * d.length + 1) (.restore borrow)
      ⟨[], feed, [], [], q, d.reverse, original.reverse, diff.reverse⟩
      (.digit borrow) ⟨[], feed, d, if borrow then original else diff, q, [], [], []⟩ := by
  have h := restoreAux feed q d.reverse original.reverse diff.reverse [] [] borrow
    (by simpa using h₁) (by simpa using h₂)
  cases borrow <;> simpa using h

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeDivision.lean
section

/-!
# Restoring division in quadratic bit-stack time

This fixed finite control computes both outputs of the word RAM's unsigned
division and remainder instructions. It preserves the divisor and leaves all
temporary stacks empty. The separate zero-divisor path also works at zero
width. Every input has exactly one accepting path with the stated clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

private theorem divideStep_length (d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    (divideStep d b r).2.length = d.length := by
  have hx : (b :: r).length = (d ++ [false]).length := by simp [hlen]
  unfold divideStep
  dsimp only
  split <;> simp [length_subScan hx, hlen]

/-- One complete quotient-digit loop, including the shift, subtraction and
the restoration of the divisor and selected remainder. -/
theorem digitRun (feed q d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    let t := divideStep d b r
    Run (10 * d.length + 4) .outer ⟨[], b :: feed, d, r, q, [], [], []⟩
      .outer ⟨[], feed, d, t.2, t.1 :: q, [], [], []⟩ := by
  let candidate := b :: r
  let trial := subScan false candidate (d ++ [false])
  let orig := candidate.take d.length
  let diff := trial.1.take d.length
  let selected := if trial.2 then orig else diff
  have hx : candidate.length = (d ++ [false]).length := by simp [candidate, hlen]
  have ho : orig.length = d.length := by simp [orig, candidate, hlen]
  have ht : diff.length = d.length := by simp [diff, trial, length_subScan hx, candidate, hlen]
  have hstep : divideStep d b r = (!trial.2, selected) := by
    unfold divideStep
    change (if trial.2 then (false, orig) else (true, diff)) = _
    dsimp only [selected]
    cases trial.2 <;> rfl
  have hfinish : Run 1 (.digit trial.2) ⟨[],feed,d,selected,q,[],[],[]⟩
      .outer ⟨[],feed,d,selected,(!trial.2)::q,[],[],[]⟩ :=
    prepend rfl (.nil ..)
  have hbody := ((forwardRun feed q d r b hlen).trans
    (restoreRun feed q d orig diff trial.2 ho ht)).trans hfinish
  dsimp only
  rw [hstep, show 10 * d.length + 4 = ((5*d.length + 1) + (5*d.length + 1) + 1) + 1 by omega]
  exact prepend rfl hbody

private def divideFeed (d : List Bool) : List Bool → List Bool → List Bool → List Bool × List Bool
  | [], q, r => (q, r)
  | b :: feed, q, r =>
    let t := divideStep d b r
    divideFeed d feed (t.1 :: q) t.2

private theorem divideFeed_reverse (d x feed : List Bool) :
    divideFeed d (x.reverse ++ feed) [] (List.replicate d.length false) =
      divideFeed d feed (dividePass d x).1 (dividePass d x).2 := by
  induction x generalizing feed with
  | nil => rfl
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, dividePass, divideFeed]
      using ih (b :: feed)

private theorem outerRun (feed q d r : List Bool) (hlen : r.length = d.length) :
    let out := divideFeed d feed q r
    Run (feed.length * (10*d.length+4) + 1) .outer ⟨[],feed,d,r,q,[],[],[]⟩
      .done ⟨[],[],d,out.2,out.1,[],[],[]⟩ := by
  induction feed generalizing q r with
  | nil =>
    simp only [divideFeed, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact prepend rfl (.nil ..)
  | cons b feed ih =>
    let t := divideStep d b r
    have hr := ih (t.1 :: q) t.2 (divideStep_length d r b hlen)
    have h := (digitRun feed q d r b hlen).trans hr
    simpa only [t, divideFeed, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_left_comm,
      Nat.add_assoc, Nat.add_comm] using h

/-- Exact running time of the restoring word macro. -/
def ticks (x d : List Bool) : ℕ :=
  2 * x.length + 5 * d.length + 3 +
    if d.any id then x.length * (10 * d.length + 4) + 1 else d.length + 3 * x.length + 2

theorem divideRun (x d : List Bool) :
    let out := divideWords x d
    Run (ticks x d) .reverseInput ⟨x,[],d,[],[],[],[],[]⟩
      .done ⟨[],[],d,out.2,out.1,[],[],[]⟩ := by
  have hi := initRun x d
  cases hz : d.any id with
  | false =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hi
    simpa only [divideWords, ticks, hz, Bool.false_eq_true, ↓reduceIte] using
      hi.trans (zeroRun x d)
  | true =>
    simp only [hz, ↓reduceIte] at hi
    have ho := outerRun x.reverse [] d
      (List.replicate d.length false) (by simp)
    have he := divideFeed_reverse d x []
    simp only [List.append_nil, divideFeed] at he
    simp only [he, List.length_reverse] at ho
    simpa only [divideWords, ticks, hz, ↓reduceIte] using hi.trans ho

theorem ticks_le {x d : List Bool} (hlen : x.length = d.length) :
    ticks x d ≤ 12 * (x.length + 1)^2 := by
  unfold ticks
  rw [← hlen]
  split <;> ring_nf <;> omega

open BurstRAM PrivateRAM in
/-- Both RAM opcode results in little-endian bit-stack format. The same fixed
program table applies to every word width. -/
theorem divideWordRun {w : ℕ} (x d : Word w) :
    Run (ticks (wordBits x) (wordBits d)) .reverseInput
      ⟨wordBits x,[],wordBits d,[],[],[],[],[]⟩ .done
      ⟨[],[],wordBits d,wordBits (BinaryOp.mod.eval x d),wordBits (BinaryOp.div.eval x d),[],[],[]⟩ := by
  simpa only [divideWords_wordBits] using divideRun (wordBits x) (wordBits d)

/-- An extra instruction beyond the transition bound visits the accepting
halt. The deterministic division routine has exactly one accepting path. -/
theorem dividePaths {x d : List Bool} (hlen : x.length = d.length) :
    stackPaths code (12 * (x.length + 1)^2 + 1) .reverseInput
      (Data.mk x [] d [] [] [] [] []).stacks = 1 := by
  have hle := ticks_le hlen
  let spare := 12 * (x.length + 1)^2 - ticks x d
  have hfuel : 12 * (x.length + 1)^2 + 1 = (spare + 1) + ticks x d := by
    dsimp [spare]; omega
  rw [hfuel, (divideRun x d).paths (spare + 1)]
  rfl

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordScan.lean
section

/-!
# Finite stack controls for binary word scans

The first pass pops matching bits of the operands, applies the one-bit
transition, and pushes each result onto a temporary stack. The second pass
reverses that stack onto the output. The same fixed table works at every word
width. Its final control remembers the carry, borrow, or other Boolean flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape

/-- The two operand stacks, reversed temporary result and final output stack for a binary word
scan. -/
inductive ScanPort where
  | left | right | tmp | out
  deriving DecidableEq

instance : Fintype ScanPort := derive_fintype% _

/-- Control for reading paired operand bits, carrying the Boolean flag, emitting a temporary
result and reversing it onto the output. -/
inductive ScanState where
  | left (flag : Bool)
  | right (flag bit : Bool)
  | emit (out flag : Bool)
  | restore (flag : Bool)
  | put (flag bit : Bool)
  | done (flag : Bool)
  | reject
  deriving DecidableEq, Fintype

/-- Run the one-bit operation on corresponding bits and return the result in word order with
the final flag in control. -/
def scanCode (step : Bool → Bool → Bool → Bool × Bool) : StackCode ScanPort ScanState
  | .left c => .pop .left (fun | none => .restore c | some b => .right c b)
  | .right c b => .pop .right (fun | none => .reject | some d => .emit (step c b d).1 (step c b d).2)
  | .emit bit c => .push .tmp bit (.left c)
  | .restore c => .pop .tmp (fun | none => .done c | some b => .put c b)
  | .put c bit => .push .out bit (.restore c)
  | .done _ => .halt true
  | .reject => .halt false

/-- Install the supplied bit lists on the left, right, temporary and output ports of the scan. -/
def scanStacks (x y tmp out : List Bool) : Stacks ScanPort
  | .left => x
  | .right => y
  | .tmp => tmp
  | .out => out

private theorem write_left (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .left l = scanStacks l y t o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

private theorem write_right (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .right l = scanStacks x l t o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

private theorem write_tmp (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .tmp l = scanStacks x y l o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

private theorem write_out (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .out l = scanStacks x y t l := by
  funext k; cases k <;> simp [Function.update, scanStacks]

private theorem scan_first (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (x y t o : List Bool) (hlen : x.length = y.length) :
    StackRuns (scanCode step) (3 * x.length + 1) (.left c) (scanStacks x y t o)
      (.restore (scan step c x y).2) (scanStacks [] [] ((scan step c x y).1.reverse ++ t) o) := by
  induction x generalizing c y t with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp hlen.symm
    subst y
    have hp : StackStep (scanCode step) (.left c) (scanStacks [] [] t o)
        (.restore c) (scanStacks [] [] t o) := by
      simpa [write_left, scanStacks] using (StackStep.pop (s := scanStacks [] [] t o)
        (show scanCode step (.left c) = _ from rfl))
    exact .cons hp (.nil ..)
  | cons b xs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ys =>
      have hleft : StackStep (scanCode step) (.left c) (scanStacks (b :: xs) (d :: ys) t o)
          (.right c b) (scanStacks xs (d :: ys) t o) := by
        simpa [write_left, scanStacks] using (StackStep.pop (s := scanStacks (b :: xs) (d :: ys) t o)
          (show scanCode step (.left c) = _ from rfl))
      have hright : StackStep (scanCode step) (.right c b) (scanStacks xs (d :: ys) t o)
          (.emit (step c b d).1 (step c b d).2) (scanStacks xs ys t o) := by
        simpa [write_right, scanStacks] using (StackStep.pop (s := scanStacks xs (d :: ys) t o)
          (show scanCode step (.right c b) = _ from rfl))
      have hemit : StackStep (scanCode step) (.emit (step c b d).1 (step c b d).2) (scanStacks xs ys t o)
          (.left (step c b d).2) (scanStacks xs ys ((step c b d).1 :: t) o) := by
        simpa [write_tmp, scanStacks] using (StackStep.push (s := scanStacks xs ys t o)
          (show scanCode step (.emit (step c b d).1 (step c b d).2) = _ from rfl))
      simpa only [scan, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons, Nat.mul_succ, Nat.add_assoc] using
          StackRuns.cons hleft (.cons hright (.cons hemit (ih _ _ _ (Nat.succ.inj hlen))))

private theorem scan_restore (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (t o : List Bool) :
    StackRuns (scanCode step) (2 * t.length + 1) (.restore c) (scanStacks [] [] t o)
      (.done c) (scanStacks [] [] [] (t.reverse ++ o)) := by
  induction t generalizing o with
  | nil =>
    have hpop : StackStep (scanCode step) (.restore c) (scanStacks [] [] [] o)
        (.done c) (scanStacks [] [] [] o) := by
      simpa [write_tmp, scanStacks] using (StackStep.pop (s := scanStacks [] [] [] o)
        (show scanCode step (.restore c) = _ from rfl))
    exact .cons hpop (.nil ..)
  | cons b t ih =>
    have hpop : StackStep (scanCode step) (.restore c) (scanStacks [] [] (b :: t) o)
        (.put c b) (scanStacks [] [] t o) := by
      simpa [write_tmp, scanStacks] using (StackStep.pop (s := scanStacks [] [] (b :: t) o)
        (show scanCode step (.restore c) = _ from rfl))
    have hpush : StackStep (scanCode step) (.put c b) (scanStacks [] [] t o)
        (.restore c) (scanStacks [] [] t (b :: o)) := by
      simpa [write_out, scanStacks] using (StackStep.push (s := scanStacks [] [] t o)
        (show scanCode step (.put c b) = _ from rfl))
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, Nat.mul_succ, Nat.add_assoc] using StackRuns.cons hpop (.cons hpush (ih _))

/-- Both inputs are consumed. The output stack receives the little-endian
result. The scratch stack is empty and the final flag is retained. -/
theorem scanRuns (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (x y o : List Bool) (hlen : x.length = y.length) :
    StackRuns (scanCode step) (5 * x.length + 2) (.left c) (scanStacks x y [] o)
      (.done (scan step c x y).2) (scanStacks [] [] [] ((scan step c x y).1 ++ o)) := by
  have hf := scan_first step c x y [] o hlen
  simp only [List.append_nil] at hf
  have hr := scan_restore step (scan step c x y).2 (scan step c x y).1.reverse o
  simp only [List.reverse_reverse, List.length_reverse, length_scan step c x y hlen] at hr
  convert hf.trans hr using 1
  omega

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeWordSimple.lean
section

/-!
# Arithmetic and logical RAM opcodes in the finite scan control

Addition and subtraction discard the final overflow bit. Parallel Boolean
operations use a dummy flag. The same subtraction run retains the unsigned
comparison result in its final state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- RAM operations computable by scanning pairs of corresponding bits with a single Boolean
carry or borrow. -/
inductive ScanOp where
  | add | sub | bitAnd | bitOr | bitXor
  deriving DecidableEq

/-- Identify the bit-scan operation with the corresponding binary RAM opcode. -/
def ScanOp.opcode : ScanOp → BinaryOp
  | .add => .add
  | .sub => .sub
  | .bitAnd => .bitAnd
  | .bitOr => .bitOr
  | .bitXor => .bitXor

/-- Compute one output bit and the next carry or borrow. Bitwise logical operations compute the
output without a carry. -/
def ScanOp.step : ScanOp → Bool → Bool → Bool → Bool × Bool
  | .add => addBit
  | .sub => subBit
  | .bitAnd => fun _ a b => (a && b, false)
  | .bitOr => fun _ a b => (a || b, false)
  | .bitXor => fun _ a b => (a ^^ b, false)

private theorem addScan_wordBits {w : ℕ} (a b : Word w) :
    (addScan false (wordBits a) (wordBits b)).1 = wordBits (a + b) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_addScan (c := false) hlen
  simp only [length_wordBits] at hr
  have hv := addScan_spec (c := false) hlen
  simp only [length_wordBits, value_wordBits, Bool.toNat_false, Nat.add_zero] at hv
  have hlo := value_lt (addScan false (wordBits a) (wordBits b)).1
  rw [hr] at hlo
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_add, ← hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

private theorem subScan_wordBits {w : ℕ} (a b : Word w) :
    (subScan false (wordBits a) (wordBits b)).1 = wordBits (a - b) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_subScan (c := false) hlen
  simp only [length_wordBits] at hr
  have hv := subScan_spec (c := false) hlen
  simp only [length_wordBits, value_wordBits, Bool.toNat_false, Nat.add_zero] at hv
  have hlo := value_lt (subScan false (wordBits a) (wordBits b)).1
  rw [hr] at hlo
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_sub]
  have hb := b.isLt
  cases h : (subScan false (wordBits a) (wordBits b)).2
  · simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hv
    have he : 2^w - b.val + a.val = value (subScan false (wordBits a) (wordBits b)).1 + 2^w := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hlo]
  · simp only [h, Bool.toNat_true, Nat.mul_one] at hv
    have he : 2^w - b.val + a.val = value (subScan false (wordBits a) (wordBits b)).1 := by omega
    rw [he, Nat.mod_eq_of_lt hlo]

private theorem logic_wordBits {w : ℕ} (op : Bool → Bool → Bool) (hzero : op false false = false)
    (a b : Word w) : (logicScan op (wordBits a) (wordBits b)).1 =
      wordBits (Fin.ofNat (2^w) (Nat.bitwise op a.val b.val)) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_scan (fun _ x y => (op x y, false)) false _ _ hlen
  have hs := logicScan_spec hzero hlen
  have hlo := value_lt (logicScan op (wordBits a) (wordBits b)).1
  change (logicScan op (wordBits a) (wordBits b)).1.length = _ at hr
  rw [hr, length_wordBits] at hlo
  simp only [value_wordBits] at hs
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_ofNat, ← hs, Nat.mod_eq_of_lt hlo]

theorem ScanOp.result_wordBits {w : ℕ} (op : ScanOp) (a b : Word w) :
    (scan op.step false (wordBits a) (wordBits b)).1 = wordBits (op.opcode.eval a b) := by
  cases op with
  | add => exact addScan_wordBits ..
  | sub => exact subScan_wordBits ..
  | bitAnd => exact logic_wordBits (· && ·) rfl a b
  | bitOr => exact logic_wordBits (· || ·) rfl a b
  | bitXor => exact logic_wordBits (· ^^ ·) rfl a b

/-- Literal bit-stack executions of all five linear-time binary opcodes. -/
theorem ScanOp.word_run {w : ℕ} (op : ScanOp) (a b : Word w) :
    StackRuns (scanCode op.step) (5 * w + 2) (.left false) (scanStacks (wordBits a) (wordBits b) [] [])
      (.done (scan op.step false (wordBits a) (wordBits b)).2)
      (scanStacks [] [] [] (wordBits (op.opcode.eval a b))) := by
  simpa only [length_wordBits, op.result_wordBits, List.append_nil] using
    scanRuns op.step false (wordBits a) (wordBits b) [] (by simp)

/-- Unsigned comparison of the operands can branch directly on the final
borrow of the subtraction scan. -/
theorem subScan_borrow {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (subScan c x y).2 = true ↔ value x < value y + c.toNat := by
  have hv := subScan_spec (c := c) hlen
  have hz := value_lt (subScan c x y).1
  rw [length_subScan hlen] at hz
  cases h : (subScan c x y).2 <;> simp only [h, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
    Nat.mul_one, Nat.add_zero] at hv <;> simp <;> omega

end TapeWord

end VPVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ParseBatchRecordsValid
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import OAI.Computability.VPVNP.MonicGraphRelation
import OAI.Computability.VPVNP.VerifierMachineSelector

-- OAI/Computability/BorderVNP/ParseBatchRawWord.lean
section

/-! # Converting raw parse-record fields to arithmetic words

The physical encoding puts the least significant bit first. The comparison and
arithmetic expressions read the most significant bit first, with zero extension
when a larger working width is needed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort

/-- Reading the low `w` bits from most to least significant reconstructs the residue. -/
theorem bigValue_testBit (w a : ℕ) :
    value (fun i : Fin w => a.testBit (w-1-i.val)) = a % 2^w := by
  induction w with
  | zero => simp [value, Nat.mod_one]
  | succ w ih =>
    have ht (i : Fin w) : w-i.succ.val = w-1-i.val := by
      simp only [Fin.val_succ]
      omega
    have hb : (a.testBit w).toNat = a / 2^w % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : a / 2^w % 2 = 1 <;> simp [h]
      omega
    simp only [value, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, ht, ih, hb,
      pow_succ, Nat.mod_mul (a := 2^w) (b := 2)]
    ring

/-- A constant width-`w` word in most-significant-bit-first order. -/
def constWord {ι : Type*} (w a : ℕ) : Fin w → Expr ι :=
  fun i => .const (a.testBit (w-1-i.val))

/-- A constant word has its prescribed value when the width is sufficient. -/
theorem constWord_value {ι : Type*} (z : ι → Bool) (w a : ℕ) (ha : a < 2^w) :
    wordValue z (constWord w a) = a :=
  (bigValue_testBit w a).trans (Nat.mod_eq_of_lt ha)

/-- Each constant output bit uses a single constant formula node. -/
theorem constWord_size {ι : Type*} (w a : ℕ) (i : Fin w) :
    ((constWord w a i : Expr ι)).size = 1 := rfl

/-- Reverse the bit order of one raw word and zero-pad it to the working width. -/
def rawWord {v : ℕ} (w : ℕ) (f : Fin 6) (i : Fin w) : Expr (BitSlot v) :=
  if h : w-1-i.val < v then .input (.inr (f, ⟨w-1-i.val,h⟩)) else .const false

/-- Extending a raw physical word preserves its unsigned value exactly. -/
theorem rawWord_value {v w : ℕ} (hw : v ≤ w) (f : Fin 6) (z : BitSlot v → Bool) :
    wordValue z (rawWord w f) = (fieldsOfBits z).word f := by
  let a := (RAMSerialization.wordBits v).symm (fun j => z (.inr (f,j)))
  have he (i : Fin w) : (rawWord w f i).eval z = a.val.testBit (w-1-i.val) := by
    by_cases hi : w-1-i.val < v
    · simp only [rawWord, hi, dite_eq_left, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
      exact (congrFun ((RAMSerialization.wordBits v).apply_symm_apply (fun j => z (.inr (f,j))))
        ⟨w-1-i.val, hi⟩).symm.trans (LiveHeader.testBit_wordBits a _).symm
    · have hlt := a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))
      simp [rawWord, hi, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        Nat.testBit_eq_false_of_lt hlt]
  simp only [wordValue, he, bigValue_testBit, word_fieldsOfBits]
  exact Nat.mod_eq_of_lt (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw))

/-- Every bit of an extended field costs exactly one node. -/
theorem rawWord_size {v w : ℕ} (f : Fin 6) (i : Fin w) :
    ((rawWord w f i : Expr (BitSlot v))).size = 1 := by
  unfold rawWord
  split <;> rfl

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueIndexScale.lean
section

/-! # Binary multiplication of the Laurent index fields by the fixed extraction power -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {I : Type*} [Fintype I] {w : ℕ}

private def digit (q : ℕ) (i : I) : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) :=
  let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
  let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
  if q % 2 = 1 then addWord (doubleWord acc) src else doubleWord acc

/-- Horner multiplication of every word by the same fixed `t`-bit natural number.
Each Horner step has its own gates and shares the preceding accumulator. -/
noncomputable def scale (I : Type*) [Fintype I] (w : ℕ) :
    ℕ → ℕ → Frame (I × Fin w) (I × Fin w)
  | 0, _ => (Frame.initial id).step fun _ => .const false
  | t+1, q => (scale I w t (q / 2)).withInput.step fun (i,j) => digit q i j

/-- Horner multiplication recovers the exact natural product whenever it fits the word. -/
theorem scale_value (t q : ℕ) (x : I × Fin w → Bool) (i : I)
    (hq : q < 2^t) (h : q * value (fun j => x (i,j)) < 2^w) :
    value (fun j => (scale I w t q).eval x (i,j)) = q * value (fun j => x (i,j)) := by
  induction t generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    subst q
    simp only [scale, Frame.step_eval, StatementCircuit.Expr.eval, Nat.zero_mul]
    simpa using bigValue_testBit w 0
  | succ t ih =>
    let a := value (fun j => x (i,j))
    let prev := scale I w t (q/2)
    let z := prev.withInput.eval x
    let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
    let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
    have hm := Nat.mod_add_div q 2
    have he : q / 2 < 2^t := by rw [pow_succ] at hq; omega
    have hsmall : (q/2) * a ≤ q * a := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    have ha := ih (q/2) he (hsmall.trans_lt h)
    have hacc : wordValue z acc = (q/2) * a := by
      simpa [wordValue,z,acc,prev,StatementCircuit.Expr.eval,a] using ha
    have hsrc : wordValue z src = a := by simp [wordValue,z,src,a,StatementCircuit.Expr.eval]
    have hd : 2 * ((q/2) * a) ≤ q*a := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hdouble := doubleWord_value z acc (by rw [hacc]; exact hd.trans_lt h)
    rw [hacc] at hdouble
    change value (fun j => ((prev.withInput.step (fun (k,l) => digit q k l)).eval x (i,j))) = q*a
    simp only [Frame.step_eval, digit]
    split_ifs with hp
    · change wordValue z (addWord (doubleWord acc) src) = q*a
      have heq : 2 * ((q/2)*a) + a = q*a := by
        calc
          _ = (2*(q/2)+1)*a := by ring
          _ = q*a := by congr 1; omega
      rw [addWord_value z _ _ (by rw [hdouble,hsrc,heq]; exact h),hdouble,hsrc,heq]
    · change wordValue z (doubleWord acc) = q*a
      rw [hdouble, ← Nat.mul_assoc]
      congr 1
      omega

omit [Fintype I] in
private theorem digit_size (q : ℕ) (i : I) (j : Fin w) :
    (digit q i j).size ≤ 64*(w+1) := by
  unfold digit
  split
  · exact (sumWord_size_le false _ _ 1 (fun l => doubleWord_size_le _ 1 (fun _ => le_rfl) l)
      (fun _ => le_rfl) j).trans (by omega)
  · exact (doubleWord_size_le _ 1 (fun _ => le_rfl) j).trans (by omega)

/-- All coordinate products use at most a cubic number of gates in word width and a
linear number in the number of input coordinates. -/
theorem scale_size (t q : ℕ) :
    (scale I w t q).size ≤ (t+1) * (Fintype.card I * w * (64*(w+1))) := by
  induction t generalizing q with
  | zero =>
    refine ((Frame.initial (id : I × Fin w → I × Fin w)).step_size_le _ 1
      (fun _ => le_rfl)).trans ?_
    simp only [Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add,one_mul,mul_one]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | succ t ih =>
    have hh := (scale I w t (q/2)).withInput.step_size_le
      (fun (i,j) => digit q i j) (64*(w+1)) (fun (i,j) => digit_size q i j)
    simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
    exact hh.trans ((Nat.add_le_add_right (ih (q/2)) _).trans_eq
      (Nat.succ_mul (t+1) _).symm)

end ResidueIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchChildWords.lean
section

/-! # Address and label words emitted by a binary parse record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Three extra address bits suffice for all intermediate calculations on a whole tree. -/
def workingWidth (m g n : ℕ) := recordWidth m g n + 3

/-- The widened word range contains all input bounds and all addresses up to four
times the largest field bound. -/
theorem workingWidth_bound (m g n : ℕ) :
    4*max m (max g n) + 2 < 2 ^ workingWidth m g n := by
  have h : max m (max g n)+1 ≤ 2^recordWidth m g n :=
    Nat.le_pow_clog (by decide) _
  simp only [workingWidth, pow_add]
  omega

/-- Six most-significant-bit-first output words: left address, layer, state and then
right address, layer, state. These outputs are consumed only on a binary record. -/
def requestWordExpr (m g n u : ℕ) :
    Fin 6 → Fin (workingWidth m g n) → Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let b := rawWord w 2
  ![constWord w (u+1), b, rawWord w 3,
    addWord (constWord w (u+2)) (doubleWord b),
    subWord (rawWord w 1) (incWord b), rawWord w 4]

/-- Mathematical payload of the six words from one binary production. -/
def requestValues {g n : ℕ} (u : ℕ) (d : Fin n) (b : Fin d.val) (i j : Fin g) : Fin 6 → ℕ :=
  ![u+1, b.val, i.val, u+2*(b.val+1), d.val-1-b.val, j.val]

/-- Every word of the two requests decodes to its unbounded natural number. In particular
no wrapping address or borrow changes a lookup in a valid block. -/
theorem requestWordExpr_eval {m g n : ℕ} (u : ℕ) (hu : u < 2*n)
    (a : Fin n) (h i j : Fin g) (b : Fin a.val)
    (z : BitSlot (recordWidth m g n) → Bool)
    (hz : fieldsOfBits z = pack (.inr ⟨a, h, b, i, j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n))
    (k : Fin 6) :
    wordValue z (requestWordExpr m g n u k) = requestValues u a b i j k := by
  let w := workingWidth m g n
  have hh := workingWidth_bound m g n
  have ha := a.isLt
  have hb := b.isLt
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have val (l : Fin 6) : wordValue z (rawWord w l) =
      (pack (.inr ⟨a,h,b,i,j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n)).word l := by
    rw [rawWord_value hw, hz]
  have hsplit : wordValue z (rawWord w 2) = b.val := val 2
  have hlayer : wordValue z (rawWord w 1) = a.val := val 1
  have hdouble := doubleWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hinc := incWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hc := constWord_value z w (u+2) (by dsimp [w]; omega)
  have hadd := addWord_value z (constWord w (u+2)) (doubleWord (rawWord w 2))
    (by rw [hc, hdouble, hsplit]; dsimp [w]; omega)
  have hsub := subWord_value z (rawWord w 1) (incWord (rawWord w 2)) (by rw [hinc, hlayer, hsplit]; omega)
  fin_cases k
  · exact constWord_value z w _ (by dsimp [w]; omega)
  · exact val 2
  · exact val 3
  · change wordValue z (addWord (constWord w (u+2)) (doubleWord (rawWord w 2))) = u+2*(b.val+1)
    rw [hadd, hc, hdouble, hsplit]
    omega
  · change wordValue z (subWord (rawWord w 1) (incWord (rawWord w 2))) = a.val-1-b.val
    rw [hsub, hlayer, hinc, hsplit]
    omega
  · exact val 4

/-- Every request bit has quadratic formula size even if its ripple carry is copied.
There are six words of these bits per row. -/
theorem requestWordExpr_size (m g n u : ℕ) (k : Fin 6) (j : Fin (workingWidth m g n)) :
    (requestWordExpr m g n u k j).size ≤ 300*(workingWidth m g n+1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have inc (i : Fin w) : ((incWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 16*w+22 :=
    sumWord_size_le true _ _ 1 (raw 2) (fun _ => le_rfl) i
  have hd (i : Fin w) : ((doubleWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 1 :=
    doubleWord_size_le _ 1 (raw 2) i
  have hsum := sumWord_size_le false _ _ 1 (con (u+2)) hd j
  have hsub := subWord_size_le (rawWord w 1) (incWord (rawWord w 2)) (16*w+22)
    (fun i => (raw 1 i).trans (by omega)) inc j
  change _ ≤ 300*(w+1)^2
  fin_cases k
  · change 1 ≤ _; nlinarith
  · exact (raw 2 j).trans (by nlinarith)
  · exact (raw 3 j).trans (by nlinarith)
  · exact hsum.trans (by nlinarith)
  · exact hsub.trans (by nlinarith)
  · exact (raw 4 j).trans (by nlinarith)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchRawFormat.lean
section

/-! # Field checks on the physical parse-record input pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

private def operand (m g n w v : ℕ) : FormatWord → Fin w → Expr (BitSlot v)
  | .parent => rawWord w 0
  | .layer => rawWord w 1
  | .split => rawWord w 2
  | .left => rawWord w 3
  | .right => rawWord w 4
  | .position => rawWord w 5
  | .variables => constWord w m
  | .states => constWord w g
  | .layers => constWord w n
  | .zero => constWord w 0

private def pins (m g n : ℕ) :
    FormatPin (recordWidth m g n + 3) → Expr (BitSlot (recordWidth m g n))
  | .inl t => .input (.inl t)
  | .inr (f,i) => operand m g n _ _ f i

/-- Evaluate the range and padding tests on the actual guessed record, supplying the
bounds as constants and converting its six numerical fields to the working bit order. -/
def rawFormat (m g n : ℕ) : Expr (BitSlot (recordWidth m g n)) :=
  plugExpr (pins m g n) (formatExpr (recordWidth m g n+3))

/-- Acceptance of the physical expression is precisely successful canonical decoding. -/
theorem rawFormat_eval (m g n : ℕ) (z : BitSlot (recordWidth m g n) → Bool) :
    (rawFormat m g n).eval z = true ↔ ∃ t, unpack m g n (fieldsOfBits z) = some t := by
  let w := recordWidth m g n + 3
  let y (i : FormatPin w) := (pins m g n i).eval z
  have hmax : max m (max g n) < 2^w := by
    have h : max m (max g n) + 1 ≤ 2^recordWidth m g n := Nat.le_pow_clog (by decide) _
    exact (Nat.lt_of_succ_le h).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have hf (f : FormatWord) : formatWord y f = wordValue z (operand m g n w _ f) := rfl
  have hz : formatWord y .zero = 0 := (hf _).trans (constWord_value z w 0 (by positivity))
  have hm : formatWord y .variables = m := (hf _).trans (constWord_value z w m (by omega))
  have hg : formatWord y .states = g := (hf _).trans (constWord_value z w g (by omega))
  have hn : formatWord y .layers = n := (hf _).trans (constWord_value z w n (by omega))
  have hw : recordWidth m g n ≤ w := by dsimp [w]; omega
  have hfields : fieldsFromPins y = fieldsOfBits z := by
    simp only [fieldsFromPins, hf, operand, rawWord_value hw, Fields.word]
    rfl
  rw [rawFormat, plugExpr_eval]
  exact (formatExpr_eval y hz).trans (by rw [hm, hg, hn, hfields])

/-- Physical bit selection and fixed bounds retain the original linear size estimate. -/
theorem rawFormat_size (m g n : ℕ) : (rawFormat m g n).size ≤ 165*(recordWidth m g n+3)+40 := by
  have hs (i : FormatPin (recordWidth m g n+3)) : (pins m g n i).size ≤ 1 := by
    rcases i with t | ⟨f,i⟩
    · exact le_rfl
    · cases f <;> simp [pins, operand, rawWord_size, constWord_size]
  exact (plugExpr_size _ _ le_rfl hs).trans (by simpa only [Nat.mul_one] using formatExpr_size _)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchRowFrame.lean
section

/-!
# Physical Boolean frame for the rows of a parse block

The first output flag tests the canonical encoding, the record interval, and the label
of the root. The second flag identifies rows that emit child reads. The six output
words give the two addresses and their expected layer/state payloads. The raw inputs
remain available to the other parts of the batched verifier for leaf and weight checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

private def eqWord {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) : Expr ι :=
  (wordLE a b).and (wordLE b a)

private theorem eqWord_eval {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) (z : ι → Bool) :
    (eqWord a b).eval z = true ↔ wordValue z a = wordValue z b := by
  simp only [eqWord, StatementCircuit.Expr.eval, wordLE_eval, Bool.and_eq_true, decide_eq_true_eq]
  exact le_antisymm_iff.symm

private theorem eqWord_size {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι)
    (ha : ∀ k, (a k).size ≤ 1) (hb : ∀ k, (b k).size ≤ 1) :
    (eqWord a b).size ≤ 30*w+3 := by
  have h := wordLE_size a b (by decide : 1 ≤ 1) ha hb
  have h' := wordLE_size b a (by decide : 1 ≤ 1) hb ha
  simp only [eqWord, StatementCircuit.Expr.size]
  omega

/-- Actual AND/OR/NOT check on one raw row, including the fixed state at index zero. -/
def localFlag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let root := if u.val = 0 then
    (eqWord (rawWord w 1) (constWord w d.val)).and (eqWord (rawWord w 0) (constWord w h.val))
    else .const true
  let inside := wordLE (rawWord w 1) (constWord w ((2*d.val - u.val)/2))
  (rawFormat m g n).and (inside.and root)

/-- The three local tests hold exactly when this row is a canonical label, fits in
its interval, and has the prescribed layer and state if it is at the root. -/
theorem localFlag_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : BitSlot (recordWidth m g n) → Bool) :
    (localFlag m d h u).eval z = true ↔
      ∃ t, unpack m g n (fieldsOfBits z) = some t ∧ u.val + 2*depth t < 2*d.val+1 ∧
        (u.val = 0 → depth t = d.val ∧ state t = h) := by
  let w := workingWidth m g n
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have hW := workingWidth_bound m g n
  have hidx := u.isLt
  have hd := d.isLt
  have hg := h.isLt
  have layer := rawWord_value hw 1 z
  have parent := rawWord_value hw 0 z
  change wordValue z (rawWord w 1) = (fieldsOfBits z).layer at layer
  change wordValue z (rawWord w 0) = (fieldsOfBits z).parent at parent
  have cb := constWord_value z w ((2*d.val-u.val)/2) (by dsimp [w]; omega)
  have cd := constWord_value z w d.val (by dsimp [w]; omega)
  have ch := constWord_value z w h.val (by dsimp [w]; omega)
  have payload {t : GrammarLabel (Fin m × Bool) (Fin g) n} (ht : unpack m g n (fieldsOfBits z) = some t) :
      (fieldsOfBits z).layer = depth t ∧ (fieldsOfBits z).parent = (state t).val := by
    rw [unpack_eq_some_iff.mp ht]
    rcases t with t | ⟨a,i,b,j,k⟩ <;> exact ⟨rfl,rfl⟩
  change ((rawFormat m g n).and ((wordLE (rawWord w 1) (constWord w ((2*d.val-u.val)/2))).and
    (if u.val = 0 then (eqWord (rawWord w 1) (constWord w d.val)).and
      (eqWord (rawWord w 0) (constWord w h.val)) else .const true))).eval z = true ↔ _
  by_cases hu : u.val = 0
  · simp only [hu, ite_true, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, eqWord_eval, layer, parent, cd, ch, true_implies,
      Nat.sub_zero, Nat.zero_add] at cb ⊢
    rw [cb]
    constructor
    · rintro ⟨⟨t,ht⟩, hl, he, hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨t,ht,by omega, by omega, Fin.ext (hS.symm.trans hs)⟩
    · rintro ⟨t,ht,hl,he,hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨⟨t,ht⟩, by omega, hL.trans he, hS.trans (congrArg Fin.val hs)⟩
  · simp only [hu, ite_false, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, layer, cb, and_true, false_implies]
    constructor
    · rintro ⟨⟨t, ht⟩, hle⟩
      have hh := (payload ht).1
      exact ⟨t, ht, by omega⟩
    · rintro ⟨t, ht, hle⟩
      have hh := (payload ht).1
      exact ⟨⟨t,ht⟩, by omega⟩

private theorem localFlag_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    (localFlag m d h u).size ≤ 300*(workingWidth m g n + 1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have hf : (rawFormat m g n).size ≤ 165*w+40 := rawFormat_size ..
  have hi := wordLE_size _ _ (by decide : 1 ≤ 1) (raw 1) (con ((2*d.val-u.val)/2))
  have hd := eqWord_size _ _ (raw 1) (con d.val)
  have hh := eqWord_size _ _ (raw 0) (con h.val)
  change _ ≤ 300*(w+1)^2
  unfold localFlag
  split <;> simp only [StatementCircuit.Expr.size] <;> nlinarith

/-- The outputs for one row. Words are ordered as left and right address/layer/state
triples, with the most significant bit first. -/
def rowExpressions {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    BitSlot (workingWidth m g n) → Expr (BitSlot (recordWidth m g n))
  | .inl false => localFlag m d h u
  | .inl true => .input (.inl false)
  | .inr (k,j) => requestWordExpr m g n u.val k j

/-- Parallel local frame over one tree's entire block, taking the raw record bits as its inputs. -/
noncomputable def rowFrame {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    Frame (Fin (2*d.val+1) × BitSlot (recordWidth m g n))
      (Fin (2*d.val+1) × BitSlot (workingWidth m g n)) :=
  (Frame.initial id).step fun (t : Fin (2*d.val+1) × BitSlot (workingWidth m g n)) =>
    (rowExpressions m d h t.1 t.2).rename (fun i => (t.1,i))

/-- Each row is read directly from its own physical bits. -/
theorem rowFrame_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) (i : BitSlot (workingWidth m g n)) :
    (rowFrame m d h).eval z (u,i) = (rowExpressions m d h u i).eval (fun j => z (u,j)) := by
  simp [rowFrame]

/-- The frame's format/interval/root output is equivalent to the exact local conditions. -/
theorem rowFrame_valid {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl false) = true ↔
      ∃ t, unpack m g n (fieldsOfBits fun j => z (u,j)) = some t ∧
        u.val + 2*depth t < 2*d.val+1 ∧ (u.val = 0 → depth t = d.val ∧ state t = h) := by
  rw [rowFrame_eval]
  exact localFlag_eval ..

/-- The second flag is the raw row's binary-production tag. -/
theorem rowFrame_tag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl true) = z (u,.inl false) :=
  rowFrame_eval ..

/-- The selected word on a checked production has the exact address, layer, or state
of the appropriate child. -/
theorem rowFrame_requestWords {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool)
    (a : Fin n) (v i j : Fin g) (b : Fin a.val)
    (hz : unpack m g n (fieldsOfBits fun k => z (u,k)) = some (.inr ⟨a,v,b,i,j⟩)) (k : Fin 6) :
    value (fun t => (rowFrame m d h).eval z (u,.inr (k,t))) = requestValues u.val a b i j k := by
  simp only [rowFrame_eval]
  exact requestWordExpr_eval u.val (by have := u.isLt; have := d.isLt; omega) a v i j b _
    (unpack_eq_some_iff.mp hz) k

/-- The total AND/OR/NOT gate count is linear in the number of rows times a cubic
polynomial in the working width. -/
theorem rowFrame_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    let w := workingWidth m g n
    (rowFrame m d h).size ≤ (2*d.val+1) * (2+6*w) * (300*(w+1)^2) := by
  let w := workingWidth m g n
  apply (Frame.step_size_le _ _ (300*(w+1)^2) ?_).trans
  · simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, card_bitSlot]
    rfl
  · rintro ⟨u, flag | ⟨k,j⟩⟩ <;> rw [StatementCircuit.Expr.size_rename]
    · cases flag
      · exact localFlag_size ..
      · exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos w) _))
    · exact requestWordExpr_size ..

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchTwoReads.lean
section

/-! # Two simultaneous child reads per preorder row

Each physical slot carries a table entry or one of the two proposed child
records. Inactive and padding slots repeat a table entry, introducing no
additional choices. A single Batcher sort and adjacent scan checks all reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TwoReads

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort BorderVNP.ParseBatchLookup
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {ι : Type*} {J a p : ℕ}

/-- Live fields for the table value and two requested address/value pairs per row. -/
structure Columns (ι : Type*) (J a p : ℕ) where
  /-- Table row payload. -/
  table : Fin J → Fin p → Expr ι
  /-- Only binary productions issue child reads. -/
  active : Fin J → Expr ι
  /-- The two child addresses, encoded most significant bit first. -/
  address : Fin J → Bool → Fin a → Expr ι
  /-- The depth and state requested at each child. -/
  payload : Fin J → Bool → Fin p → Expr ι

/-- The payload returned by a simultaneous read must equal the proposed payload.
An out-of-range address has no row that could satisfy this condition. -/
def Checks (c : Columns ι J a p) (z : ι → Bool) : Prop :=
  ∀ u side, (c.active u).eval z = true → ∃ v : Fin J,
    v.val = value (fun k => (c.address u side k).eval z) ∧
      (fun k => (c.table v k).eval z) = fun k => (c.payload u side k).eval z

/-- Number of Batcher address bits needed for the table and both reads. -/
def sortBits (J : ℕ) := Nat.clog 2 (3*J)

private def index (hJ : 0 < J) (lane : Fin (2^(sortBits J))) : Fin J :=
  ⟨lane.val % J, Nat.mod_lt _ hJ⟩

private def side (J : ℕ) (lane : Fin (2^(sortBits J))) : Option Bool :=
  if lane.val / J = 1 then some false else if lane.val / J = 2 then some true else none

private def position (u : Fin J) (t : Fin 3) : Fin (2^(sortBits J)) :=
  ⟨t.val*J+u.val, lt_of_lt_of_le (by have := t.isLt; have := u.isLt; nlinarith) (Nat.le_pow_clog (by decide) _)⟩

private theorem index_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) : index hJ (position u t) = u := by
  apply Fin.ext
  simp only [index, position, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]

private theorem side_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) :
    side J (position u t) = if t.val = 1 then some false else if t.val = 2 then some true else none := by
  simp [side, position, Nat.mul_comm t.val J, Nat.mul_add_div hJ, Nat.div_eq_of_lt u.isLt]

private def tableAt (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) : Option (Fin p → Bool) :=
  if h : k < J then some (fun j => (c.table ⟨k,h⟩ j).eval z) else none

private theorem tableAt_iff (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) (out : Fin p → Bool) :
    tableAt c z k = some out ↔ ∃ v : Fin J, v.val = k ∧ (fun j => (c.table v j).eval z) = out := by
  constructor
  · unfold tableAt
    split
    · intro he; exact ⟨_,rfl,Option.some.inj he⟩
    · simp
  · rintro ⟨v,rfl,rfl⟩
    simp [tableAt, v.isLt]

private def tableRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) : Row (Fin p → Bool) :=
  ⟨u.val, false, fun k => (c.table u k).eval z⟩

private def childRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) (s : Bool) : Row (Fin p → Bool) :=
  ⟨value (fun k => (c.address u s k).eval z), true, fun k => (c.payload u s k).eval z⟩

private def row (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) (lane : Fin (2^(sortBits J))) :
    Row (Fin p → Bool) :=
  let u := index hJ lane
  match side J lane with
  | none => tableRow c z u
  | some s => if (c.active u).eval z then childRow c z u s else tableRow c z u

private theorem spec (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    TableSpec (tableAt c z) (row hJ c z) := by
  constructor
  · intro lane
    cases hs : side J lane with
    | none => simp [row, hs, tableAt, tableRow, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z <;>
        simp [row, hs, ha, tableAt, tableRow, childRow, (index hJ lane).isLt]
  · intro k val hv
    obtain ⟨u,hu,_⟩ := (tableAt_iff c z k val).mp hv
    refine ⟨position u 0, ?_⟩
    simpa [row, index_position, side_position hJ, tableRow] using hu

private theorem rows_check_iff (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    (∀ lane, tableAt c z (row hJ c z lane).address = some (row hJ c z lane).payload) ↔ Checks c z := by
  constructor
  · intro h u s ha
    let t : Fin 3 := if s then 2 else 1
    have hh := h (position u t)
    cases s <;> simpa [row, index_position, side_position hJ, t, ha, childRow, tableAt_iff] using hh
  · intro h lane
    cases hs : side J lane with
    | none => simp [row, hs, tableRow, tableAt, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z with
      | false => simp [row, hs, ha, tableRow, tableAt, (index hJ lane).isLt]
      | true =>
        simpa [row, hs, ha, childRow, tableAt_iff] using h (index hJ lane) s ha

private def tableKey (c : Columns ι J a p) (u : Fin J) :=
  bits (ParseRecords.constWord a u.val) (.const false) (c.table u)

private def requestKey (c : Columns ι J a p) (u : Fin J) (s : Bool) :=
  bits (c.address u s) (.const true) (c.payload u s)

/-- Pack the table and both conditional read requests into a power-of-two block. -/
def expr (hJ : 0 < J) (c : Columns ι J a p) (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) :
    Expr ι :=
  let u := index hJ lane
  match side J lane with
  | none => tableKey c u k
  | some s => mux (c.active u) (requestKey c u s k) (tableKey c u k)

private theorem decoded (hJ : 0 < J) (hwidth : J ≤ 2^a) (c : Columns ι J a p) (z : ι → Bool)
    (lane : Fin (2^(sortBits J))) :
    fromWord p (selectedPayload a id) (fun k => (expr hJ c lane k).eval z) = row hJ c z lane := by
  let E := fun e : Expr ι => e.eval z
  have tableDecoded (u : Fin J) : fromWord p (selectedPayload a id) (E ∘ tableKey c u) = tableRow c z u := by
    simp only [tableKey, map_bits, fromWord_bits, selectedPayload_bits]
    have h := ParseRecords.constWord_value z a u.val (u.isLt.trans_le hwidth)
    exact congrArg (fun v => Row.mk v false (E ∘ c.table u)) h
  have requestDecoded (u : Fin J) (s : Bool) :
      fromWord p (selectedPayload a id) (E ∘ requestKey c u s) = childRow c z u s := by
    simp only [requestKey, map_bits, fromWord_bits, selectedPayload_bits]
    rfl
  cases hs : side J lane with
  | none => simpa [expr, row, hs, E, Function.comp_def] using tableDecoded (index hJ lane)
  | some s =>
    cases ha : (c.active (index hJ lane)).eval z with
    | false => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using tableDecoded (index hJ lane)
    | true => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using requestDecoded (index hJ lane) s

/-- Compile simultaneous child lookups into a Boolean frame after any preceding shared gates. -/
noncomputable def frame {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι)
    (hJ : 0 < J) (c : Columns ι J a p) : Frame σ Unit :=
  lookupFrame (f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) id

/-- The emitted gates check both child requests at every active row. -/
theorem frame_eval {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (hwidth : J ≤ 2^a) (c : Columns ι J a p) (x : σ → Bool) :
    (frame f hJ c).eval x () = true ↔ Checks c (f.eval x) := by
  let g := f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2
  let z := f.eval x
  have dec (i) : fromWord p (selectedPayload a id) (fun k => g.eval x (i,k)) = row hJ c z i := by
    simpa only [g, z, Frame.step_eval] using decoded hJ hwidth c z i
  have htable : TableSpec (tableAt c z) (fun i => fromWord p (selectedPayload a id) (fun k => g.eval x (i,k))) := by
    simpa only [dec] using spec hJ c z
  change (lookupFrame g id).eval x () = true ↔ _
  rw [lookupFrame_eval g id x (tableAt c z) htable, ← rows_check_iff hJ c z]
  apply forall_congr'
  intro i
  rw [← dec i, row_from_pins]
  rfl

/-- Each primitive field bit is a wire selection or constant in a packed child lookup. -/
def UnitFields (c : Columns ι J a p) : Prop :=
  (∀ u j, (c.table u j).size ≤ 1) ∧ (∀ u, (c.active u).size ≤ 1) ∧
  (∀ u s j, (c.address u s j).size ≤ 1) ∧ (∀ u s j, (c.payload u s j).size ≤ 1)

private theorem expr_size (c : Columns ι J a p) (h : UnitFields c) (hJ : 0 < J)
    (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) : (expr hJ c lane k).size ≤ 8 := by
  have hh (u : Fin J) : ∀ k, (tableKey c u k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (ParseRecords.constWord a u.val)
      (Fin.cons (.const false) (c.table u)) (fun _ => le_rfl) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.1 u j)
  have hq (u : Fin J) (s : Bool) : ∀ k, (requestKey c u s k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (c.address u s)
      (Fin.cons (.const true) (c.payload u s)) (h.2.2.1 u s) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.2.2.2 u s j)
  cases hs : side J lane with
  | none => simpa only [expr, hs] using (hh (index hJ lane) k).trans (by decide : 1 ≤ 8)
  | some s =>
    simp only [expr, hs, mux, StatementCircuit.Expr.size]
    have ha := h.2.1 (index hJ lane)
    have ht := hh (index hJ lane) k
    have hr := hq (index hJ lane) s k
    omega

/-- Gate cost including table packing, both reads, sorting, and the adjacent checks. -/
theorem frame_size {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (c : Columns ι J a p) (h : UnitFields c) :
    let b := sortBits J
    (frame f hJ c).size ≤ f.size + 2^b*((p+1)+a)*8 +
      b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11)+2 := by
  have hs := Frame.step_size_le f (fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) 8
    (fun i => expr_size c h hJ i.1 i.2)
  simp only [Pins, Fintype.card_prod, Fintype.card_fin] at hs
  exact (lookupFrame_size _ _).trans (by gcongr)

end TwoReads

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryFrameEncoding.lean
section

/-! # A single shared Boolean gate table for a geometry frame

The named outputs of a frame consist of words and a validity flag. The Cook–Levin
compiler emits its AND/NOT table from the frame's gate list. Selecting another
output changes only a reference. Primary inputs may be identified or pinned to
either Boolean constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding

open VPVNP VerifierNetwork

variable {σ τ : Type*} {o w : ℕ}

/-- Output words, indexed by word and bit, together with the validity flag. -/
abbrev Outputs (o w : ℕ) := (Fin o × Fin w) ⊕ Unit

/-- One AND/NOT program and references to all outputs of its geometry frame. -/
structure Table (σ : Type*) (o w : ℕ) where
  /-- Number of shared AND/NOT gates. -/
  size : ℕ
  /-- Ordered program containing the gates. -/
  program : BooleanTranscript.Program σ size
  /-- Reference to the validity flag. -/
  valid : Ref Bool σ size
  /-- References to the bits of all output words, in frame order. -/
  bit : Fin o → Fin w → Ref Bool σ size

/-- The scalar circuit used by the RAM's gate-table reader. -/
def Table.circuit (t : Table σ o w) : BooleanTranscript.Circuit σ t.size :=
  ⟨t.program, t.valid⟩

variable [Fintype σ]

private noncomputable def selected (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) : BooleanTranscript.Circuit τ (f.circuitSize i) :=
  CookCircuit.toTranscriptWith (f.core.toCircuit (Fintype.equivFin _ i))
    (pins ∘ (Fintype.equivFin σ).symm)

private theorem selected_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) (x : τ → Bool) :
    (selected f pins i).eval x = f.eval (fun j => (pins j).elim x id) i :=
  CookCircuit.toTranscriptWith_eval _ _ _

private theorem cast_program {k l : ℕ} (h : k = l)
    (p : BooleanTranscript.Program τ k) (r s : Ref Bool τ k) :
    ((h ▸ (⟨p, r⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) =
    ((h ▸ (⟨p, s⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) := by
  cases h
  rfl

private theorem selected_program (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i j : Outputs o w) : (selected f pins i).program = (selected f pins j).program := by
  unfold selected CookCircuit.toTranscriptWith
  apply cast_program

/-- Compile the gate list once and select all live outputs. The same primary input
can occur at several pins, and a pin can instead be a fixed constant. -/
noncomputable def compile (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) : Table τ o w where
  size := f.circuitSize (.inr ())
  program := (selected f pins (.inr ())).program
  valid := (selected f pins (.inr ())).output
  bit i j := (selected f pins (.inl (i, j))).output

/-- Translating all outputs together costs at most four gates per source gate. -/
theorem size_le (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) :
    (compile f pins).size ≤ 4 * f.size := f.circuitSize_le _

/-- The selected validity reference evaluates to the flag of the original frame. -/
theorem valid_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    (compile f pins).valid.read id x ((compile f pins).program.run x) =
      f.eval (fun j => (pins j).elim x id) (.inr ()) := selected_eval f pins _ x

/-- Every bit reference reads its corresponding frame output from the same run. -/
theorem bit_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (i : Fin o) (j : Fin w)
    (x : τ → Bool) :
    ((compile f pins).bit i j).read id x ((compile f pins).program.run x) =
      f.eval (fun a => (pins a).elim x id) (.inl (i, j)) := by
  change (selected f pins (.inl (i, j))).output.read id x
      ((selected f pins (.inr ())).program.run x) = _
  rw [selected_program f pins (.inr ()) (.inl (i, j))]
  exact selected_eval f pins _ x

end GeometryFrameEncoding

end BorderVNP
end Computability
end OAI

end

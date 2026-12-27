-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.RationalHitting.BinaryMultiply

-- OAI/Computability/RationalHitting/BinarySubtract.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Shift-and-add on explicit little-endian words. -/
def mulAccWord : List Bool → List Bool → List Bool → List Bool
  | _a, [], c => c
  | a, false::b, c => mulAccWord (false::a) b c
  | a, true::b, c => mulAccWord (false::a) b (addWord c a)

@[simp] theorem mulAccWord_value (a b c : List Bool) :
    wordValue (mulAccWord a b c) = wordValue c + wordValue a*wordValue b := by
  induction b generalizing a c with
  | nil => simp [mulAccWord,wordValue]
  | cons x b ih => cases x <;> simp [mulAccWord,wordValue,ih,addWord_value] <;> ring

lemma mulAccWord_length (a b c : List Bool) :
    (mulAccWord a b c).length ≤ c.length+b.length*(a.length+b.length) := by
  induction b generalizing a c with
  | nil => simp [mulAccWord]
  | cons x b ih =>
    cases x with
    | false =>
      have h := ih (false::a) c
      simp only [mulAccWord,List.length_cons] at *
      nlinarith
    | true =>
      have h := ih (false::a) (addWord c a)
      have hh := addWord_length c a
      simp only [mulAccWord,List.length_cons] at *
      nlinarith

/-- Registers: 0 multiplicand, 1 multiplier, 2 accumulator,
3 copied addend, 4/5/6 addition scratch, 7 copy scratch. -/
def mulBody : Program (Fin 8) := .branch 1 .skip
  (.seq (.drop 1) (.push 0 false))
  (.seq (.drop 1) (.seq (copy 0 3 7) (.seq (add 2 3 4 5 6) (.push 0 false))))

def mulLoop : Program (Fin 8) := .loop 1 mulBody

lemma eval_mulLoop (s : Store (Fin 8))
    (hf : ∀ k : Fin 8, 3 ≤ k.val → s k = []) (A C : ℕ)
    (hA : (s 0).length+(s 1).length ≤ A)
    (hC : (s 2).length+(s 1).length*((s 0).length+(s 1).length) ≤ C) :
    ∃ t ≤ (s 1).length*(A*(7*C+34)+23)+1,
      Eval mulLoop s
        (update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
          2 (mulAccWord (s 0) (s 1) (s 2))) t := by
  generalize he : s 1 = l at *
  induction l generalizing s with
  | nil =>
    have hh : update (update (update s 0 (s 0)) 1 []) 2 (s 2) = s := by
      ext k; fin_cases k <;> simp_all
    refine ⟨1,by simp,?_⟩
    change Eval mulLoop s (update (update (update s 0 (s 0)) 1 []) 2 (s 2)) 1
    rw [hh]
    exact Eval.whileNil he
  | cons x l ih =>
    let s₁ := update s 1 l
    have hd : Eval (Program.drop 1) s s₁ 1 := by simpa [s₁,he] using Eval.drop (1 : Fin 8) s
    cases x with
    | false =>
      let s₂ := update s₁ 0 (false::s 0)
      have hp : Eval (Program.push 0 false) s₁ s₂ 1 := by simpa [s₂,s₁] using Eval.push (0 : Fin 8) false s₁
      have hb : Eval mulBody s s₂ 4 := Eval.branchFalse he (Eval.seq hd hp)
      have hf₂ : ∀ k : Fin 8, 3 ≤ k.val → s₂ k = [] := by
        intro k hk; fin_cases k <;> simp_all [s₂,s₁]
      have hA₂ : (s₂ 0).length+(s₂ 1).length ≤ A := by simp [s₂,s₁]; simp only [List.length_cons] at hA; omega
      have hC₂ : (s₂ 2).length+(s₂ 1).length*((s₂ 0).length+(s₂ 1).length) ≤ C := by
        simp [s₂,s₁]; simp only [List.length_cons] at hC
        nlinarith
      obtain ⟨t,ht,hloop⟩ := ih s₂ hf₂ (by simp [s₂,s₁]) (by simpa [s₂,s₁] using hA₂) (by simpa [s₂,s₁] using hC₂)
      have h := Eval.whileCons (by simp [he]) hb hloop
      have heq :
        update (update (update s₂ 0 (List.replicate l.length false++s₂ 0)) 1 [])
          2 (mulAccWord (s₂ 0) l (s₂ 2)) =
        update (update (update s 0 (List.replicate (l.length+1) false++s 0)) 1 [])
          2 (mulAccWord (s 0) (false::l) (s 2)) := by
        ext k; fin_cases k <;> simp [s₂,s₁,mulAccWord,List.replicate_add,List.append_assoc]
      rw [heq] at h
      refine ⟨5+t,?_,by simpa [mulLoop] using h⟩
      simp only [List.length_cons]
      nlinarith
    | true =>
      have hc := eval_copy (a := (0 : Fin 8)) (b := 3) (tmp := 7) (by decide) (by decide) (by decide) s₁
      let s₂ := update (update s₁ 3 (s 0)) 7 []
      have hc' : Eval (copy 0 3 7) s₁ s₂ (7*(s 0).length+7) := by
        have h3 := hf 3 (by decide); have h7 := hf 7 (by decide)
        simpa [s₂,s₁,h3,h7] using hc
      obtain ⟨u,hu,ha⟩ := eval_add (a := (2 : Fin 8)) (b := 3) (out := 4) (tmp := 5) (flag := 6)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) s₂
      let s₃ := update (update (update (update (update s₂ 2 (addWord (s 2) (s 0))) 3 []) 4 []) 5 []) 6 []
      have ha' : Eval (add 2 3 4 5 6) s₂ s₃ u := by simpa [s₃,s₂,s₁] using ha
      let s₄ := update s₃ 0 (false::s 0)
      have hp : Eval (Program.push 0 false) s₃ s₄ 1 := by
        simpa [s₄,s₃,s₂,s₁] using Eval.push (0 : Fin 8) false s₃
      have hb : Eval mulBody s s₄ (6+(7*(s 0).length+7)+u) := by
        convert (Eval.branchTrue (p := Program.skip)
          (q := Program.seq (.drop 1) (.push 0 false)) he
          (Eval.seq hd (Eval.seq hc' (Eval.seq ha' hp)))) using 1 <;> first | rfl | omega
      have hf₄ : ∀ k : Fin 8, 3 ≤ k.val → s₄ k = [] := by
        intro k hk; fin_cases k <;> simp_all [s₄,s₃,s₂,s₁]
      have hA₄ : (s₄ 0).length+(s₄ 1).length ≤ A := by simp [s₄,s₃,s₂,s₁]; simp only [List.length_cons] at hA; omega
      have hC₄ : (s₄ 2).length+(s₄ 1).length*((s₄ 0).length+(s₄ 1).length) ≤ C := by
        have hh := addWord_length (s 2) (s 0)
        simp [s₄,s₃,s₂,s₁]; simp only [List.length_cons] at hC
        nlinarith
      obtain ⟨t,ht,hloop⟩ := ih s₄ hf₄ (by simp [s₄,s₃,s₂,s₁]) (by simpa [s₄,s₃,s₂,s₁] using hA₄) (by simpa [s₄,s₃,s₂,s₁] using hC₄)
      have h := Eval.whileCons (by simp [he]) hb hloop
      have heq :
        update (update (update s₄ 0 (List.replicate l.length false++s₄ 0)) 1 [])
          2 (mulAccWord (s₄ 0) l (s₄ 2)) =
        update (update (update s 0 (List.replicate (l.length+1) false++s 0)) 1 [])
          2 (mulAccWord (s 0) (true::l) (s 2)) := by
        have h3 := hf 3 (by decide); have h4 := hf 4 (by decide)
        have h5 := hf 5 (by decide); have h6 := hf 6 (by decide); have h7 := hf 7 (by decide)
        ext k; fin_cases k <;> simp [s₄,s₃,s₂,s₁,mulAccWord,List.replicate_add,List.append_assoc,h3,h4,h5,h6,h7]
      rw [heq] at h
      refine ⟨7+(7*(s 0).length+7)+u+t,?_,by simpa [mulLoop,←Nat.add_assoc] using h⟩
      have ha0 : (s 0).length ≤ A := by simp only [List.length_cons] at hA; omega
      have hc0 : (s 2).length ≤ C := by omega
      have h4 := hf 4 (by decide); have h5 := hf 5 (by decide); have h6 := hf 6 (by decide)
      simp [s₂,s₁,h4,h5,h6] at hu
      have hmul := Nat.mul_le_mul ha0 (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hc0) 34)
      simp only [List.length_cons]
      nlinarith

/-- The normalized multiplication instruction; the accumulator starts at zero.
After execution register 2 is the canonical binary product. -/
def multiply : Program (Fin 8) := .seq mulLoop (normalize 2 5 6)

lemma eval_multiply (s : Store (Fin 8)) (hzero : s 2 = [])
    (hf : ∀ k : Fin 8, 3 ≤ k.val → s k = []) :
    let A := (s 0).length+(s 1).length
    let C := (s 1).length*A
    ∃ t ≤ (s 1).length*(A*(7*C+34)+23)+7*C+18,
      Eval multiply s
        (update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
          2 (wordValue (s 0)*wordValue (s 1)).bits) t := by
  dsimp only
  obtain ⟨t,ht,hloop⟩ := eval_mulLoop s hf ((s 0).length+(s 1).length)
    ((s 1).length*((s 0).length+(s 1).length)) (le_refl _) (by simp [hzero])
  let v := update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
    2 (mulAccWord (s 0) (s 1) (s 2))
  obtain ⟨u,hu,hnorm⟩ := eval_normalize (a := (2 : Fin 8)) (tmp := 5) (flag := 6)
    (by decide) (by decide) (by decide) v
  have h := Eval.seq hloop hnorm
  have h5 := hf 5 (by decide); have h6 := hf 6 (by decide)
  have heq : update (update (update v 2 (normalizeWord (v 2))) 5 []) 6 [] =
      update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
        2 (wordValue (s 0)*wordValue (s 1)).bits := by
    ext k; fin_cases k <;> simp [v,normalizeWord_eq_bits,mulAccWord_value,hzero,wordValue,h5,h6]
  rw [heq] at h
  refine ⟨1+t+u,?_,h⟩
  have hl := mulAccWord_length (s 0) (s 1) (s 2)
  simp [v,h5,h6,hzero] at hu
  simp [hzero] at hl
  omega

lemma wordValue_lt (l : List Bool) : wordValue l < 2^l.length := by
  induction l with
  | nil => simp [wordValue]
  | cons b l ih => cases b <;> simp [wordValue,pow_succ] <;> omega

lemma product_bits_length (a b : List Bool) :
    (wordValue a * wordValue b).bits.length ≤ a.length+b.length := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (wordValue_lt a) (wordValue_lt b)

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Boolean full-subtractor gate. -/
def differenceBit (x y c : Bool) : Bool := (x ^^ y) ^^ c
def borrowBit (x y c : Bool) : Bool := ((!x) && (y || c)) || (y && c)
def bitNat (x : Bool) : ℕ := if x then 1 else 0
@[simp] lemma bitNat_false : bitNat false = 0 := rfl
lemma wordValue_bit (x : Bool) (a : List Bool) : wordValue (x::a) = bitNat x+2*wordValue a := rfl
@[simp] lemma wordValue_nil : wordValue [] = 0 := rfl

lemma digit_subtract (x y c : Bool) :
    bitNat x + 2*bitNat (borrowBit x y c) =
      bitNat (differenceBit x y c)+bitNat y+bitNat c := by
  cases x <;> cases y <;> cases c <;> decide

/-- Fixed-width subtraction, returning the overflow borrow. Registers may have
leading zeros. Width is exactly the larger input word length. -/
def subtractWord : List Bool → List Bool → Bool → List Bool × Bool
  | [],[],c => ([],c)
  | x::a,b,c =>
    let u := subtractWord a b.tail (borrowBit x (b.headD false) c)
    (differenceBit x (b.headD false) c :: u.1,u.2)
  | [],y::b,c =>
    let u := subtractWord [] b (borrowBit false y c)
    (differenceBit false y c :: u.1,u.2)

lemma subtractWord_length (a b : List Bool) (c : Bool) :
    (subtractWord a b c).1.length = max a.length b.length := by
  fun_induction subtractWord a b c with
  | case1 c => simp []
  | case2 x a b c u ih =>
    cases b <;> simp_all [u,Nat.succ_max_succ]
  | case3 y b c u ih => simp_all [u]

lemma subtractWord_value (a b : List Bool) (c : Bool) :
    wordValue a + 2^(max a.length b.length)*bitNat (subtractWord a b c).2 =
      wordValue (subtractWord a b c).1 + wordValue b + bitNat c := by
  fun_induction subtractWord a b c with
  | case1 c => simp [wordValue]
  | case2 x a b c u ih =>
    have hd := digit_subtract x (b.headD false) c
    cases b <;>
      simp only [u,List.tail_nil,List.tail_cons,List.headD_nil,List.headD_cons,
        List.length_nil,List.length_cons,Nat.max_zero,Nat.succ_max_succ,
        pow_succ,wordValue_bit,wordValue_nil,bitNat_false] at * <;>
      linear_combination 2*ih+hd
  | case3 y b c u ih =>
    have hd := digit_subtract false y c
    simp only [u,List.length_nil,List.length_cons,Nat.zero_max,
      pow_succ,wordValue_bit,wordValue_nil,bitNat_false] at *
    linear_combination 2*ih+hd

lemma subtractWord_borrow (a b : List Bool) :
    (subtractWord a b false).2 = true ↔ wordValue a < wordValue b := by
  have hv := subtractWord_value a b false
  have hx := wordValue_lt (subtractWord a b false).1
  rw [subtractWord_length] at hx
  have ha := (wordValue_lt a).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_left a.length b.length))
  have hb := (wordValue_lt b).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right a.length b.length))
  cases he : (subtractWord a b false).2 <;> simp [he,bitNat] at hv ⊢ <;> omega

lemma subtractWord_nonnegative {a b : List Bool} (h : wordValue b ≤ wordValue a) :
    (subtractWord a b false).2 = false ∧
      wordValue (subtractWord a b false).1 = wordValue a-wordValue b := by
  have hn : (subtractWord a b false).2 = false := by
    cases he : (subtractWord a b false).2
    · rfl
    · have := (subtractWord_borrow a b).mp he; omega
  have hv := subtractWord_value a b false
  simp [hn,bitNat] at hv
  exact ⟨hn,by omega⟩

variable {K : Type} [DecidableEq K]

def readBit (k : K) (f : Bool → Program K) : Program K := .branch k (f false) (f false) (f true)
lemma eval_readBit (k : K) (f : Bool → Program K) (s v : Store K) (t : ℕ)
    (h : Eval (f ((s k).headD false)) s v t) : Eval (readBit k f) s v (1+t) := by
  cases he : s k with
  | nil => exact Eval.branchNone he (by simpa [he] using h)
  | cons b l =>
    cases b with
    | false => exact Eval.branchFalse he (by simpa [he] using h)
    | true => exact Eval.branchTrue he (by simpa [he] using h)

/-- Registers 0,1 input, 2 reverse output, 3 singleton borrow, 4 loop flag. -/
def subtractDigit : Program (Fin 5) :=
  readBit 0 fun x => readBit 1 fun y => readBit 3 fun c =>
    .seq (.drop 0) (.seq (.drop 1) (.seq (.drop 3)
      (.seq (.push 3 (borrowBit x y c)) (.push 2 (differenceBit x y c)))))

lemma eval_subtractDigit (s : Store (Fin 5)) (c : Bool) (hc : s 3 = [c]) :
    Eval subtractDigit s
      (update (update (update (update s 0 (s 0).tail) 1 (s 1).tail)
        3 [borrowBit ((s 0).headD false) ((s 1).headD false) c])
        2 (differenceBit ((s 0).headD false) ((s 1).headD false) c :: s 2)) 12 := by
  unfold subtractDigit
  apply eval_readBit (t := 11)
  apply eval_readBit (t := 10)
  apply eval_readBit (t := 9)
  let s₁ := update s 0 (s 0).tail
  let s₂ := update s₁ 1 (s 1).tail
  let s₃ := update s₂ 3 []
  have h1 := Eval.drop (0 : Fin 5) s
  have h2 := Eval.drop (1 : Fin 5) s₁
  have h3 : Eval (Program.drop 3) s₂ s₃ 1 := by simpa [s₃,s₂,s₁,hc] using Eval.drop (3 : Fin 5) s₂
  have h4 := Eval.push (3 : Fin 5) (borrowBit ((s 0).headD false) ((s 1).headD false) c) s₃
  have h4' : Eval (Program.push 3 (borrowBit ((s 0).headD false) ((s 1).headD false) c)) s₃
    (update s₃ 3 [borrowBit ((s 0).headD false) ((s 1).headD false) c]) 1 := by simpa [s₃] using h4
  have h5 := Eval.push (2 : Fin 5) (differenceBit ((s 0).headD false) ((s 1).headD false) c)
    (update s₃ 3 [borrowBit ((s 0).headD false) ((s 1).headD false) c])
  simpa [s₃,s₂,s₁,hc] using Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4' h5)))

end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/BinaryDivision.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

def subtractBody : Program (Fin 5) :=
  .branch 0 (.branch 1 (clear 4) subtractDigit subtractDigit) subtractDigit subtractDigit

def subtractLoop : Program (Fin 5) := .loop 4 subtractBody

def subStep (s : Store (Fin 5)) (c : Bool) : Store (Fin 5) :=
  update (update (update (update s 0 (s 0).tail) 1 (s 1).tail)
    3 [borrowBit ((s 0).headD false) ((s 1).headD false) c])
    2 (differenceBit ((s 0).headD false) ((s 1).headD false) c :: s 2)

def subFinish (s : Store (Fin 5)) (c : Bool) : Store (Fin 5) :=
  let r := subtractWord (s 0) (s 1) c
  update (update (update (update (update s 0 []) 1 []) 2 (r.1.reverse++s 2))
    3 [r.2]) 4 []

lemma eval_subtractLoop (s : Store (Fin 5)) (c : Bool) (hc : s 3 = [c]) (hf : s 4 = [true]) :
    ∃ t ≤ 15*((s 0).length+(s 1).length)+7,
      Eval subtractLoop s (subFinish s c) t := by
  generalize ha : s 0 = a, hb : s 1 = b
  induction a generalizing b c s with
  | nil =>
    induction b generalizing c s with
    | nil =>
      have hclear : Eval (clear 4) s (update s 4 []) 3 := by simpa [hf] using eval_clear (4 : Fin 5) s
      have hbody : Eval subtractBody s (update s 4 []) 5 :=
        Eval.branchNone ha (Eval.branchNone hb hclear)
      have h := Eval.whileCons (k := (4 : Fin 5)) (by simp [hf]) hbody (Eval.whileNil (k := (4 : Fin 5)) (p := subtractBody) (by simp))
      have heq : subFinish s c = update s 4 [] := by
        ext k; fin_cases k <;> simp [subFinish,ha,hb,subtractWord,hc]
      exact ⟨7,by simp,by simpa [subtractLoop,heq] using h⟩
    | cons y b ih =>
      let u := subStep s c
      have hcd : u 3 = [borrowBit false y c] := by simp [u,subStep,ha,hb]
      have hflag : u 4 = [true] := by simp [u,subStep,hf]
      obtain ⟨t,ht,hr⟩ := ih u (borrowBit false y c) hcd hflag
        (by simp [u,subStep,ha]) (by simp [u,subStep,hb])
      have hd : Eval subtractDigit s u 12 := eval_subtractDigit s c hc
      have hbdy : Eval subtractBody s u 14 := by
        cases y with
        | false => exact Eval.branchNone ha (Eval.branchFalse hb hd)
        | true => exact Eval.branchNone ha (Eval.branchTrue hb hd)
      have heq : subFinish u (borrowBit false y c) = subFinish s c := by
        ext k; fin_cases k <;>
          simp [subFinish,u,subStep,ha,hb,subtractWord,List.reverse_cons,List.append_assoc]
      rw [heq] at hr
      refine ⟨15+t,?_,Eval.whileCons (by simp [hf]) hbdy hr⟩
      simp [List.length_cons] at *
      omega
  | cons x a ih =>
    let u := subStep s c
    have hcd : u 3 = [borrowBit x (b.headD false) c] := by simp [u,subStep,ha,hb]
    have hflag : u 4 = [true] := by simp [u,subStep,hf]
    obtain ⟨t,ht,hr⟩ := ih u (borrowBit x (b.headD false) c) hcd hflag
      b.tail (by simp [u,subStep,ha]) (by simp [u,subStep,hb])
    have hd : Eval subtractDigit s u 12 := eval_subtractDigit s c hc
    have hbdy : Eval subtractBody s u 13 := by
      cases x with
      | false => exact Eval.branchFalse ha hd
      | true => exact Eval.branchTrue ha hd
    have heq : subFinish u (borrowBit x (b.headD false) c) = subFinish s c := by
      ext k; fin_cases k <;>
        simp [subFinish,u,subStep,ha,hb,subtractWord,List.reverse_cons,List.append_assoc]
    rw [heq] at hr
    refine ⟨14+t,?_,Eval.whileCons (by simp [hf]) hbdy hr⟩
    have hlen : b.tail.length ≤ b.length := by cases b <;> simp
    simp only [List.length_cons]
    omega

/-- Subtract and compare, destructively. Output register 2 has the little-endian
fixed-width modular difference; singleton register 3 is exactly the comparison
bit (true iff the first number was smaller). -/
def subtract : Program (Fin 5) :=
  .seq (clear 2) (.seq (clear 3) (.seq (clear 4) (.seq (.push 3 false)
    (.seq (.push 4 true) (.seq subtractLoop (reverse 2 0))))))

lemma eval_subtract (s : Store (Fin 5)) :
    ∃ t ≤ 17*((s 0).length+(s 1).length)+2*(s 2).length+2*(s 3).length+2*(s 4).length+19,
      Eval subtract s
        (update (update (update (update (update s 0 (subtractWord (s 0) (s 1) false).1) 1 []) 2 [])
          3 [(subtractWord (s 0) (s 1) false).2]) 4 []) t := by
  let s₁ := update s 2 []
  let s₂ := update s₁ 3 []
  let s₃ := update s₂ 4 []
  let s₄ := update s₃ 3 [false]
  let s₅ := update s₄ 4 [true]
  obtain ⟨t,ht,hl⟩ := eval_subtractLoop s₅ false (by simp [s₅,s₄]) (by simp [s₅])
  have hr := eval_reverse (a := (2 : Fin 5)) (b := 0) (by decide) (subFinish s₅ false)
  have hp3 : Eval (Program.push 3 false) s₃ s₄ 1 := by simpa [s₄,s₃,s₂] using Eval.push (3 : Fin 5) false s₃
  have hp4 : Eval (Program.push 4 true) s₄ s₅ 1 := by simpa [s₅,s₄,s₃] using Eval.push (4 : Fin 5) true s₄
  have h := Eval.seq (eval_clear (2 : Fin 5) s) (Eval.seq (eval_clear (3 : Fin 5) s₁)
    (Eval.seq (eval_clear (4 : Fin 5) s₂) (Eval.seq hp3 (Eval.seq hp4 (Eval.seq hl hr)))))
  have heq : update (update (subFinish s₅ false) 2 []) 0
      (((subFinish s₅ false) 2).reverse++(subFinish s₅ false) 0) =
        update (update (update (update (update s 0 (subtractWord (s 0) (s 1) false).1) 1 []) 2 [])
          3 [(subtractWord (s 0) (s 1) false).2]) 4 [] := by
    ext k; fin_cases k <;> simp [subFinish,s₅,s₄,s₃,s₂,s₁]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  have hlength := subtractWord_length (s 0) (s 1) false
  simp [s₅,s₄,s₃,s₂,s₁,subFinish] at *
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

lemma bitNat_le_one (x : Bool) : bitNat x ≤ 1 := by cases x <;> decide

def reduceWord (a b : List Bool) : List Bool × Bool :=
  let r := subtractWord a b false
  if r.2 then (normalizeWord a,false) else (normalizeWord r.1,true)

lemma normalize_length_of_lt (a : List Bool) (B : ℕ) (h : wordValue a < 2^B) :
    (normalizeWord a).length ≤ B := by
  rw [normalizeWord_length,Nat.size_le]
  exact h

lemma reduceWord_spec (a b : List Bool) (_hb : 0<wordValue b)
    (ha : wordValue a < 2*wordValue b) :
    wordValue (reduceWord a b).1 < wordValue b ∧
    wordValue (reduceWord a b).1+bitNat (reduceWord a b).2*wordValue b = wordValue a ∧
    (reduceWord a b).1.length ≤ b.length := by
  by_cases hl : wordValue a < wordValue b
  · have hc := (subtractWord_borrow a b).mpr hl
    simp only [reduceWord,hc,ite_true,normalizeWord_value,bitNat_false,zero_mul,add_zero,true_and]
    exact ⟨hl,normalize_length_of_lt a b.length (hl.trans (wordValue_lt b))⟩
  · obtain ⟨hc,hv⟩ := subtractWord_nonnegative (Nat.le_of_not_gt hl)
    have hs : wordValue (subtractWord a b false).1 < wordValue b := by omega
    simp only [reduceWord,hc,Bool.false_eq_true,ite_false,normalizeWord_value]
    refine ⟨hs,?_,normalize_length_of_lt _ _ (hs.trans (wordValue_lt b))⟩
    simp only [bitNat,ite_true,one_mul]
    omega

/-- Long division, scanning the original numerator most-significant-bit first.
The quotient and remainder registers remain ordinary little-endian words. -/
def divideDigits (b : List Bool) : List Bool → List Bool → List Bool → List Bool × List Bool
  | [],r,q => (r,q)
  | x::l,r,q =>
    let v := reduceWord (x::r) b
    divideDigits b l v.1 (v.2::q)

lemma divideDigits_spec (b l r q : List Bool) (hb : 0<wordValue b) (hr : wordValue r<wordValue b) :
    wordValue (divideDigits b l r q).1 < wordValue b ∧
    wordValue (divideDigits b l r q).2*wordValue b+wordValue (divideDigits b l r q).1 =
      (wordValue q*wordValue b+wordValue r)*2^l.length+wordValue l.reverse ∧
    (divideDigits b l r q).2.length = q.length+l.length ∧
    (divideDigits b l r q).1.length ≤ max r.length b.length := by
  induction l generalizing r q with
  | nil => simp [divideDigits,hr]
  | cons x l ih =>
    have hx := bitNat_le_one x
    have hc : wordValue (x::r) < 2*wordValue b := by rw [wordValue_bit]; omega
    obtain ⟨hv,he,hlen⟩ := reduceWord_spec (x::r) b hb hc
    obtain ⟨hv',he',hq',hl'⟩ := ih (reduceWord (x::r) b).1 ((reduceWord (x::r) b).2::q) hv
    refine ⟨hv',?_,?_,?_⟩
    · rw [wordValue_bit] at he he'
      simp only [divideDigits,List.length_cons]
      rw [he',List.reverse_cons,wordValue_append,wordValue_bit,wordValue_nil,mul_zero,add_zero,List.length_reverse]
      simp only [pow_succ]
      linear_combination (2^l.length)*he
    · simpa [divideDigits,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hq'
    · exact hl'.trans (max_le (hlen.trans (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

lemma divideDigits_quotient_remainder (a b : List Bool) (hb : 0<wordValue b) :
    wordValue (divideDigits b a.reverse [] []).1 = wordValue a % wordValue b ∧
    wordValue (divideDigits b a.reverse [] []).2 = wordValue a / wordValue b := by
  obtain ⟨hr,he,_,_⟩ := divideDigits_spec b a.reverse [] [] hb (by simpa [wordValue] using hb)
  simp [wordValue] at he
  have hm := congrArg (fun k => k % wordValue b) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hr] at hm
  refine ⟨hm,?_⟩
  symm
  exact Nat.div_eq_of_lt_le (by omega) (by nlinarith only [he,hr])

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K L : Type} [DecidableEq K] [DecidableEq L]

def Program.rename (f : K → L) : Program K → Program L
  | .skip => .skip
  | .push k b => .push (f k) b
  | .drop k => .drop (f k)
  | .transfer a b => .transfer (f a) (f b)
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .branch k a b c => .branch (f k) (a.rename f) (b.rename f) (c.rename f)
  | .loop k a => .loop (f k) (a.rename f)

lemma extend_update_store (f : K → L) (hf : Injective f) (s : Store K) (S : Store L)
    (k : K) (w : List Bool) :
    extend f (update s k w) S = update (extend f s S) (f k) w := by
  classical
  funext l
  by_cases h : ∃ a, f a = l
  · obtain ⟨a,rfl⟩ := h
    by_cases ha : a=k
    · subst a; simp [hf.extend_apply]
    · have hfa : f a ≠ f k := fun h => ha (hf h)
      simp [hf.extend_apply,ha,hfa]
  · have hfk : l ≠ f k := fun he => h ⟨k,he.symm⟩
    simp [extend_apply' _ _ _ h,hfk]

lemma extend_transfer_store (f : K → L) (hf : Injective f) (s : Store K) (S : Store L)
    (a b : K) :
    extend f (transfer a b s) S = transfer (f a) (f b) (extend f s S) := by
  classical
  simp only [transfer,hf.extend_apply]
  cases he : (s a).head? with
  | none => rfl
  | some x =>
    rw [extend_update_store f hf,extend_update_store f hf]
    congr 1
    rw [←extend_update_store f hf,hf.extend_apply]

/-- Uniform register allocation: renaming injectively never changes time and
preserves every register outside its finite image. -/
theorem Eval.rename {p : Program K} {s v : Store K} {t : ℕ} (h : Eval p s v t)
    (f : K → L) (hf : Injective f) (S : Store L) :
    Eval (p.rename f) (extend f s S) (extend f v S) t := by
  classical
  induction h with
  | skip s => exact Eval.skip _
  | push k b s =>
    simpa [Program.rename,extend_update_store f hf,hf.extend_apply] using
      Eval.push (f k) b (extend f s S)
  | drop k s =>
    simpa [Program.rename,extend_update_store f hf,hf.extend_apply] using
      Eval.drop (f k) (extend f s S)
  | transfer a b s =>
    simpa [Program.rename,extend_transfer_store f hf] using Eval.transfer (f a) (f b) (extend f s S)
  | seq h1 h2 ih1 ih2 => exact Eval.seq ih1 ih2
  | branchNone he hh ih => exact Eval.branchNone (by simpa only [hf.extend_apply] using he) ih
  | branchFalse he hh ih => exact Eval.branchFalse (by simpa only [hf.extend_apply] using he) ih
  | branchTrue he hh ih => exact Eval.branchTrue (by simpa only [hf.extend_apply] using he) ih
  | whileNil he => exact Eval.whileNil (by simpa only [hf.extend_apply] using he)
  | whileCons he h1 h2 ih1 ih2 => exact Eval.whileCons (by simpa only [hf.extend_apply] using he) ih1 ih2

lemma extend_pull_store {K L : Type} [DecidableEq K] [DecidableEq L]
  (f : K → L) (hf : Function.Injective f) (S : RationalHitting.StackLanguage.Store L) :
  Function.extend f (fun k => S (f k)) S = S := by
  classical
  funext l
  by_cases h : ∃ a, f a = l
  · obtain ⟨a,rfl⟩ := h; exact hf.extend_apply ..
  · exact extend_apply' _ _ _ h

lemma eval_rename_from (f : K → L) (hf : Injective f) (S : Store L)
    {p : Program K} {v : Store K} {t : ℕ} (h : Eval p (fun k => S (f k)) v t) :
    Eval (p.rename f) S (extend f v S) t := by
  simpa only [extend_pull_store f hf S] using h.rename f hf S

end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/BinaryGcd.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

def subEmbed : Fin 5 ↪ Fin 10 := Fin.castAddEmb 5

def subtract10 : Program (Fin 10) := subtract.rename subEmbed

lemma eval_subtract10 (s : Store (Fin 10)) :
    ∃ t ≤ 17*((s 0).length+(s 1).length)+2*(s 2).length+2*(s 3).length+2*(s 4).length+19,
      Eval subtract10 s
        (update (update (update (update (update s 0 (subtractWord (s 0) (s 1) false).1) 1 []) 2 [])
          3 [(subtractWord (s 0) (s 1) false).2]) 4 []) t := by
  obtain ⟨t,ht,he⟩ := eval_subtract (fun k : Fin 5 => s (subEmbed k))
  have hh := eval_rename_from subEmbed subEmbed.injective s he
  refine ⟨t,ht,?_⟩
  have h0 : subEmbed 0 = 0 := by decide
  have h1 : subEmbed 1 = 1 := by decide
  have h2 : subEmbed 2 = 2 := by decide
  have h3 : subEmbed 3 = 3 := by decide
  have h4 : subEmbed 4 = 4 := by decide
  simpa only [subtract10,h0,h1,h2,h3,h4,extend_update_store subEmbed subEmbed.injective,
    extend_pull_store subEmbed subEmbed.injective] using hh

def reducePick : Program (Fin 10) :=
  .branch 3 .skip (.push 7 true) (.seq (copy 8 0 9) (.push 7 false))

lemma eval_reducePick (s : Store (Fin 10)) (c : Bool) (hc : s 3 = [c]) (h9 : s 9 = []) :
    ∃ t ≤ 7*(s 8).length+2*(s 0).length+10,
      Eval reducePick s
        (update (update s 0 (if c then s 8 else s 0)) 7 ((!c)::s 7)) t := by
  cases c with
  | false =>
    refine ⟨2,by omega,?_⟩
    simpa [reducePick] using (Eval.branchFalse (p := Program.skip)
      (r := Program.seq (copy 8 0 9) (.push 7 false)) hc (Eval.push (7 : Fin 10) true s))
  | true =>
    let u := update (update s 0 (s 8)) 9 []
    have hc' := eval_copy (a := (8 : Fin 10)) (b := 0) (tmp := 9) (by decide) (by decide) (by decide) s
    have hp : Eval (Program.push 7 false) u (update u 7 (false::s 7)) 1 := by
      simpa [u] using Eval.push (7 : Fin 10) false u
    have hh := Eval.branchTrue (p := Program.skip) (q := Program.push 7 true) hc (Eval.seq hc' hp)
    have heq : update u 7 (false::s 7) = update (update s 0 (s 8)) 7 (false::s 7) := by
      funext k; by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;> by_cases hk9 : k=9 <;> simp_all [u]
    rw [heq] at hh
    refine ⟨7*(s 8).length+2*(s 0).length+10,le_refl _,?_⟩
    convert hh using 1 <;> simp [reducePick,h9,Nat.add_comm] ; omega

def reduceOnce : Program (Fin 10) :=
  .seq (copy 0 8 9) (.seq (copy 5 1 9) (.seq subtract10 (.seq reducePick
    (.seq (normalize 0 2 4) (.seq (clear 3) (clear 8))))))

def divScratch (s : Store (Fin 10)) : Prop :=
  s 1 = [] ∧ s 2 = [] ∧ s 3 = [] ∧ s 4 = [] ∧ s 8 = [] ∧ s 9 = []

lemma eval_reduceOnce (s : Store (Fin 10)) (hs : divScratch s) :
    ∃ t ≤ 100*((s 0).length+(s 5).length+1),
      Eval reduceOnce s (update (update s 0 (reduceWord (s 0) (s 5)).1)
        7 ((reduceWord (s 0) (s 5)).2::s 7)) t := by
  obtain ⟨h1,h2,h3,h4,h8,h9⟩ := hs
  let s₁ := update (update s 8 (s 0)) 9 []
  let s₂ := update (update s₁ 1 (s 5)) 9 []
  have hc0 : Eval (copy 0 8 9) s s₁ (7*(s 0).length+7) := by
    simpa [s₁,h8,h9] using eval_copy (a := (0 : Fin 10)) (b := 8) (tmp := 9) (by decide) (by decide) (by decide) s
  have hc5 : Eval (copy 5 1 9) s₁ s₂ (7*(s 5).length+7) := by
    simpa [s₂,s₁,h1] using eval_copy (a := (5 : Fin 10)) (b := 1) (tmp := 9) (by decide) (by decide) (by decide) s₁
  obtain ⟨t,ht,hd⟩ := eval_subtract10 s₂
  let r := subtractWord (s 0) (s 5) false
  let s₃ := update (update (update (update (update s₂ 0 r.1) 1 []) 2 []) 3 [r.2]) 4 []
  have hd' : Eval subtract10 s₂ s₃ t := by simpa [s₃,r,s₂,s₁] using hd
  obtain ⟨u,hu,hp⟩ := eval_reducePick s₃ r.2 (by simp [s₃]) (by simp [s₃,s₂])
  let s₄ := update (update s₃ 0 (if r.2 then s 0 else r.1)) 7 ((!r.2)::s 7)
  have hp' : Eval reducePick s₃ s₄ u := by simpa [s₄,s₃,s₂,s₁] using hp
  obtain ⟨v,hv,hn⟩ := eval_normalize (a := (0 : Fin 10)) (tmp := 2) (flag := 4)
    (by decide) (by decide) (by decide) s₄
  let s₅ := update (update (update s₄ 0 (normalizeWord (s₄ 0))) 2 []) 4 []
  have hn' : Eval (normalize 0 2 4) s₄ s₅ v := hn
  let s₆ := update s₅ 3 []
  have hclear3 : Eval (clear 3) s₅ s₆ 3 := by simpa [s₆,s₅,s₄,s₃] using eval_clear (3 : Fin 10) s₅
  have hclear8 : Eval (clear 8) s₆ (update s₆ 8 []) (2*(s 0).length+1) := by
    simpa [s₆,s₅,s₄,s₃,s₂,s₁] using eval_clear (8 : Fin 10) s₆
  have heval := Eval.seq hc0 (Eval.seq hc5 (Eval.seq hd' (Eval.seq hp' (Eval.seq hn' (Eval.seq hclear3 hclear8)))))
  have heq : update s₆ 8 [] = update (update s 0 (reduceWord (s 0) (s 5)).1)
      7 ((reduceWord (s 0) (s 5)).2::s 7) := by
    funext k
    cases hr : r.2 <;> dsimp [r] at hr <;> fin_cases k <;>
      simp [s₆,s₅,s₄,s₃,s₂,s₁,reduceWord,r,hr,h1,h2,h3,h4,h8,h9]
  rw [heq] at heval
  refine ⟨_,?_,heval⟩
  have hlen : r.1.length = max (s 0).length (s 5).length := subtractWord_length ..
  have hchosen : (if r.2 then s 0 else r.1).length ≤ (s 0).length+(s 5).length := by
    cases r.2 <;> simp [hlen]
  simp [s₂,s₁,h2,h3,h4] at ht
  simp [s₃,s₂,s₁] at hu
  simp [s₄,s₃] at hv
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma wordValue_bits (n : ℕ) : wordValue n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn]
    cases b <;> simp [wordValue,ih,Nat.bit] ; omega

/-- Remainder 0, denominator 5, unread MSD numerator 6, quotient 7. -/
def divBody : Program (Fin 10) :=
  readBit 6 fun x => .seq (.drop 6) (.seq (.push 0 x) reduceOnce)
def divLoop : Program (Fin 10) := .loop 6 divBody

lemma eval_divBody (s : Store (Fin 10)) (hs : divScratch s) (x : Bool) (l : List Bool)
    (h6 : s 6=x::l) :
    ∃ t ≤ 110*((s 0).length+(s 5).length+2),
      Eval divBody s (update (update (update s 6 l) 0 (reduceWord (x::s 0) (s 5)).1)
        7 ((reduceWord (x::s 0) (s 5)).2::s 7)) t := by
  let s₁ := update s 6 l
  let s₂ := update s₁ 0 (x::s 0)
  have hd : Eval (Program.drop 6) s s₁ 1 := by simpa [s₁,h6] using Eval.drop (6 : Fin 10) s
  have hp : Eval (Program.push 0 x) s₁ s₂ 1 := by simpa [s₂,s₁] using Eval.push (0 : Fin 10) x s₁
  have hs₂ : divScratch s₂ := by simpa [divScratch,s₂,s₁] using hs
  obtain ⟨t,ht,he⟩ := eval_reduceOnce s₂ hs₂
  have hh := eval_readBit 6 (fun x => Program.seq (.drop 6) (.seq (.push 0 x) reduceOnce)) s _ _
    (by simpa [h6] using Eval.seq hd (Eval.seq hp he))
  refine ⟨1+(2+(2+t)),?_,?_⟩
  · simp [s₂,s₁] at ht
    omega
  · simpa [divBody,s₂,s₁,update_idem] using hh

lemma eval_divLoop (s : Store (Fin 10)) (hs : divScratch s)
    (hb : 0<wordValue (s 5)) (hr : wordValue (s 0)<wordValue (s 5))
    (B : ℕ) (hB : (s 0).length ≤ B) (hbB : (s 5).length ≤ B) :
    ∃ t ≤ (s 6).length*(250*(B+1))+1,
      Eval divLoop s
        (update (update (update s 6 []) 0 (divideDigits (s 5) (s 6) (s 0) (s 7)).1)
          7 (divideDigits (s 5) (s 6) (s 0) (s 7)).2) t := by
  generalize h6 : s 6 = l
  induction l generalizing s with
  | nil =>
    have heq : update (update (update s 6 []) 0 (s 0)) 7 (s 7) = s := by
      funext k; by_cases hk6 : k=6 <;> by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;> simp_all
    refine ⟨1,by simp,?_⟩
    simpa only [divideDigits,heq,divLoop] using (Eval.whileNil (p := divBody) h6)
  | cons x l ih =>
    let r := reduceWord (x::s 0) (s 5)
    let u := update (update (update s 6 l) 0 r.1) 7 (r.2::s 7)
    have hc : wordValue (x::s 0) < 2*wordValue (s 5) := by
      have hx := bitNat_le_one x
      rw [wordValue_bit]; omega
    obtain ⟨hr',_,hlen⟩ := reduceWord_spec (x::s 0) (s 5) hb hc
    obtain ⟨t,ht,he⟩ := eval_divBody s hs x l h6
    have hs' : divScratch u := by simpa [divScratch,u] using hs
    obtain ⟨v,hv,hloop⟩ := ih u hs' (by simpa [u] using hb) (by simpa [u,r] using hr')
      (by simpa [u,r] using hlen.trans hbB) (by simpa [u] using hbB) (by simp [u])
    have h := Eval.whileCons (by simp [h6]) he hloop
    have heq : update (update (update u 6 []) 0 (divideDigits (u 5) l (u 0) (u 7)).1)
        7 (divideDigits (u 5) l (u 0) (u 7)).2 =
        update (update (update s 6 []) 0 (divideDigits (s 5) (x::l) (s 0) (s 7)).1)
        7 (divideDigits (s 5) (x::l) (s 0) (s 7)).2 := by
      funext k; by_cases hk6 : k=6 <;> by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;>
        simp_all [u,r,divideDigits]
    rw [heq] at h
    refine ⟨1+t+v,?_,h⟩
    simp only [List.length_cons]
    have hstep : 1+t ≤ 250*(B+1) := by omega
    nlinarith

/-- Binary division starts with numerator in 0 and denominator in 5.
The original denominator is retained; quotient is placed in 7, remainder in 0.
Every other register is cleared. -/
def divide : Program (Fin 10) :=
  .seq (reverse 0 6) (.seq divLoop (normalize 7 2 4))

lemma eval_divide (s : Store (Fin 10)) (hs : divScratch s) (h6 : s 6=[]) (h7 : s 7=[])
    (hb : 0<wordValue (s 5)) :
    ∃ t ≤ 300*((s 0).length+1)*((s 5).length+1)+30,
      Eval divide s (update (update s 0 (wordValue (s 0)%wordValue (s 5)).bits)
        7 (wordValue (s 0)/wordValue (s 5)).bits) t := by
  let u := update (update s 0 []) 6 (s 0).reverse
  have hre : Eval (reverse 0 6) s u (2*(s 0).length+1) := by
    simpa [u,h6] using eval_reverse (a := (0 : Fin 10)) (b := 6) (by decide) s
  have hu : divScratch u := by simpa [divScratch,u] using hs
  obtain ⟨t,ht,he⟩ := eval_divLoop u hu (by simpa [u] using hb)
    (by simpa [u,wordValue] using hb) (s 5).length (by simp [u]) (by simp [u])
  let r := divideDigits (s 5) (s 0).reverse [] []
  let v := update (update (update u 6 []) 0 r.1) 7 r.2
  have he' : Eval divLoop u v t := by simpa [v,r,u,h7] using he
  obtain ⟨w,hw,hn⟩ := eval_normalize (a := (7 : Fin 10)) (tmp := 2) (flag := 4)
    (by decide) (by decide) (by decide) v
  have h := Eval.seq hre (Eval.seq he' hn)
  obtain ⟨hr,hq⟩ := divideDigits_quotient_remainder (s 0) (s 5) hb
  have hrnorm : normalizeWord r.1 = r.1 := by
    -- Each nonempty digit loop ends in a normalized one-step remainder.
    have aux (b l a q : List Bool) (ha : normalizeWord a=a) :
        normalizeWord (divideDigits b l a q).1=(divideDigits b l a q).1 := by
      induction l generalizing a q with
      | nil => exact ha
      | cons x l ih =>
        apply ih
        cases hh : (subtractWord (x::a) b false).2 <;>
          simp [reduceWord,hh,normalizeWord_eq_bits]
    exact aux _ _ _ _ (by rfl)
  have hrbits : r.1=(wordValue (s 0)%wordValue (s 5)).bits := by
    rw [←hrnorm,normalizeWord_eq_bits]
    exact congrArg Nat.bits hr
  have h2 := hs.2.1
  have h4 := hs.2.2.2.1
  have heq : update (update (update v 7 (normalizeWord (v 7))) 2 []) 4 [] =
      update (update s 0 (wordValue (s 0)%wordValue (s 5)).bits)
        7 (wordValue (s 0)/wordValue (s 5)).bits := by
    funext k; by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;> by_cases hk2 : k=2 <;>
      by_cases hk4 : k=4 <;> by_cases hk6 : k=6 <;>
      simp_all [v,u,hrbits,normalizeWord_eq_bits,r]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  obtain ⟨_,_,hlen,_⟩ := divideDigits_spec (s 5) (s 0).reverse [] [] hb (by simpa [wordValue] using hb)
  simp [v,u,h2,h4] at hw
  simp [u] at ht
  simp at hlen
  change r.2.length = (s 0).length at hlen
  rw [hlen] at hw
  nlinarith

end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/BinaryFactorial.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

def gcdBody : Program (Fin 10) := .seq divide (.seq (copy 5 6 9)
  (.seq (copy 0 5 9) (.seq (copy 6 0 9) (.seq (clear 6) (clear 7)))))
def gcdLoop : Program (Fin 10) := .loop 5 gcdBody

def gcdScratch (s : Store (Fin 10)) : Prop := divScratch s ∧ s 6=[] ∧ s 7=[]

lemma eval_gcdBody (s : Store (Fin 10)) (hs : gcdScratch s) (hb : 0<wordValue (s 5))
    (B : ℕ) (h0 : (s 0).length ≤ B) (h5 : (s 5).length ≤ B) :
    ∃ t ≤ 500*(B+1)^2,
      Eval gcdBody s (update (update s 0 (s 5)) 5 (wordValue (s 0)%wordValue (s 5)).bits) t := by
  obtain ⟨hd,h6,h7⟩ := hs
  obtain ⟨t,ht,he⟩ := eval_divide s hd h6 h7 hb
  let r := (wordValue (s 0)%wordValue (s 5)).bits
  let q := (wordValue (s 0)/wordValue (s 5)).bits
  let u := update (update s 0 r) 7 q
  let v := update (update u 6 (s 5)) 9 []
  let w := update (update v 5 r) 9 []
  let z := update (update w 0 (s 5)) 9 []
  have h9 := hd.2.2.2.2.2
  have hc1 : Eval (copy 5 6 9) u v (7*(s 5).length+7) := by
    simpa [v,u,h6,h9] using eval_copy (a := (5 : Fin 10)) (b := 6) (tmp := 9)
      (by decide) (by decide) (by decide) u
  have hc2 : Eval (copy 0 5 9) v w (7*r.length+2*(s 5).length+7) := by
    simpa [w,v,u] using eval_copy (a := (0 : Fin 10)) (b := 5) (tmp := 9)
      (by decide) (by decide) (by decide) v
  have hc3 : Eval (copy 6 0 9) w z (7*(s 5).length+2*r.length+7) := by
    simpa [z,w,v,u] using eval_copy (a := (6 : Fin 10)) (b := 0) (tmp := 9)
      (by decide) (by decide) (by decide) w
  have hclear6 : Eval (clear 6) z (update z 6 []) (2*(s 5).length+1) := by
    simpa [z,w,v,u] using eval_clear (6 : Fin 10) z
  have hclear7 : Eval (clear 7) (update z 6 []) (update (update z 6 []) 7 []) (2*q.length+1) := by
    simpa [z,w,v,u] using eval_clear (7 : Fin 10) (update z 6 [])
  have h := Eval.seq he (Eval.seq hc1 (Eval.seq hc2 (Eval.seq hc3 (Eval.seq hclear6 hclear7))))
  have heq : update (update z 6 []) 7 [] = update (update s 0 (s 5)) 5 r := by
    funext k; fin_cases k <;> simp [z,w,v,u,h6,h7,h9]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  have hrlen : r.length ≤ (s 5).length := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.mod_lt _ hb).trans (wordValue_lt _)
  have hqlen : q.length ≤ (s 0).length := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt (wordValue_lt _)
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right h0 1) (Nat.add_le_add_right h5 1)
  nlinarith

/-- Euclid's product is halved at every ordered step. -/
lemma gcd_product_halving {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    2*(a*(b%a)) ≤ a*b := by
  have hr := Nat.mod_lt b ha
  have hq : 1 ≤ b/a := (Nat.one_le_div_iff ha).mpr hab
  have hid := Nat.mod_add_div b a
  have hmul := Nat.mul_le_mul_left a hq
  have hhalf : 2*(b%a) ≤ b := by omega
  nlinarith

lemma eval_gcdLoop_ordered (f : ℕ) (s : Store (Fin 10)) (hs : gcdScratch s)
    (hcan0 : (wordValue (s 0)).bits=s 0) (hcan5 : (wordValue (s 5)).bits=s 5)
    (hab : wordValue (s 5)≤wordValue (s 0))
    (hf : wordValue (s 0)*wordValue (s 5)<2^f)
    (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ f*(500*(B+1)^2+1)+1,
      Eval gcdLoop s (update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []) t := by
  induction f generalizing s with
  | zero =>
    have hz : wordValue (s 5)=0 := by simp only [pow_zero] at hf; nlinarith
    have he5 : s 5=[] := by rw [←hcan5,hz]; rfl
    have heq : update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []=s := by
      simp [hz,hcan0,←he5]
    refine ⟨1,by simp,?_⟩
    rw [heq]
    exact Eval.whileNil he5
  | succ f ih =>
    by_cases hz : wordValue (s 5)=0
    · have he5 : s 5=[] := by rw [←hcan5,hz]; rfl
      have heq : update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []=s := by
        simp [hz,hcan0,←he5]
      refine ⟨1,by omega,?_⟩
      rw [heq]
      exact Eval.whileNil he5
    · have hb : 0<wordValue (s 5) := Nat.pos_of_ne_zero hz
      let u := update (update s 0 (s 5)) 5 (wordValue (s 0)%wordValue (s 5)).bits
      obtain ⟨t,ht,he⟩ := eval_gcdBody s hs hb B h0 h5
      have hu : gcdScratch u := by simpa [gcdScratch,divScratch,u] using hs
      have hu0 : (wordValue (u 0)).bits=u 0 := by simpa [u] using hcan5
      have hu5 : (wordValue (u 5)).bits=u 5 := by simp [u]
      have hule : wordValue (u 5)≤wordValue (u 0) := by simpa [u] using Nat.le_of_lt (Nat.mod_lt (wordValue (s 0)) hb)
      have huf : wordValue (u 0)*wordValue (u 5)<2^f := by
        have hh := gcd_product_halving hb hab
        simp only [pow_succ] at hf
        simp [u]
        nlinarith
      have hulen : (u 5).length≤B := by
        simp only [u,update_self]
        apply le_trans _ h5
        rw [Nat.size_eq_bits_len,Nat.size_le]
        exact (Nat.mod_lt _ hb).trans (wordValue_lt _)
      obtain ⟨v,hv,hl⟩ := ih u hu hu0 hu5 hule huf (by simpa [u] using h5) hulen
      have hnz : s 5≠[] := by intro hh; simp [hh] at hb
      have h := Eval.whileCons hnz he hl
      have hg : Nat.gcd (wordValue (s 5)) (wordValue (s 0)%wordValue (s 5)) =
          Nat.gcd (wordValue (s 0)) (wordValue (s 5)) := by
        calc _ = Nat.gcd (wordValue (s 0)%wordValue (s 5)) (wordValue (s 5)) := Nat.gcd_comm ..
             _ = Nat.gcd (wordValue (s 5)) (wordValue (s 0)) := (Nat.gcd_rec _ _).symm
             _ = _ := Nat.gcd_comm ..
      have heq : update (update u 0 (Nat.gcd (wordValue (u 0)) (wordValue (u 5))).bits) 5 [] =
          update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 [] := by
        simp [u,hg,update_idem,update_comm (show (0 : Fin 10) ≠ 5 by decide)]
      rw [heq] at h
      exact ⟨1+t+v,by nlinarith,h⟩


/-- No value-sized fuel: the compiler executes an ordinary while loop, and
Euclid's product-halving supplies a bound linear in the input bit lengths. -/
lemma eval_gcdLoop (s : Store (Fin 10)) (hs : gcdScratch s)
    (hcan0 : (wordValue (s 0)).bits=s 0) (hcan5 : (wordValue (s 5)).bits=s 5)
    (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ (2*B+1)*(500*(B+1)^2+1)+1,
      Eval gcdLoop s (update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []) t := by
  by_cases hz : wordValue (s 5)=0
  · have he5 : s 5=[] := by rw [←hcan5,hz]; rfl
    have heq : update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []=s := by
      simp [hz,hcan0,←he5]
    refine ⟨1,by omega,?_⟩
    rw [heq]
    exact Eval.whileNil he5
  · have hb : 0<wordValue (s 5) := Nat.pos_of_ne_zero hz
    let u := update (update s 0 (s 5)) 5 (wordValue (s 0)%wordValue (s 5)).bits
    obtain ⟨t,ht,he⟩ := eval_gcdBody s hs hb B h0 h5
    have hu : gcdScratch u := by simpa [gcdScratch,divScratch,u] using hs
    have hu0 : (wordValue (u 0)).bits=u 0 := by simpa [u] using hcan5
    have hu5 : (wordValue (u 5)).bits=u 5 := by simp [u]
    have hule : wordValue (u 5)≤wordValue (u 0) := by simpa [u] using Nat.le_of_lt (Nat.mod_lt (wordValue (s 0)) hb)
    have hu0len : (u 0).length≤B := by simpa [u] using h5
    have hu5len : (u 5).length≤B := by
      simp only [u,update_self]
      apply le_trans _ h5
      rw [Nat.size_eq_bits_len,Nat.size_le]
      exact (Nat.mod_lt _ hb).trans (wordValue_lt _)
    have hf : wordValue (u 0)*wordValue (u 5)<2^(2*B) := by
      have hlt0 := (wordValue_lt (u 0)).trans_le (Nat.pow_le_pow_right (by decide) hu0len)
      have hlt5 := (wordValue_lt (u 5)).trans_le (Nat.pow_le_pow_right (by decide) hu5len)
      rw [two_mul,pow_add]
      exact mul_lt_mul'' hlt0 hlt5 (Nat.zero_le _) (Nat.zero_le _)
    obtain ⟨v,hv,hl⟩ := eval_gcdLoop_ordered (2*B) u hu hu0 hu5 hule hf B hu0len hu5len
    have hnz : s 5≠[] := by intro hh; simp [hh] at hb
    have h := Eval.whileCons hnz he hl
    have hg : Nat.gcd (wordValue (s 5)) (wordValue (s 0)%wordValue (s 5)) =
        Nat.gcd (wordValue (s 0)) (wordValue (s 5)) := by
      calc _ = Nat.gcd (wordValue (s 0)%wordValue (s 5)) (wordValue (s 5)) := Nat.gcd_comm ..
           _ = Nat.gcd (wordValue (s 5)) (wordValue (s 0)) := (Nat.gcd_rec _ _).symm
           _ = _ := Nat.gcd_comm ..
    have heq : update (update u 0 (Nat.gcd (wordValue (u 0)) (wordValue (u 5))).bits) 5 [] =
        update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 [] := by
      simp [u,hg,update_idem,update_comm (show (0 : Fin 10) ≠ 5 by decide)]
    rw [heq] at h
    exact ⟨1+t+v,by nlinarith,h⟩

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Destructive exact binary quotient, retaining its positive denominator. -/
def quotient : Program (Fin 10) := .seq divide (.seq (copy 7 0 9) (clear 7))

lemma eval_quotient (s : Store (Fin 10)) (hs : gcdScratch s)
    (hb : 0<wordValue (s 5)) (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ 400*(B+1)^2,
      Eval quotient s (update s 0 (wordValue (s 0)/wordValue (s 5)).bits) t := by
  obtain ⟨hd,h6,h7⟩ := hs
  obtain ⟨t,ht,he⟩ := eval_divide s hd h6 h7 hb
  let q := (wordValue (s 0)/wordValue (s 5)).bits
  let r := (wordValue (s 0)%wordValue (s 5)).bits
  let u := update (update s 0 r) 7 q
  let v := update (update u 0 q) 9 []
  have h9 := hd.2.2.2.2.2
  have hc : Eval (copy 7 0 9) u v (7*q.length+2*r.length+7) := by
    simpa [q,r,u,v,h9] using eval_copy (a := (7 : Fin 10)) (b := 0) (tmp := 9)
      (by decide) (by decide) (by decide) u
  have hz : Eval (clear 7) v (update s 0 q) (2*q.length+1) := by
    have hh := eval_clear (7 : Fin 10) v
    have heq : update v 7 []=update s 0 q := by
      funext k; fin_cases k <;> simp [v,u,h7,h9]
    rw [heq] at hh
    simpa [v,u] using hh
  have hbq : q.length≤B := by
    apply le_trans _ h0
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt (wordValue_lt _)
  have hbr : r.length≤B := by
    apply le_trans _ h5
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.mod_lt _ hb).trans (wordValue_lt _)
  refine ⟨_,?_,Eval.seq he (Eval.seq hc hz)⟩
  have hp := Nat.mul_le_mul h0 h5
  nlinarith

/-- Extra work registers for retaining numerator and denominator through Euclid. -/
def fractionArith : Fin 10 ↪ Fin 12 :=
  ⟨fun i => ⟨i.val,by omega⟩,by intro i j h; apply Fin.ext; exact congrArg (fun x : Fin 12 => x.val) h⟩

@[simp] lemma fractionArith_val (i : Fin 10) : (fractionArith i).val=i.val := rfl

def fractionScratch (s : Store (Fin 12)) : Prop :=
  ∀ k : Fin 10, k≠0 → k≠5 → s (fractionArith k)=[]

lemma fractionScratch_gcd (s : Store (Fin 12)) (hs : fractionScratch s) :
    gcdScratch (fun k => s (fractionArith k)) := by
  unfold gcdScratch divScratch
  exact ⟨⟨hs 1 (by decide) (by decide),hs 2 (by decide) (by decide),
    hs 3 (by decide) (by decide),hs 4 (by decide) (by decide),
    hs 8 (by decide) (by decide),hs 9 (by decide) (by decide)⟩,
    hs 6 (by decide) (by decide),hs 7 (by decide) (by decide)⟩

lemma eval_fractionGcd (s : Store (Fin 12)) (hs : fractionScratch s)
    (hcan0 : (wordValue (s 0)).bits=s 0) (hcan5 : (wordValue (s 5)).bits=s 5)
    (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ (2*B+1)*(500*(B+1)^2+1)+1,
      Eval (gcdLoop.rename fractionArith) s
        (update (update s 0 (Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) 5 []) t := by
  obtain ⟨t,ht,he⟩ := eval_gcdLoop (fun k => s (fractionArith k))
    (fractionScratch_gcd s hs) hcan0 hcan5 B h0 h5
  have hh := eval_rename_from fractionArith fractionArith.injective s he
  simp only [extend_update_store fractionArith fractionArith.injective,
    extend_pull_store fractionArith fractionArith.injective] at hh
  exact ⟨t,ht,hh⟩

lemma eval_fractionQuotient (s : Store (Fin 12)) (hs : fractionScratch s)
    (hb : 0<wordValue (s 5)) (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ 400*(B+1)^2,
      Eval (quotient.rename fractionArith) s
        (update s 0 (wordValue (s 0)/wordValue (s 5)).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_quotient (fun k => s (fractionArith k))
    (fractionScratch_gcd s hs) hb B h0 h5
  have hh := eval_rename_from fractionArith fractionArith.injective s he
  simp only [extend_update_store fractionArith fractionArith.injective,
    extend_pull_store fractionArith fractionArith.injective] at hh
  exact ⟨t,ht,hh⟩

lemma fractionScratch_update (s : Store (Fin 12)) (hs : fractionScratch s)
    (i : Fin 12) (hi : i = 0 ∨ i = 5 ∨ 10 ≤ i.val) (w : List Bool) :
    fractionScratch (update s i w) := by
  intro k h0 h5
  have hki : fractionArith k≠i := by
    rcases hi with rfl|rfl|hi
    · intro h; have hh := congrArg Fin.val h; apply h0; apply Fin.ext; exact hh
    · intro h; have hh := congrArg Fin.val h; apply h5; apply Fin.ext; exact hh
    · intro h; have hh := congrArg Fin.val h; simp only [fractionArith_val] at hh; omega
  simp [hki,hs k h0 h5]

end RationalHitting.StackLanguage

end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.RationalHitting.BinaryFactorial

-- OAI/Computability/RationalHitting/BinaryBinomial.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Clean multiplication interface used by the finite rising-product loop. -/
def multiplyClean : Program (Fin 8) :=
  .seq multiply (.seq (clear 0) (.seq (copy 2 0 7) (clear 2)))

lemma eval_multiplyClean (s : Store (Fin 8)) (hf : ∀ k : Fin 8, 2≤k.val → s k=[])
    (B : ℕ) (ha : (s 0).length≤B) (hb : (s 1).length≤B) :
    ∃ t≤200*(B+1)^4, Eval multiplyClean s
      (update (update s 0 (wordValue (s 0)*wordValue (s 1)).bits) 1 []) t := by
  obtain ⟨t,ht,hm⟩ := eval_multiply s (hf 2 (by decide)) (fun k hk => hf k (by omega))
  let A := wordValue (s 0)
  let D := wordValue (s 1)
  let u := update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 []) 2 (A*D).bits
  let v := update u 0 []
  let z := update v 0 (A*D).bits
  have h1 : Eval (clear 0) u v (2*((s 1).length+(s 0).length)+1) := by
    simpa [u,v] using eval_clear (0 : Fin 8) u
  have h2 : Eval (copy 2 0 7) v z (7*(A*D).bits.length+7) := by
    have hh := eval_copy (a:=(2 : Fin 8)) (b:=0) (tmp:=7) (by decide) (by decide) (by decide) v
    have he : update (update v 0 (v 2)) 7 []=z := by
      funext k; fin_cases k <;> simp [u,v,z,hf 7 (by decide)]
    rw [he] at hh
    simpa [u,v,hf 7 (by decide)] using hh
  have h3 := eval_clear (2 : Fin 8) z
  have he : update z 2 []=update (update s 0 (A*D).bits) 1 [] := by
    funext k; fin_cases k <;> simp [z,v,u,hf 2 (by decide)]
  rw [he] at h3
  have hm' : Eval multiply s u t := hm
  have h := Eval.seq hm' (Eval.seq h1 (Eval.seq h2 h3))
  refine ⟨_,?_,h⟩
  have hp : (A*D).bits.length≤2*B := (product_bits_length (s 0) (s 1)).trans (by omega)
  simp [z,v,u] at *
  have h₀ : (s 0).length+(s 1).length≤2*B := by omega
  have h₁ : (s 1).length*((s 0).length+(s 1).length)≤2*B^2 := by nlinarith
  have h₂ : ((s 0).length+(s 1).length)*(7*((s 1).length*((s 0).length+(s 1).length))+34)≤
      2*B*(14*B^2+34) := Nat.mul_le_mul h₀ (by omega)
  have h₃ := Nat.mul_le_mul hb (Nat.add_le_add_right h₂ 23)
  nlinarith only [ht,hp,h₀,h₁,h₃,Nat.zero_le (B^2),Nat.zero_le (B^3)]

def factorMul : Fin 8 ↪ Fin 10 := ⟨fun k => ⟨k.val,by omega⟩,by intro i j h; exact Fin.ext (show i.val=j.val from congrArg (fun k : Fin 10 => k.val) h)⟩

def factorialScratch (s : Store (Fin 10)) : Prop :=
  ∀ k : Fin 10, 1≤k.val → k.val<8 → s k=[]

lemma eval_factorMul (s : Store (Fin 10)) (hf : ∀ k : Fin 10, 2≤k.val → k.val<8 → s k=[])
    (B : ℕ) (ha : (s 0).length≤B) (hb : (s 1).length≤B) :
    ∃ t≤200*(B+1)^4, Eval (multiplyClean.rename factorMul) s
      (update (update s 0 (wordValue (s 0)*wordValue (s 1)).bits) 1 []) t := by
  obtain ⟨t,ht,he⟩ := eval_multiplyClean (fun k => s (factorMul k))
    (fun k hk => hf (factorMul k) hk (by exact k.isLt)) B ha hb
  have hh := eval_rename_from factorMul factorMul.injective s he
  have hx : extend factorMul (update (update (fun k => s (factorMul k)) 0
      (wordValue (s 0)*wordValue (s 1)).bits) 1 []) s =
      update (update s 0 (wordValue (s 0)*wordValue (s 1)).bits) 1 [] := by
    simp only [extend_update_store _ factorMul.injective,extend_pull_store _ factorMul.injective]
    rfl
  change Eval (multiplyClean.rename factorMul) s
    (extend factorMul (update (update (fun k => s (factorMul k)) 0
      (wordValue (s 0)*wordValue (s 1)).bits) 1 []) s) t at hh
  rw [hx] at hh
  exact ⟨t,ht,hh⟩

/-- One rising-product step: multiply accumulator by the copied current index,
advance the binary index, and drop one symbol of the unary loop counter. -/
def factorialBody : Program (Fin 10) :=
  .seq (copy 8 1 7) (.seq (multiplyClean.rename factorMul)
    (.seq (increment 8 5 6) (.drop 9)))

lemma eval_factorialBody (s : Store (Fin 10)) (hf : factorialScratch s)
    (B : ℕ) (h0 : (s 0).length≤B) (h8 : (s 8).length≤B) :
    ∃ t≤300*(B+1)^4, Eval factorialBody s
      (update (update (update s 0 (wordValue (s 0)*wordValue (s 8)).bits)
        8 (incrementWord (s 8))) 9 (s 9).tail) t := by
  let u := update s 1 (s 8)
  let v := update s 0 (wordValue (s 0)*wordValue (s 8)).bits
  let z := update v 8 (incrementWord (s 8))
  have h1 : Eval (copy 8 1 7) s u (7*(s 8).length+7) := by
    have hh := eval_copy (a:=(8 : Fin 10)) (b:=1) (tmp:=7) (by decide) (by decide) (by decide) s
    have he : update (update s 1 (s 8)) 7 []=u := by
      funext k; fin_cases k <;> simp [u,hf 7 (by decide) (by decide)]
    rw [he] at hh
    simpa [hf 1 (by decide) (by decide),hf 7 (by decide) (by decide)] using hh
  obtain ⟨t,ht,hh⟩ := eval_factorMul u (by
    intro k hk hk'; have h := hf k (by omega) hk'; simp [u,show k≠1 by omega,h])
    B (by simpa [u] using h0) (by simpa [u] using h8)
  have he : update (update u 0 (wordValue (u 0)*wordValue (u 1)).bits) 1 []=v := by
    funext k; fin_cases k <;> simp [v,u,hf 1 (by decide) (by decide)]
  rw [he] at hh
  obtain ⟨t',ht',hi⟩ := eval_increment (a:=(8 : Fin 10)) (tmp:=5) (flag:=6)
    (by decide) (by decide) (by decide) v
  have he' : update (update (update v 8 (incrementWord (v 8))) 5 []) 6 []=z := by
    funext k; fin_cases k <;> simp [z,v,hf 5 (by decide) (by decide),hf 6 (by decide) (by decide)]
  rw [he'] at hi
  have hd : Eval (Program.drop 9) z (update z 9 (s 9).tail) 1 := by
    simpa [z,v] using Eval.drop (9 : Fin 10) z
  have hs := Eval.seq h1 (Eval.seq hh (Eval.seq hi hd))
  refine ⟨_,?_,hs⟩
  simp [v,hf 5 (by decide) (by decide),hf 6 (by decide) (by decide)] at ht'
  nlinarith only [ht,ht',h8,Nat.zero_le (B^2),Nat.zero_le (B^3)]

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma factorial_wordValue_bits (n : ℕ) : wordValue n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn]
    cases b <;> simp [wordValue,ih,Nat.bit] ; omega

def factorialLoop : Program (Fin 10) := .loop 9 factorialBody

/-- Rising products, with a unary iteration budget obtained from the input.
No scalar factorial operation occurs in this fixed finite program. -/
lemma eval_factorialLoop (n L : ℕ) (s : Store (Fin 10))
    (hf : factorialScratch s) (hcan : (wordValue (s 0)).bits=s 0)
    (hn : (s 9).length=n)
    (hp : (s 0).length+n*((s 8).length+n)≤L)
    (hi : (s 8).length+n≤L) :
    ∃ t≤n*(300*(L+1)^4+1)+1, ∃ v,
      Eval factorialLoop s v t ∧
      v 0 = (wordValue (s 0)*(wordValue (s 8)).ascFactorial n).bits ∧
      wordValue (v 8)=wordValue (s 8)+n ∧ v 9=[] ∧ factorialScratch v ∧
      (v 8).length≤(s 8).length+n := by
  induction n generalizing s with
  | zero =>
    have hz : s 9=[] := List.length_eq_zero_iff.mp hn
    exact ⟨1,by simp,s,Eval.whileNil hz,by simpa using hcan.symm,by simp,hz,hf,by simp⟩
  | succ n ih =>
    let u := update (update (update s 0 (wordValue (s 0)*wordValue (s 8)).bits)
      8 (incrementWord (s 8))) 9 (s 9).tail
    obtain ⟨t,ht,he⟩ := eval_factorialBody s hf L (by omega) (by omega)
    have hu : factorialScratch u := by
      intro k hk hk'; simpa [u,show k≠0 by omega,show k≠8 by omega,show k≠9 by omega]
        using hf k hk hk'
    have hc : (wordValue (u 0)).bits=u 0 := by simp [u]
    have hcnt : (u 9).length=n := by simp [u,List.length_tail,hn]
    have hlen0 : (u 0).length≤(s 0).length+(s 8).length := by
      simpa [u] using product_bits_length (s 0) (s 8)
    have hlen8 : (u 8).length≤(s 8).length+1 := by
      simpa [u] using incrementWord_length (s 8)
    have hpot : (u 0).length+n*((u 8).length+n)≤L := by nlinarith
    have hidx : (u 8).length+n≤L := by omega
    obtain ⟨w,hw,v,hv,hv0,hv8,hv9,hvf,hvl⟩ := ih u hu hc hcnt hpot hidx
    have hstep : Eval factorialBody s u t := he
    have hne : s 9≠[] := by intro h; simp [h] at hn
    refine ⟨1+t+w,by nlinarith,v,Eval.whileCons hne hstep hv,?_,?_,hv9,hvf,?_⟩
    · have hasc := Nat.ascFactorial_mul_ascFactorial (wordValue (s 8)) 1 n
      have hid : wordValue (s 8)*(wordValue (s 8)+1).ascFactorial n =
          (wordValue (s 8)).ascFactorial (n+1) := by
        simpa [Nat.ascFactorial_succ,Nat.add_comm] using hasc
      simpa [u,Nat.mul_assoc,hid] using hv0
    · simpa [u,Nat.add_assoc,Nat.add_comm] using hv8
    · omega

/-- Ordinary factorial on unary n, including zero, with polynomial bit cost.
The two binary registers initially contain 1; no computed value is an input. -/
theorem eval_factorial (n : ℕ) (s : Store (Fin 10))
    (hf : factorialScratch s) (h0 : s 0=[true]) (h8 : s 8=[true])
    (h9 : (s 9).length=n) :
    ∃ t≤n*(300*(1+n*(1+n)+1)^4+1)+1, ∃ v,
      Eval factorialLoop s v t ∧ v 0=n.factorial.bits ∧
      wordValue (v 8)=n+1 ∧ v 9=[] ∧ factorialScratch v := by
  obtain ⟨t,ht,v,hv,hv0,hv8,hv9,hvf,hvl⟩ :=
    eval_factorialLoop n (1+n*(1+n)) s hf (by simp [h0,wordValue]) h9
      (by simp [h0,h8]) (by simp [h8]; nlinarith)
  exact ⟨t,ht,v,hv,by simpa [h0,h8,wordValue,Nat.one_ascFactorial] using hv0,
    by simpa [h8,wordValue,Nat.add_comm] using hv8,hv9,hvf⟩

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma factorial_bits_length (n : ℕ) : n.factorial.bits.length≤1+n*(n+1) := by
  have hbits (k : ℕ) : k.bits.length≤k := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    induction k with
    | zero => decide
    | succ k ih => simp only [pow_succ]; nlinarith
  induction n with
  | zero => decide
  | succ n ih =>
    have hm := product_bits_length (n+1).bits n.factorial.bits
    simp only [factorial_wordValue_bits,←Nat.factorial_succ] at hm
    have hn := hbits (n+1)
    nlinarith

/-- Factorial with clean local registers: only the unary counter and output
register are changed. This is the binary subroutine for the Taylor binomials. -/
def factorialCore : Program (Fin 10) :=
  .seq (.push 0 true) (.seq (.push 8 true) (.seq factorialLoop (clear 8)))

lemma eval_factorialCore (s : Store (Fin 10))
    (hs : ∀ k : Fin 10, k.val<9 → s k=[]) :
    ∃ t≤(s 9).length*(300*(1+(s 9).length*(1+(s 9).length)+1)^4+1)+2*(s 9).length+10,
    Eval factorialCore s (update (update s 0 (s 9).length.factorial.bits) 9 []) t := by
  let u := update s 0 [true]
  let v := update u 8 [true]
  have h1 : Eval (Program.push 0 true) s u 1 := by simpa [u,hs 0 (by decide)] using Eval.push (0 : Fin 10) true s
  have h2 : Eval (Program.push 8 true) u v 1 := by simpa [v,u,hs 8 (by decide)] using Eval.push (8 : Fin 10) true u
  have hf : factorialScratch v := by
    intro k hk hk'; simp [v,u,show k≠0 by omega,show k≠8 by omega,hs k (by omega)]
  obtain ⟨t,ht,z,hz,hz0,hz8,hz9,hzf,hzl⟩ := eval_factorialLoop (s 9).length
    (1+(s 9).length*(1+(s 9).length)) v hf (by simp [v,u,wordValue])
    (by simp [v,u]) (by simp [v,u]) (by simp [v,u];nlinarith)
  have hz0' : z 0=(s 9).length.factorial.bits := by
    simpa [v,u,wordValue,Nat.one_ascFactorial] using hz0
  have h3 := eval_clear (8 : Fin 10) z
  have heq : update z 8 []=update (update s 0 (s 9).length.factorial.bits) 9 [] := by
    funext k; fin_cases k <;> simp [hz0',hz9,hzf 1 (by decide) (by decide),hzf 2 (by decide) (by decide),
      hzf 3 (by decide) (by decide),hzf 4 (by decide) (by decide),hzf 5 (by decide) (by decide),
      hzf 6 (by decide) (by decide),hzf 7 (by decide) (by decide),hs 1 (by decide),hs 2 (by decide),
      hs 3 (by decide),hs 4 (by decide),hs 5 (by decide),hs 6 (by decide),hs 7 (by decide),hs 8 (by decide)]
  rw [heq] at h3
  have hh := Eval.seq h1 (Eval.seq h2 (Eval.seq hz h3))
  refine ⟨_,?_,hh⟩
  simp [v,u] at ht hzl
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

def unaryDiffBody (a b flag : K) : Program K :=
  .branch a (.seq (.drop b) (.push flag true))
    (.seq (.drop a) (.drop b)) (.seq (.drop a) (.drop b))
def unaryDiff (a b flag : K) : Program K := .loop b (unaryDiffBody a b flag)

/-- Variable-length subtraction of unary loop counters. The leftover flag is
nonempty exactly when the second counter exceeded the first. -/
theorem eval_unaryDiff {a b flag : K} (hab : a≠b) (haf : a≠flag) (hbf : b≠flag)
    (s : Store K) :
    Eval (unaryDiff a b flag) s
      (update (update (update s a ((s a).drop (s b).length)) b [])
        flag (List.replicate ((s b).length-(s a).length) true++s flag))
      (5*(s b).length+1) := by
  generalize he : s b=w
  induction w generalizing s with
  | nil =>
    have heq : update (update (update s a (s a)) b []) flag (s flag)=s := by
      simp [←he]
    simp only [List.length_nil,List.drop_zero,Nat.zero_sub,List.replicate_zero,List.nil_append,
      Nat.mul_zero,Nat.zero_add,heq]
    exact Eval.whileNil he
  | cons x w ih =>
    cases ha : s a with
    | nil =>
      let u := update (update s b w) flag (true::s flag)
      have h1 : Eval (Program.drop b) s (update s b w) 1 := by
        simpa [he] using Eval.drop b s
      have h2 : Eval (Program.push flag true) (update s b w) u 1 := by
        simpa [u,Ne.symm hbf] using Eval.push flag true (update s b w)
      have hb : Eval (unaryDiffBody a b flag) s u 4 := Eval.branchNone ha (Eval.seq h1 h2)
      have hu : u b=w := by simp [u,hbf]
      have hl := ih u hu
      have hh := Eval.whileCons (by simp [he]) hb hl
      have heq : update (update (update u a ((u a).drop w.length)) b [])
          flag (List.replicate (w.length-(u a).length) true++u flag) =
          update (update (update s a ((s a).drop (x::w).length)) b [])
          flag (List.replicate ((x::w).length-(s a).length) true++s flag) := by
        funext k; by_cases hk : k=a <;> by_cases hk' : k=b <;> by_cases hk'' : k=flag <;>
          simp_all [u,List.replicate_add,List.append_assoc]
      rw [heq] at hh
      convert hh using 1 <;> simp [unaryDiff,ha] ; ring
    | cons y v =>
      let u := update (update s a v) b w
      have h1 : Eval (Program.drop a) s (update s a v) 1 := by simpa [ha] using Eval.drop a s
      have h2 : Eval (Program.drop b) (update s a v) u 1 := by
        simpa [u,Ne.symm hab,he] using Eval.drop b (update s a v)
      have hb : Eval (unaryDiffBody a b flag) s u 4 := by
        cases y
        · exact Eval.branchFalse ha (Eval.seq h1 h2)
        · exact Eval.branchTrue ha (Eval.seq h1 h2)
      have hu : u b=w := by simp [u]
      have hl := ih u hu
      have hh := Eval.whileCons (by simp [he]) hb hl
      have heq : update (update (update u a ((u a).drop w.length)) b [])
          flag (List.replicate (w.length-(u a).length) true++u flag) =
          update (update (update s a ((s a).drop (x::w).length)) b [])
          flag (List.replicate ((x::w).length-(s a).length) true++s flag) := by
        funext k; by_cases hk : k=a <;> by_cases hk' : k=b <;> by_cases hk'' : k=flag <;>
          simp_all [u]
      rw [heq] at hh
      convert hh using 1 <;> simp [unaryDiff,ha] ; ring

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage.Binomial
open Function

def arith : Fin 10 ↪ Fin 18 := ⟨fun k => ⟨k.val,by omega⟩,by
  intro i j h; exact Fin.ext (show i.val=j.val from congrArg (fun k : Fin 18 => k.val) h)⟩

def lowEmpty (s : Store (Fin 18)) : Prop := ∀ k : Fin 18, k.val<10 → s k=[]
def factorialCost (n : ℕ) : ℕ := n*(300*(1+n*(1+n)+1)^4+1)+2*n+10

def factorBlock (a b : Fin 18) : Program (Fin 18) :=
  .seq (copy a 9 17) (.seq (factorialCore.rename arith) (.seq (copy 0 b 17) (clear 0)))

def factorCost (n b : ℕ) : ℕ := factorialCost n+7*n+9*(1+n*(n+1))+2*b+20

lemma eval_factorBlock (a b : Fin 18) (ha : 10≤a.val) (hb : 10≤b.val)
    (ha17 : a≠17) (hb17 : b≠17) (s : Store (Fin 18)) (hs : lowEmpty s) (h17 : s 17=[]) :
    ∃ t≤factorCost (s a).length (s b).length,
      Eval (factorBlock a b) s (update s b (s a).length.factorial.bits) t := by
  have ha9 : a≠9 := by omega
  have hb0 : b≠0 := by omega
  let n := (s a).length
  let f := n.factorial.bits
  let u := update s 9 (s a)
  let v := update s 0 f
  let w := update v b f
  have e1 : Eval (copy a 9 17) s u (7*n+7) := by
    have hh := eval_copy (a:=a) (b:=9) (tmp:=17) ha9 ha17 (by decide) s
    have hx : update (update s 9 (s a)) 17 []=u := by
      funext k; by_cases h9 : k=9 <;> by_cases h17k : k=17 <;> simp_all [u]
    rw [hx] at hh
    simpa [n,hs 9 (by decide),h17] using hh
  obtain ⟨t,ht,he⟩ := eval_factorialCore (fun k => u (arith k)) (by
    intro k hk
    have ha9 : arith k≠9 := by intro hh; have hv:=congrArg (fun k : Fin 18 => k.val) hh; change k.val=9 at hv; omega
    simpa [u,ha9] using hs (arith k) (by change k.val<10;omega))
  have he' := eval_rename_from arith arith.injective u he
  have hx : extend arith (update (update (fun k => u (arith k)) 0
      (u (arith 9)).length.factorial.bits) 9 []) u = v := by
    simp only [extend_update_store _ arith.injective,extend_pull_store _ arith.injective]
    change update (update u 0 (u 9).length.factorial.bits) 9 []=v
    funext k; by_cases h0 : k=0 <;> by_cases h9 : k=9 <;> simp_all [u,v,f,n,hs 9 (by decide)]
  rw [hx] at he'
  have e2 : Eval (factorialCore.rename arith) u v t := he'
  have e3 : Eval (copy 0 b 17) v w (7*f.length+2*(s b).length+7) := by
    have hh := eval_copy (a:=(0 : Fin 18)) (b:=b) (tmp:=17) (Ne.symm hb0) (by decide) hb17 v
    have hx : update (update v b (v 0)) 17 []=w := by
      funext k; by_cases h0 : k=0 <;> by_cases hbk : k=b <;>
        by_cases h17k : k=17 <;> simp_all [v,w]
    rw [hx] at hh
    simpa [v,h17,hb0] using hh
  have e4 := eval_clear (0 : Fin 18) w
  have hx' : update w 0 []=update s b f := by
    funext k; by_cases h0 : k=0 <;> by_cases hbk : k=b <;> simp_all [w,v,hs 0 (by decide)]
  rw [hx'] at e4
  have hh := Eval.seq e1 (Eval.seq e2 (Eval.seq e3 e4))
  refine ⟨_,?_,hh⟩
  change t≤factorialCost n at ht
  have hfl : f.length ≤ 1+n*(n+1) := factorial_bits_length n
  simp only [w,update_of_ne (Ne.symm hb0),v,update_self]
  change _≤factorCost n (s b).length
  unfold factorCost
  omega

end RationalHitting.StackLanguage.Binomial

namespace RationalHitting.StackLanguage.Binomial
open Function

def input (n k : ℕ) : Store (Fin 18) :=
  update (update (fun _ => []) 14 (List.replicate n true)) 15 (List.replicate k true)
def prepared (n k : ℕ) : Store (Fin 18) :=
  update (update (input n k) 12 (List.replicate (n-k) true)) 13 (List.replicate (k-n) true)

def prepare : Program (Fin 18) :=
  .seq (copy 14 12 17) (.seq (copy 15 16 17) (unaryDiff 12 16 13))

lemma eval_prepare (n k : ℕ) : Eval prepare (input n k) (prepared n k) (7*n+12*k+17) := by
  let s := input n k
  let u := update s 12 (List.replicate n true)
  let v := update u 16 (List.replicate k true)
  have h1 := eval_copy (a:=(14 : Fin 18)) (b:=12) (tmp:=17) (by decide) (by decide) (by decide) s
  have he1 : update (update s 12 (s 14)) 17 []=u := by
    funext j; fin_cases j <;> simp [s,u,input]
  rw [he1] at h1
  have e1 : Eval (copy 14 12 17) s u (7*n+7) := by simpa [s,input] using h1
  have h2 := eval_copy (a:=(15 : Fin 18)) (b:=16) (tmp:=17) (by decide) (by decide) (by decide) u
  have he2 : update (update u 16 (u 15)) 17 []=v := by
    funext j; fin_cases j <;> simp [v,u,s,input]
  rw [he2] at h2
  have e2 : Eval (copy 15 16 17) u v (7*k+7) := by simpa [u,s,input] using h2
  have h3 := eval_unaryDiff (a:=(12 : Fin 18)) (b:=16) (flag:=13) (by decide) (by decide) (by decide) v
  have he3 : update (update (update v 12 ((v 12).drop (v 16).length)) 16 []) 13
      (List.replicate ((v 16).length-(v 12).length) true++v 13)=prepared n k := by
    funext j; fin_cases j <;> simp [prepared,v,u,s,input]
  rw [he3] at h3
  have e3 : Eval (unaryDiff 12 16 13) v (prepared n k) (5*k+1) := by simpa [v,u,s,input] using h3
  convert Eval.seq e1 (Eval.seq e2 e3) using 1 <;> first |rfl |omega

lemma lowEmpty_input (n k : ℕ) : lowEmpty (input n k) := by
  intro j hj
  simp [input,show j≠14 by omega,show j≠15 by omega]
lemma lowEmpty_update (s : Store (Fin 18)) (hs : lowEmpty s) (j : Fin 18) (hj : 10≤j.val) (w : List Bool) :
    lowEmpty (update s j w) := by
  intro i hi
  simpa [show i≠j by intro he;subst j;omega] using hs i hi
lemma lowEmpty_prepared (n k : ℕ) : lowEmpty (prepared n k) :=
  lowEmpty_update _ (lowEmpty_update _ (lowEmpty_input n k) 12 (by decide) _) 13 (by decide) _

end RationalHitting.StackLanguage.Binomial

end OAI

end

-- OAI/Computability/RationalHitting/BinomialBounds.lean
section

namespace OAI

namespace RationalHitting.StackLanguage.Binomial
open Function

def allFactors : Program (Fin 18) :=
  .seq (factorBlock 14 10) (.seq (factorBlock 15 11) (factorBlock 12 16))
def factored (n k : ℕ) : Store (Fin 18) :=
  update (update (update (prepared n k) 10 n.factorial.bits) 11 k.factorial.bits) 16 (n-k).factorial.bits

lemma eval_allFactors (n k : ℕ) :
    ∃ t≤factorCost n 0+factorCost k 0+factorCost (n-k) 0+2,
      Eval allFactors (prepared n k) (factored n k) t := by
  let u := update (prepared n k) 10 n.factorial.bits
  let v := update u 11 k.factorial.bits
  obtain ⟨t1,ht1,h1⟩ := eval_factorBlock 14 10 (by decide) (by decide) (by decide) (by decide)
    (prepared n k) (lowEmpty_prepared n k) (by simp [prepared,input])
  have e1 : Eval (factorBlock 14 10) (prepared n k) u t1 := by simpa [u,prepared,input] using h1
  have hu : lowEmpty u := lowEmpty_update _ (lowEmpty_prepared n k) 10 (by decide) _
  obtain ⟨t2,ht2,h2⟩ := eval_factorBlock 15 11 (by decide) (by decide) (by decide) (by decide)
    u hu (by simp [u,prepared,input])
  have e2 : Eval (factorBlock 15 11) u v t2 := by simpa [v,u,prepared,input] using h2
  have hv : lowEmpty v := lowEmpty_update _ hu 11 (by decide) _
  obtain ⟨t3,ht3,h3⟩ := eval_factorBlock 12 16 (by decide) (by decide) (by decide) (by decide)
    v hv (by simp [v,u,prepared,input])
  have e3 : Eval (factorBlock 12 16) v (factored n k) t3 := by simpa [factored,v,u,prepared,input] using h3
  refine ⟨_,?_,Eval.seq e1 (Eval.seq e2 e3)⟩
  simp [v,u,prepared,input] at ht1 ht2 ht3
  omega

def cleanMul : Program (Fin 18) := (multiplyClean.rename factorMul).rename arith
lemma eval_cleanMul (s : Store (Fin 18))
    (hs : ∀ j : Fin 18, 2≤j.val → j.val<8 → s j=[])
    (B : ℕ) (h0 : (s 0).length≤B) (h1 : (s 1).length≤B) :
    ∃ t≤200*(B+1)^4, Eval cleanMul s
      (update (update s 0 (wordValue (s 0)*wordValue (s 1)).bits) 1 []) t := by
  obtain ⟨t,ht,he⟩ := eval_factorMul (fun j => s (arith j))
    (fun j hj hj' => hs (arith j) hj hj') B h0 h1
  have hh := eval_rename_from arith arith.injective s he
  simp only [extend_update_store _ arith.injective,extend_pull_store _ arith.injective] at hh
  exact ⟨t,ht,hh⟩

lemma eval_cleanQuotient (s : Store (Fin 18))
    (hs : gcdScratch (fun j => s (arith j))) (hd : 0<wordValue (s 5))
    (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t≤400*(B+1)^2, Eval (quotient.rename arith) s
      (update s 0 (wordValue (s 0)/wordValue (s 5)).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_quotient (fun j => s (arith j)) hs hd B h0 h5
  have hh := eval_rename_from arith arith.injective s he
  simp only [extend_update_store _ arith.injective,extend_pull_store _ arith.injective] at hh
  exact ⟨t,ht,hh⟩

end RationalHitting.StackLanguage.Binomial

namespace RationalHitting.StackLanguage.Binomial
open Function

lemma eval_copy_clean {a b : Fin 18} (hab : a≠b) (ha : a≠17) (hb : b≠17)
    (s : Store (Fin 18)) (h17 : s 17=[]) :
    Eval (copy a b 17) s (update s b (s a)) (7*(s a).length+2*(s b).length+7) := by
  have hh := eval_copy hab ha hb s
  have heq : update (update s b (s a)) 17 []=update s b (s a) := by
    funext j; by_cases hj : j=b <;> by_cases hj17 : j=17 <;> simp_all
  rw [heq] at hh
  simpa [h17] using hh

def ratio : Program (Fin 18) :=
  .seq (copy 11 0 17) (.seq (copy 16 1 17) (.seq cleanMul
    (.seq (copy 0 5 17) (.seq (copy 10 0 17) (.seq (quotient.rename arith)
      (.seq (clear 5) (.seq (clear 10) (.seq (clear 11) (.seq (clear 12) (clear 16))))))))))

def width (n k : ℕ) : ℕ := (1+n*(n+1))+(1+k*(k+1))+(1+(n-k)*((n-k)+1))
def ratioCost (n k : ℕ) : ℕ :=
  200*(width n k+1)^4+400*(width n k+1)^2+100*width n k+10*(n+k)+100

lemma eval_ratio (n k : ℕ) (hk : k≤n) :
    ∃ t≤ratioCost n k, Eval ratio (factored n k)
      (update (input n k) 0 (n.choose k).bits) t := by
  let a := n.factorial
  let b := k.factorial
  let c := (n-k).factorial
  let s := factored n k
  let u1 := update s 0 b.bits
  let u2 := update u1 1 c.bits
  let u3 := update (update u2 0 (b*c).bits) 1 []
  let u4 := update u3 5 (b*c).bits
  let u5 := update u4 0 a.bits
  let u6 := update u5 0 (a/(b*c)).bits
  let u7 := update u6 5 []
  let u8 := update u7 10 []
  let u9 := update u8 11 []
  let u10 := update u9 12 []
  have ha : a.bits.length≤1+n*(n+1) := factorial_bits_length n
  have hb : b.bits.length≤1+k*(k+1) := factorial_bits_length k
  have hc : c.bits.length≤1+(n-k)*((n-k)+1) := factorial_bits_length (n-k)
  have hp : (b*c).bits.length≤b.bits.length+c.bits.length := by
    simpa using product_bits_length b.bits c.bits
  have hal : a.bits.length≤width n k := by unfold width;omega
  have hbl : b.bits.length≤width n k := by unfold width;omega
  have hcl : c.bits.length≤width n k := by unfold width;omega
  have hpl : (b*c).bits.length≤width n k := by unfold width;omega
  have e1 : Eval (copy 11 0 17) s u1 (7*b.bits.length+7) := by
    simpa [u1,s,factored,prepared,input,b] using
      eval_copy_clean (a:=(11 : Fin 18)) (b:=0) (by decide) (by decide) (by decide) s (by simp [s,factored,prepared,input])
  have e2 : Eval (copy 16 1 17) u1 u2 (7*c.bits.length+7) := by
    simpa [u2,u1,s,factored,prepared,input,c] using
      eval_copy_clean (a:=(16 : Fin 18)) (b:=1) (by decide) (by decide) (by decide) u1 (by simp [u1,s,factored,prepared,input])
  have hf : ∀ j : Fin 18, 2≤j.val → j.val<8 → u2 j=[] := by
    intro j hj hj'
    simp [u2,u1,s,factored,prepared,input,show j≠0 by omega,show j≠1 by omega,
      show j≠10 by omega,show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,
      show j≠14 by omega,show j≠15 by omega,show j≠16 by omega]
  obtain ⟨t3,ht3,h3⟩ := eval_cleanMul u2 hf (width n k)
    (by simpa [u2,u1] using hbl) (by simpa [u2] using hcl)
  have e3 : Eval cleanMul u2 u3 t3 := by simpa [u3,u2,u1] using h3
  have e4 : Eval (copy 0 5 17) u3 u4 (7*(b*c).bits.length+7) := by
    simpa [u4,u3,u2,u1,s,factored,prepared,input] using
      eval_copy_clean (a:=(0 : Fin 18)) (b:=5) (by decide) (by decide) (by decide) u3 (by simp [u3,u2,u1,s,factored,prepared,input])
  have e5 : Eval (copy 10 0 17) u4 u5 (7*a.bits.length+2*(b*c).bits.length+7) := by
    simpa [u5,u4,u3,u2,u1,s,factored,prepared,input,a] using
      eval_copy_clean (a:=(10 : Fin 18)) (b:=0) (by decide) (by decide) (by decide) u4 (by simp [u4,u3,u2,u1,s,factored,prepared,input])
  have hg : gcdScratch (fun j => u5 (arith j)) := by
    change (u5 1=[] ∧ u5 2=[] ∧ u5 3=[] ∧ u5 4=[] ∧ u5 8=[] ∧ u5 9=[]) ∧ u5 6=[] ∧ u5 7=[]
    simp [u5,u4,u3,u2,u1,s,factored,prepared,input]
  obtain ⟨t6,ht6,h6⟩ := eval_cleanQuotient u5 hg (by simp [u5,u4,b,c,Nat.factorial_pos])
    (width n k) (by simpa [u5] using hal) (by simpa [u5,u4] using hpl)
  have e6 : Eval (quotient.rename arith) u5 u6 t6 := by simpa [u6,u5,u4] using h6
  have e7 : Eval (clear 5) u6 u7 (2*(b*c).bits.length+1) := by simpa [u7,u6,u5,u4] using eval_clear (5 : Fin 18) u6
  have e8 : Eval (clear 10) u7 u8 (2*a.bits.length+1) := by simpa [u8,u7,u6,u5,u4,u3,u2,u1,s,factored,a] using eval_clear (10 : Fin 18) u7
  have e9 : Eval (clear 11) u8 u9 (2*b.bits.length+1) := by simpa [u9,u8,u7,u6,u5,u4,u3,u2,u1,s,factored,b] using eval_clear (11 : Fin 18) u8
  have e10 : Eval (clear 12) u9 u10 (2*(n-k)+1) := by simpa [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,s,factored,prepared] using eval_clear (12 : Fin 18) u9
  have e11 := eval_clear (16 : Fin 18) u10
  have heq : update u10 16 []=update (input n k) 0 (n.choose k).bits := by
    funext j; fin_cases j <;>
      simp [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,s,factored,prepared,input,a,b,c,
        Nat.choose_eq_factorial_div_factorial hk,Nat.sub_eq_zero_of_le hk]
  rw [heq] at e11
  have hh := Eval.seq e1 (Eval.seq e2 (Eval.seq e3 (Eval.seq e4 (Eval.seq e5 (Eval.seq e6
    (Eval.seq e7 (Eval.seq e8 (Eval.seq e9 (Eval.seq e10 e11)))))))))
  refine ⟨_,?_,hh⟩
  have hlen : u10 16=c.bits := by simp [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,s,factored,c]
  rw [hlen]
  unfold ratioCost
  omega

end RationalHitting.StackLanguage.Binomial

namespace RationalHitting.StackLanguage.Binomial
open Function

def compute : Program (Fin 18) := .seq allFactors ratio
def discard : Program (Fin 18) := .seq (clear 12) (clear 13)
def choose : Program (Fin 18) := .seq prepare (.branch 13 compute discard discard)
def cost (n k : ℕ) : ℕ := factorCost n 0+factorCost k 0+factorCost (n-k) 0+ratioCost n k+20*(n+k)+100

/-- A single finite program for every binomial coefficient; the inputs are
unary counters, not a factorial oracle. The out-of-range case is tested by the
actual stack guard. -/
theorem eval_choose (n k : ℕ) : ∃ t≤cost n k,
    Eval choose (input n k) (update (input n k) 0 (n.choose k).bits) t := by
  have ep := eval_prepare n k
  by_cases hk : k≤n
  · obtain ⟨t1,ht1,h1⟩ := eval_allFactors n k
    obtain ⟨t2,ht2,h2⟩ := eval_ratio n k hk
    have ec : Eval compute (prepared n k) (update (input n k) 0 (n.choose k).bits) (1+t1+t2) := Eval.seq h1 h2
    have hg : prepared n k 13=[] := by simp [prepared,Nat.sub_eq_zero_of_le hk]
    have hb : Eval (.branch 13 compute discard discard) (prepared n k)
        (update (input n k) 0 (n.choose k).bits) (1+(1+t1+t2)) := Eval.branchNone hg ec
    refine ⟨_,?_,Eval.seq ep hb⟩
    unfold cost;omega
  · have hlt : n<k := Nat.lt_of_not_ge hk
    let u := update (prepared n k) 12 []
    have e1 : Eval (clear 12) (prepared n k) u 1 := by
      simpa [u,prepared,Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)] using eval_clear (12 : Fin 18) (prepared n k)
    have e2 := eval_clear (13 : Fin 18) u
    have hx : update u 13 []=update (input n k) 0 (n.choose k).bits := by
      funext j; fin_cases j <;> simp [u,prepared,input,Nat.choose_eq_zero_of_lt hlt]
    rw [hx] at e2
    have ec : Eval discard (prepared n k) (update (input n k) 0 (n.choose k).bits) (2*(k-n)+3) := by
      convert Eval.seq e1 e2 using 1 <;> simp [discard,u,prepared] ; omega
    have hp : 0<k-n := Nat.sub_pos_of_lt hlt
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    have hg : prepared n k 13=true::List.replicate l true := by simp [prepared,hl,List.replicate_succ]
    have hb : Eval (.branch 13 compute discard discard) (prepared n k)
        (update (input n k) 0 (n.choose k).bits) (1+(2*(k-n)+3)) := Eval.branchTrue hg ec
    refine ⟨_,?_,Eval.seq ep hb⟩
    unfold cost;omega

lemma factorCost_bound (j R : ℕ) (hR : 1≤R) (hj : j≤R) : factorCost j 0≤77000*R^10 := by
  have hj2 : j*(1+j)≤R*(1+R) := Nat.mul_le_mul hj (by omega)
  have hb : 1+j*(1+j)+1≤4*R^2 := by nlinarith
  have hb4 := Nat.pow_le_pow_left hb 4
  have hw := Nat.mul_le_mul hj (Nat.add_le_add_right (Nat.mul_le_mul_left 300 hb4) 1)
  have hm : j*(300*(1+j*(1+j)+1)^4+1)≤76800*R^9+R := by
    calc
      _ ≤ R*(300*((4*R^2)^4)+1) := hw
      _ = _ := by ring
  have hr : 9*j+9*(1+j*(j+1))+30≤100*R^2 := by nlinarith
  have hpow2 : R^2≤R^10 := Nat.pow_le_pow_right hR (by decide)
  have hpow9 : R^9≤R^10 := Nat.pow_le_pow_right hR (by decide)
  have hpow1 : R≤R^10 := by simpa using Nat.pow_le_pow_right hR (show 1≤10 by decide)
  unfold factorCost factorialCost
  nlinarith only [hm,hr,hpow2,hpow9,hpow1]

lemma width_bound (n k R : ℕ) (hR : 1≤R) (hn : n≤R) (hk : k≤R) : width n k≤9*R^2 := by
  have hf (j : ℕ) (hj : j≤R) : 1+j*(j+1)≤3*R^2 := by
    have hh := Nat.mul_le_mul hj (Nat.add_le_add_right hj 1)
    nlinarith
  have h1 := hf n hn
  have h2 := hf k hk
  have h3 := hf (n-k) ((Nat.sub_le ..).trans hn)
  unfold width;omega

lemma cost_bound (n k : ℕ) : cost n k≤3000000*(n+k+1)^10 := by
  let R := n+k+1
  have hR : 1≤R := by dsimp [R];omega
  have hn : n≤R := by dsimp [R];omega
  have hk : k≤R := by dsimp [R];omega
  have hf1 := factorCost_bound n R hR hn
  have hf2 := factorCost_bound k R hR hk
  have hf3 := factorCost_bound (n-k) R hR ((Nat.sub_le ..).trans hn)
  have hw := width_bound n k R hR hn hk
  have hw' : width n k+1≤10*R^2 := by nlinarith
  have h4 : (width n k+1)^4≤10000*R^8 := by
    calc
      _ ≤ (10*R^2)^4 := Nat.pow_le_pow_left hw' 4
      _ = _ := by ring
  have h2 : (width n k+1)^2≤100*R^4 := by
    calc
      _ ≤ (10*R^2)^2 := Nat.pow_le_pow_left hw' 2
      _ = _ := by ring
  have hp8 : R^8≤R^10 := Nat.pow_le_pow_right hR (by decide)
  have hp4 : R^4≤R^10 := Nat.pow_le_pow_right hR (by decide)
  have hp2 : R^2≤R^10 := Nat.pow_le_pow_right hR (by decide)
  have hp1 : R≤R^10 := by simpa using Nat.pow_le_pow_right hR (show 1≤10 by decide)
  have hp0 : 1≤R^10 := Nat.one_le_pow _ _ hR
  have hnk : n+k≤R := by dsimp [R];omega
  change cost n k≤3000000*R^10
  unfold cost ratioCost
  nlinarith only [hf1,hf2,hf3,hw,h4,h2,hp8,hp4,hp2,hp1,hp0,hnk]

/-- The exact binary binomial coefficient with a fixed polynomial bound
in the unary input length. -/

theorem eval_choose_polynomial (n k : ℕ) : ∃ t≤3000000*(n+k+1)^10,
    Eval choose (input n k) (update (input n k) 0 (n.choose k).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_choose n k
  exact ⟨t,ht.trans (cost_bound n k),he⟩

end RationalHitting.StackLanguage.Binomial

end OAI

end

-- OAI/Computability/RationalHitting/DenseRecords.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Self-delimiting word records (distinct from the final output encoding). -/
def codeWord : List Bool → List Bool
  | [] => [true]
  | b::w => false::b::codeWord w

@[simp] theorem codeWord_length (w : List Bool) : (codeWord w).length = 2*w.length+1 := by
  induction w <;> simp_all [codeWord] ; omega

def pairWord (w : List Bool) : List Bool := w.flatMap (fun b => [false,b])
@[simp] lemma pairWord_nil : pairWord [] = [] := rfl
@[simp] lemma pairWord_cons (b : Bool) (w : List Bool) :
    pairWord (b::w) = false::b::pairWord w := rfl
@[simp] lemma pairWord_append (u v : List Bool) : pairWord (u++v) = pairWord u++pairWord v := by
  simp [pairWord]
lemma codeWord_pair (w : List Bool) : codeWord w = pairWord w++[true] := by
  induction w <;> simp_all [codeWord]

def packLoop (a b : Fin 3) : Program (Fin 3) :=
  .loop a (.seq (.transfer a b) (.push b false))

lemma eval_packLoop (a b : Fin 3) (hab : a ≠ b) (s : Store (Fin 3)) :
    Eval (packLoop a b) s (update (update s a []) b (pairWord (s a).reverse++s b))
      (4*(s a).length+1) := by
  generalize he : s a = w
  induction w generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b) = s := by
      funext k; by_cases hka : k=a <;> by_cases hkb : k=b <;> simp_all
    simpa [packLoop,he,hh] using
      (Eval.whileNil (p := Program.seq (.transfer a b) (.push b false)) he)
  | cons x w ih =>
    let u := update (update s a w) b (x::s b)
    let v := update u b (false::x::s b)
    have h1 : Eval (Program.transfer a b) s u 1 := by
      simpa [u,transfer_cons hab s x w he] using Eval.transfer a b s
    have h2 : Eval (Program.push b false) u v 1 := by simpa [u,v] using Eval.push b false u
    have h3 := ih v (by simp [v,u,hab])
    have hh := Eval.whileCons (by simp [he]) (Eval.seq h1 h2) h3
    have heq : update (update v a []) b (pairWord w.reverse++v b) =
        update (update s a []) b (pairWord (x::w).reverse++s b) := by
      funext k; by_cases hka : k=a <;> by_cases hkb : k=b <;>
        simp_all [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [packLoop] ; omega

/-- Consume a binary word, prepending one encoded reversed record. -/
def packRecord : Program (Fin 3) := .seq (.push 1 true) (packLoop 0 1)

lemma eval_packRecord (s : Store (Fin 3)) :
    Eval packRecord s (update (update s 0 []) 1 (codeWord (s 0).reverse++s 1))
      (4*(s 0).length+3) := by
  have h1 := Eval.push (1 : Fin 3) true s
  have h2 := eval_packLoop 0 1 (by decide) (update s 1 (true::s 1))
  have hh := Eval.seq h1 h2
  have heq : update (update (update s 1 (true::s 1)) 0 []) 1
      (pairWord (s 0).reverse++true::s 1) =
      update (update s 0 []) 1 (codeWord (s 0).reverse++s 1) := by
    funext k; by_cases h0 : k=0 <;> by_cases h1 : k=1 <;>
      simp_all [codeWord_pair,List.append_assoc]
  simp only [update_of_ne (by decide : (0 : Fin 3) ≠ 1),update_self,heq] at hh
  convert hh using 1 <;> simp [packRecord] ; omega

def unpackBody : Program (Fin 3) :=
  .branch 0 (.drop 2) (.seq (.drop 0) (.transfer 0 1)) (.seq (.drop 0) (.drop 2))

lemma eval_unpackLoop (w tail : List Bool) (s : Store (Fin 3))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = [true]) :
    Eval (Program.loop 2 unpackBody) s
      (update (update (update s 0 tail) 1 (w.reverse++s 1)) 2 []) (5*w.length+6) := by
  induction w generalizing s with
  | nil =>
    let u := update s 0 tail
    let v := update u 2 []
    have h01 : s 0 = true::tail := by simpa [codeWord] using h0
    have hd0 : Eval (Program.drop 0) s u 1 := by simpa [u,h01] using Eval.drop (0 : Fin 3) s
    have hd2 : Eval (Program.drop 2) u v 1 := by simpa [v,u,h2] using Eval.drop (2 : Fin 3) u
    have hb : Eval unpackBody s v 4 := Eval.branchTrue h01 (Eval.seq hd0 hd2)
    have hnil := Eval.whileNil (p:=unpackBody) (by simp [v] : v 2 = [])
    have hh := Eval.whileCons (by simp [h2]) hb hnil
    have heq : v = update (update (update s 0 tail) 1 (([] : List Bool).reverse++s 1)) 2 [] := by
      funext k; fin_cases k <;> simp [v,u]
    simpa [heq] using hh
  | cons b w ih =>
    let u := update s 0 (b::codeWord w++tail)
    let v := update (update u 0 (codeWord w++tail)) 1 (b::s 1)
    have h01 : s 0 = false::b::codeWord w++tail := by simpa [codeWord] using h0
    have hd : Eval (Program.drop 0) s u 1 := by simpa [u,h01] using Eval.drop (0 : Fin 3) s
    have ht : Eval (Program.transfer 0 1) u v 1 := by
      have ht := Eval.transfer (0 : Fin 3) 1 u
      rw [transfer_cons (by decide : (0 : Fin 3) ≠ 1) u b (codeWord w++tail) (by simp [u])] at ht
      simpa [v,u] using ht
    have hb : Eval unpackBody s v 4 := Eval.branchFalse h01 (Eval.seq hd ht)
    have hi := ih v (by simp [v]) (by simp [v,u,h2])
    have hh := Eval.whileCons (by simp [h2]) hb hi
    have heq : update (update (update v 0 tail) 1 (w.reverse++v 1)) 2 [] =
        update (update (update s 0 tail) 1 ((b::w).reverse++s 1)) 2 [] := by
      funext k; fin_cases k <;> simp [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 ; simp ; omega

/-- Remove one self-delimiting record; produce its reversed binary word. -/
def unpackRecord : Program (Fin 3) := .seq (.push 2 true) (.loop 2 unpackBody)

lemma eval_unpackRecord (w tail : List Bool) (s : Store (Fin 3))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = []) :
    Eval unpackRecord s
      (update (update (update s 0 tail) 1 (w.reverse++s 1)) 2 []) (5*w.length+8) := by
  have h1 := Eval.push (2 : Fin 3) true s
  have h2' := eval_unpackLoop w tail (update s 2 [true]) (by simp [h0]) (by simp)
  have hh := Eval.seq h1 (by simpa [h2] using h2')
  have heq : update (update (update (update s 2 [true]) 0 tail) 1 (w.reverse++s 1)) 2 [] =
      update (update (update s 0 tail) 1 (w.reverse++s 1)) 2 [] := by
    funext k; fin_cases k <;> simp
  simp only [heq] at hh
  convert hh using 1 <;> simp [unpackRecord] ; omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Dense serialized arrays of variable-width binary records. -/
def codeArray (ws : List (List Bool)) : List Bool := ws.flatMap codeWord
@[simp] lemma codeArray_nil : codeArray [] = [] := rfl
@[simp] lemma codeArray_cons (w : List Bool) (ws : List (List Bool)) :
    codeArray (w::ws) = codeWord w++codeArray ws := rfl
@[simp] lemma codeArray_append (u v : List (List Bool)) :
    codeArray (u++v) = codeArray u++codeArray v := by simp [codeArray]

lemma codeArray_nonempty (w : List Bool) (ws : List (List Bool)) : codeArray (w::ws) ≠ [] := by
  have := codeWord_length w
  intro h
  have hl := congrArg List.length h
  simp only [codeArray_cons,List.length_append,List.length_nil] at hl
  omega

def unpackMove : Fin 3 ↪ Fin 4 := ⟨![0,2,3],by decide⟩
def packMove : Fin 3 ↪ Fin 4 := ⟨![2,1,3],by decide⟩
def recordMove : Program (Fin 4) :=
  .seq (unpackRecord.rename unpackMove) (packRecord.rename packMove)

lemma eval_recordMove (w tail : List Bool) (s : Store (Fin 4))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = []) (h3 : s 3 = []) :
    Eval recordMove s (update (update s 0 tail) 1 (codeWord w++s 1)) (9*w.length+12) := by
  have h1 := eval_rename_from unpackMove unpackMove.injective s
    (eval_unpackRecord w tail (fun k => s (unpackMove k)) h0 h3)
  let u := update (update (update s 0 tail) 2 w.reverse) 3 []
  have hu : Eval (unpackRecord.rename unpackMove) s u (5*w.length+8) := by
    simp only [extend_update_store unpackMove unpackMove.injective,
      extend_pull_store unpackMove unpackMove.injective] at h1
    simpa [unpackMove,u,h2] using h1
  have h2' := eval_rename_from packMove packMove.injective u
    (eval_packRecord (fun k => u (packMove k)))
  have hv : Eval (packRecord.rename packMove) u
      (update (update s 0 tail) 1 (codeWord w++s 1)) (4*w.length+3) := by
    simp only [extend_update_store packMove packMove.injective,
      extend_pull_store packMove packMove.injective] at h2'
    have heq : extend packMove
        (update (update (fun k => u (packMove k)) 0 []) 1
          (codeWord (u (packMove 0)).reverse++u (packMove 1))) u =
        update (update s 0 tail) 1 (codeWord w++s 1) := by
      simp only [extend_update_store packMove packMove.injective,
        extend_pull_store packMove packMove.injective]
      funext k; fin_cases k <;> simp [u,packMove,h2,h3]
    -- Frame every register not allocated to the three-register packer.
    have hv' : update (update u (packMove 0) []) (packMove 1)
        (codeWord (u (packMove 0)).reverse++u (packMove 1)) =
        update (update s 0 tail) 1 (codeWord w++s 1) := by
      funext k; fin_cases k <;> simp [u,packMove,h2,h3]
    rw [hv'] at h2'
    simpa [u,packMove] using h2'
  have hh := Eval.seq hu hv
  convert hh using 1 <;> first | rfl | omega

lemma eval_recordMove_rename {K : Type} [DecidableEq K] (f : Fin 4 ↪ K)
    (w tail : List Bool) (s : Store K)
    (h0 : s (f 0) = codeWord w++tail) (h2 : s (f 2) = []) (h3 : s (f 3) = []) :
    Eval (recordMove.rename f) s
      (update (update s (f 0) tail) (f 1) (codeWord w++s (f 1))) (9*w.length+12) := by
  have hh := eval_rename_from f f.injective s
    (eval_recordMove w tail (fun k => s (f k)) h0 h2 h3)
  simpa only [extend_update_store f f.injective,extend_pull_store f f.injective] using hh

def arrayForward : Fin 4 ↪ Fin 8 := ⟨![0,1,2,3],by decide⟩
def arrayBackward : Fin 4 ↪ Fin 8 := ⟨![1,0,2,3],by decide⟩
def scanBody : Program (Fin 8) := .seq (recordMove.rename arrayForward) (.drop 4)
def scan : Program (Fin 8) := .loop 4 scanBody

/-- Number of real finite-stack macrosteps for scanning a given prefix. -/
def scanCost (ws : List (List Bool)) : ℕ :=
  (ws.map (fun w => 9*w.length+15)).sum+1

lemma eval_scan (pre : List (List Bool)) (tail : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeArray pre++tail) (h4 : s 4 = List.replicate pre.length true)
    (h2 : s 2 = []) (h3 : s 3 = []) :
    Eval scan s (update (update (update s 0 tail) 1 (codeArray pre.reverse++s 1)) 4 [])
      (scanCost pre) := by
  induction pre generalizing s with
  | nil =>
    have hs : update (update (update s 0 tail) 1 (codeArray ([] : List (List Bool)).reverse++s 1)) 4 [] = s := by
      funext k; by_cases h0k : k=0 <;> by_cases h1k : k=1 <;> by_cases h4k : k=4 <;>
        simp_all
    simp only [List.reverse_nil,codeArray_nil,List.nil_append] at hs
    simpa [scan,scanCost,h4,hs] using (Eval.whileNil (p:=scanBody) (by simpa using h4))
  | cons w pre ih =>
    let u := update (update s 0 (codeArray pre++tail)) 1 (codeWord w++s 1)
    let v := update u 4 (List.replicate pre.length true)
    have hm : Eval (recordMove.rename arrayForward) s u (9*w.length+12) := by
      simpa [u,arrayForward] using eval_recordMove_rename arrayForward w (codeArray pre++tail) s
        (by simpa [arrayForward,List.append_assoc] using h0) h2 h3
    have hd : Eval (Program.drop 4) u v 1 := by simpa [u,v,h4] using Eval.drop (4 : Fin 8) u
    have hi := ih v (by simp [v,u]) (by simp [v]) (by simp [v,u,h2]) (by simp [v,u,h3])
    have hh := Eval.whileCons (by simp [h4]) (Eval.seq hm hd) hi
    have heq : update (update (update v 0 tail) 1 (codeArray pre.reverse++v 1)) 4 [] =
        update (update (update s 0 tail) 1 (codeArray (w::pre).reverse++s 1)) 4 [] := by
      funext k; by_cases h0k : k=0 <;> by_cases h1k : k=1 <;> by_cases h4k : k=4 <;>
        simp_all [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [scan,scanCost,scanBody] ; omega

lemma scanCost_bound (ws : List (List Bool)) :
    scanCost ws ≤ 15*(codeArray ws).length+1 := by
  induction ws with
  | nil => simp [scanCost]
  | cons w ws ih => simp only [scanCost,List.map_cons,List.sum_cons,codeArray_cons,List.length_append,
      codeWord_length] at *; nlinarith

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

def restore : Program (Fin 8) := .loop 1 (recordMove.rename arrayBackward)
def restoreCost (ws : List (List Bool)) : ℕ :=
  (ws.map (fun w => 9*w.length+13)).sum+1

lemma eval_restore (ws : List (List Bool)) (s : Store (Fin 8))
    (h1 : s 1 = codeArray ws) (h2 : s 2 = []) (h3 : s 3 = []) :
    Eval restore s (update (update s 1 []) 0 (codeArray ws.reverse++s 0)) (restoreCost ws) := by
  induction ws generalizing s with
  | nil =>
    have hs : update (update s 1 []) 0 (s 0) = s := by
      funext k; by_cases h0k : k=0 <;> by_cases h1k : k=1 <;> simp_all
    simpa [restore,restoreCost,h1,hs] using
      (Eval.whileNil (p:=recordMove.rename arrayBackward) (by simpa using h1))
  | cons w ws ih =>
    let u := update (update s 1 (codeArray ws)) 0 (codeWord w++s 0)
    have hm : Eval (recordMove.rename arrayBackward) s u (9*w.length+12) := by
      simpa [u,arrayBackward] using eval_recordMove_rename arrayBackward w (codeArray ws) s h1 h2 h3
    have hi := ih u (by simp [u]) (by simp [u,h2]) (by simp [u,h3])
    have hh := Eval.whileCons (by rw [h1]; exact codeArray_nonempty w ws) hm hi
    have heq : update (update u 1 []) 0 (codeArray ws.reverse++u 0) =
        update (update s 1 []) 0 (codeArray (w::ws).reverse++s 0) := by
      funext k; by_cases h0k : k=0 <;> by_cases h1k : k=1 <;>
        simp_all [u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [restore,restoreCost] ; omega

lemma restoreCost_bound (ws : List (List Bool)) :
    restoreCost ws ≤ 13*(codeArray ws).length+1 := by
  induction ws with
  | nil => simp [restoreCost]
  | cons w ws ih => simp only [restoreCost,List.map_cons,List.sum_cons,codeArray_cons,List.length_append,
      codeWord_length] at *; nlinarith

@[simp] lemma codeArray_reverse_length (ws : List (List Bool)) :
    (codeArray ws.reverse).length = (codeArray ws).length := by
  simp [codeArray,List.length_flatMap]

def peekUnpack : Fin 3 ↪ Fin 8 := ⟨![0,2,3],by decide⟩
def peekPack : Fin 3 ↪ Fin 8 := ⟨![2,0,3],by decide⟩
def peekRecord : Program (Fin 8) :=
  .seq (unpackRecord.rename peekUnpack) (.seq (copy 2 6 7)
    (.seq (packRecord.rename peekPack) (reverse 6 5)))

lemma eval_peekRecord (w tail : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = []) (h3 : s 3 = [])
    (h5 : s 5 = []) (h6 : s 6 = []) (h7 : s 7 = []) :
    Eval peekRecord s (update s 5 w) (18*w.length+22) := by
  let u := update (update (update s 0 tail) 2 w.reverse) 3 []
  let v := update (update u 6 w.reverse) 7 []
  let z := update (update v 2 []) 0 (codeWord w++tail)
  have h1 := eval_rename_from peekUnpack peekUnpack.injective s
    (eval_unpackRecord w tail (fun k => s (peekUnpack k)) h0 h3)
  have hu : Eval (unpackRecord.rename peekUnpack) s u (5*w.length+8) := by
    simp only [extend_update_store peekUnpack peekUnpack.injective,
      extend_pull_store peekUnpack peekUnpack.injective] at h1
    simpa [peekUnpack,u,h2] using h1
  have hv : Eval (copy 2 6 7) u v (7*w.length+7) := by
    simpa [v,u,h6,h7] using eval_copy (a := (2 : Fin 8)) (b := 6) (tmp := 7)
      (by decide) (by decide) (by decide) u
  have h3' := eval_rename_from peekPack peekPack.injective v
    (eval_packRecord (fun k => v (peekPack k)))
  have hz : Eval (packRecord.rename peekPack) v z (4*w.length+3) := by
    simp only [extend_update_store peekPack peekPack.injective,
      extend_pull_store peekPack peekPack.injective] at h3'
    simpa [peekPack,z,v,u] using h3'
  have h4 := eval_reverse (a := (6 : Fin 8)) (b := 5) (by decide) z
  have hfinal : update (update z 6 []) 5 ((z 6).reverse++z 5) = update s 5 w := by
    funext k; fin_cases k <;> simp [z,v,u,h0,h2,h3,h5,h6,h7]
  rw [hfinal] at h4
  have hh := Eval.seq hu (Eval.seq hv (Eval.seq hz h4))
  convert hh using 1 <;> simp [peekRecord,z,v,u] ; omega

/-- Indexed read. Register 4 is a unary index; register 0 is a serialized
array and is restored byte-for-byte. Register 5 receives the exact binary word. -/
def arrayRead : Program (Fin 8) := .seq scan (.seq peekRecord restore)

theorem eval_arrayRead (pre post : List (List Bool)) (w : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeArray (pre++w::post)) (h1 : s 1 = [])
    (h2 : s 2 = []) (h3 : s 3 = []) (h4 : s 4 = List.replicate pre.length true)
    (h5 : s 5 = []) (h6 : s 6 = []) (h7 : s 7 = []) :
    ∃ t ≤ 50*(s 0).length+30,
      Eval arrayRead s (update (update s 4 []) 5 w) t := by
  let tail := codeArray (w::post)
  let u := update (update (update s 0 tail) 1 (codeArray pre.reverse)) 4 []
  let v := update u 5 w
  have hu : Eval scan s u (scanCost pre) := by
    simpa [u,h1] using eval_scan pre tail s (by simpa [tail] using h0) h4 h2 h3
  have hv : Eval peekRecord u v (18*w.length+22) := by
    apply eval_peekRecord w (codeArray post) u <;> simp [u,tail,h2,h3,h5,h6,h7]
  have hz := eval_restore pre.reverse v (by simp [v,u]) (by simp [v,u,h2]) (by simp [v,u,h3])
  have hfinal : update (update v 1 []) 0 (codeArray pre.reverse.reverse++v 0) =
      update (update s 4 []) 5 w := by
    funext k; fin_cases k <;> simp [v,u,tail,h0,h1]
  rw [hfinal] at hz
  have hh := Eval.seq hu (Eval.seq hv hz)
  refine ⟨_,?_,hh⟩
  have hs := scanCost_bound pre
  have hr := restoreCost_bound pre.reverse
  simp only [codeArray_reverse_length] at hr
  rw [h0]
  simp only [codeArray_append,codeArray_cons,List.length_append,codeWord_length]
  omega

end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/SignedBinary.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Replace the front variable-width record, consuming the replacement in 5. -/
def replaceRecord : Program (Fin 8) :=
  .seq (unpackRecord.rename peekUnpack) (.seq (clear 2)
    (.seq (reverse 5 2) (packRecord.rename peekPack)))

lemma eval_replaceRecord (old new tail : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeWord old++tail) (h2 : s 2 = []) (h3 : s 3 = [])
    (h5 : s 5 = new) :
    Eval replaceRecord s (update (update s 0 (codeWord new++tail)) 5 [])
      (7*old.length+6*new.length+16) := by
  let u := update (update (update s 0 tail) 2 old.reverse) 3 []
  let v := update u 2 []
  let z := update (update v 5 []) 2 new.reverse
  have h1 := eval_rename_from peekUnpack peekUnpack.injective s
    (eval_unpackRecord old tail (fun k => s (peekUnpack k)) h0 h3)
  have hu : Eval (unpackRecord.rename peekUnpack) s u (5*old.length+8) := by
    simp only [extend_update_store peekUnpack peekUnpack.injective,
      extend_pull_store peekUnpack peekUnpack.injective] at h1
    simpa [peekUnpack,u,h2] using h1
  have hv : Eval (clear 2) u v (2*old.length+1) := by
    simpa [u,v] using eval_clear (2 : Fin 8) u
  have hz : Eval (reverse 5 2) v z (2*new.length+1) := by
    simpa [v,u,z,h5] using eval_reverse (a := (5 : Fin 8)) (b := 2) (by decide) v
  have h4 := eval_rename_from peekPack peekPack.injective z
    (eval_packRecord (fun k => z (peekPack k)))
  simp only [extend_update_store peekPack peekPack.injective,
    extend_pull_store peekPack peekPack.injective] at h4
  have heq : update (update z (peekPack 0) []) (peekPack 1)
      (codeWord (z (peekPack 0)).reverse++z (peekPack 1)) =
      update (update s 0 (codeWord new++tail)) 5 [] := by
    funext k; fin_cases k <;> simp [z,v,u,peekPack,h2,h3]
  rw [heq] at h4
  have hh := Eval.seq hu (Eval.seq hv (Eval.seq hz h4))
  convert hh using 1 <;> simp [replaceRecord,z,v,u,peekPack] ; omega

/-- Indexed overwrite with no fixed cell width or numerical oracle. -/
def arrayWrite : Program (Fin 8) := .seq scan (.seq replaceRecord restore)

theorem eval_arrayWrite (pre post : List (List Bool)) (old new : List Bool) (s : Store (Fin 8))
    (h0 : s 0 = codeArray (pre++old::post)) (h1 : s 1 = [])
    (h2 : s 2 = []) (h3 : s 3 = []) (h4 : s 4 = List.replicate pre.length true)
    (h5 : s 5 = new) :
    ∃ t ≤ 40*(s 0).length+6*new.length+30,
      Eval arrayWrite s (update (update (update s 0 (codeArray (pre++new::post))) 4 []) 5 []) t := by
  let tail := codeArray (old::post)
  let u := update (update (update s 0 tail) 1 (codeArray pre.reverse)) 4 []
  let v := update (update u 0 (codeWord new++codeArray post)) 5 []
  have hu : Eval scan s u (scanCost pre) := by
    simpa [u,h1] using eval_scan pre tail s (by simpa [tail] using h0) h4 h2 h3
  have hv : Eval replaceRecord u v (7*old.length+6*new.length+16) := by
    apply eval_replaceRecord old new (codeArray post) u <;> simp [u,tail,h2,h3,h5]
  have hz := eval_restore pre.reverse v (by simp [v,u]) (by simp [v,u,h2]) (by simp [v,u,h3])
  have hfinal : update (update v 1 []) 0 (codeArray pre.reverse.reverse++v 0) =
      update (update (update s 0 (codeArray (pre++new::post))) 4 []) 5 [] := by
    funext k; fin_cases k <;> simp [v,u,h1]
  rw [hfinal] at hz
  have hh := Eval.seq hu (Eval.seq hv hz)
  refine ⟨_,?_,hh⟩
  have hs := scanCost_bound pre
  have hr := restoreCost_bound pre.reverse
  simp only [codeArray_reverse_length] at hr
  rw [h0]
  simp only [codeArray_append,codeArray_cons,List.length_append,codeWord_length]
  omega

end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

/-- Repeated multiplication, preserving the binary base in register 8 and
consuming a unary exponent in register 9. Used in the Taylor input matrices. -/
def powerBody : Program (Fin 10) :=
  .seq (copy 8 1 7) (.seq (multiplyClean.rename factorMul) (.drop 9))

def powerLoop : Program (Fin 10) := .loop 9 powerBody

lemma eval_powerBody (s : Store (Fin 10)) (hf : factorialScratch s)
    (B : ℕ) (h0 : (s 0).length≤B) (h8 : (s 8).length≤B) :
    ∃ t≤250*(B+1)^4, Eval powerBody s
      (update (update s 0 (wordValue (s 0)*wordValue (s 8)).bits) 9 (s 9).tail) t := by
  let u := update s 1 (s 8)
  let v := update s 0 (wordValue (s 0)*wordValue (s 8)).bits
  have h1 : Eval (copy 8 1 7) s u (7*(s 8).length+7) := by
    have hh := eval_copy (a:=(8 : Fin 10)) (b:=1) (tmp:=7) (by decide) (by decide) (by decide) s
    have he : update (update s 1 (s 8)) 7 []=u := by
      funext k; fin_cases k <;> simp [u,hf 7 (by decide) (by decide)]
    rw [he] at hh
    simpa [hf 1 (by decide) (by decide),hf 7 (by decide) (by decide)] using hh
  obtain ⟨t,ht,hh⟩ := eval_factorMul u (by
    intro k hk hk'; have h := hf k (by omega) hk'; simp [u,show k≠1 by omega,h])
    B (by simpa [u] using h0) (by simpa [u] using h8)
  have he : update (update u 0 (wordValue (u 0)*wordValue (u 1)).bits) 1 []=v := by
    funext k; fin_cases k <;> simp [v,u,hf 1 (by decide) (by decide)]
  rw [he] at hh
  have hd : Eval (Program.drop 9) v (update v 9 (s 9).tail) 1 := by
    simpa [v] using Eval.drop (9 : Fin 10) v
  refine ⟨_,?_,Eval.seq h1 (Eval.seq hh hd)⟩
  nlinarith only [ht,h8,Nat.zero_le (B^2),Nat.zero_le (B^3)]

lemma eval_powerLoop (n B : ℕ) (s : Store (Fin 10))
    (hf : factorialScratch s) (hcan : (wordValue (s 0)).bits=s 0)
    (hn : (s 9).length=n) (hp : (s 0).length+n*(s 8).length≤B)
    (hb : (s 8).length≤B) :
    ∃ t≤n*(250*(B+1)^4+1)+1, Eval powerLoop s
      (update (update s 0 (wordValue (s 0)*wordValue (s 8)^n).bits) 9 []) t := by
  induction n generalizing s with
  | zero =>
    have hz : s 9=[] := List.length_eq_zero_iff.mp hn
    have hh : update (update s 0 (wordValue (s 0)*wordValue (s 8)^0).bits) 9 []=s := by
      simp [hcan,←hz]
    rw [hh]
    exact ⟨1,by simp,Eval.whileNil hz⟩
  | succ n ih =>
    let u := update (update s 0 (wordValue (s 0)*wordValue (s 8)).bits) 9 (s 9).tail
    obtain ⟨t,ht,he⟩ := eval_powerBody s hf B (by omega) hb
    have hu : factorialScratch u := by
      intro k hk hk'; simpa [u,show k≠0 by omega,show k≠9 by omega] using hf k hk hk'
    have hc : (wordValue (u 0)).bits=u 0 := by simp [u]
    have hn' : (u 9).length=n := by simp [u,List.length_tail,hn]
    have hlen : (u 0).length≤(s 0).length+(s 8).length := by simpa [u] using product_bits_length (s 0) (s 8)
    have hp' : (u 0).length+n*(u 8).length≤B := by
      have h8eq : u 8=s 8 := by simp [u]
      rw [h8eq]
      nlinarith only [hlen,hp]
    obtain ⟨w,hw,he'⟩ := ih u hu hc hn' hp' (by simpa [u] using hb)
    have hx : update (update u 0 (wordValue (u 0)*wordValue (u 8)^n).bits) 9 []=
        update (update s 0 (wordValue (s 0)*wordValue (s 8)^(n+1)).bits) 9 [] := by
      funext k; by_cases hk0 : k=0 <;> by_cases hk9 : k=9 <;>
        simp_all [u,pow_succ,Nat.mul_assoc,Nat.mul_comm]
    rw [hx] at he'
    have hne : s 9≠[] := by intro h; simp [h] at hn
    exact ⟨1+t+w,by nlinarith,Eval.whileCons hne he he'⟩

def powerCore : Program (Fin 10) := .seq (.push 0 true) powerLoop

/-- A fixed finite power subroutine. Its exponent is unary and its output is
canonical binary. No exponentiation instruction is supplied by the machine. -/
theorem eval_powerCore (s : Store (Fin 10)) (hf : factorialScratch s) (h0 : s 0=[])
    (n : ℕ) (hn : (s 9).length=n) :
    ∃ t≤n*(250*(2+(n+1)*(s 8).length)^4+1)+3,
      Eval powerCore s (update (update s 0 (wordValue (s 8)^n).bits) 9 []) t := by
  let u := update s 0 [true]
  have hu : factorialScratch u := by
    intro k hk hk'; simpa [u,show k≠0 by omega] using hf k hk hk'
  obtain ⟨t,ht,he⟩ := eval_powerLoop n (1+(n+1)*(s 8).length) u hu
    (by simp [u,wordValue]) (by simpa [u] using hn)
    (by simp [u];nlinarith) (by simp [u];nlinarith)
  have hh : Eval (Program.push 0 true) s u 1 := by simpa [u,h0] using Eval.push (0 : Fin 10) true s
  have hx : update (update u 0 (wordValue (u 0)*wordValue (u 8)^n).bits) 9 []=
      update (update s 0 (wordValue (s 8)^n).bits) 9 [] := by simp [u,wordValue]
  rw [hx] at he
  refine ⟨1+1+t,?_,Eval.seq hh he⟩
  have heq : 1+(n+1)*(s 8).length+1=2+(n+1)*(s 8).length := by omega
  rw [heq] at ht
  omega

end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma wordValue_complement (w : List Bool) :
    wordValue (w.map Bool.not)+wordValue w+1=2^w.length := by
  induction w with
  | nil => simp [wordValue]
  | cons b w ih => cases b <;> simp [wordValue,pow_succ] at * <;> omega

def flipReverse (a b : K) : Program K :=
  .loop a (readBit a (fun x => .seq (.drop a) (.push b (!x))))

lemma eval_flipReverse {a b : K} (hab : a≠b) (s : Store K) :
    Eval (flipReverse a b) s
      (update (update s a []) b (((s a).map Bool.not).reverse ++ s b))
      (5*(s a).length+1) := by
  generalize he : s a=w
  induction w generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b)=s := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all
    simpa [flipReverse,he,hh] using (Eval.whileNil (p:=readBit a (fun x => .seq (.drop a) (.push b (!x)))) he)
  | cons x w ih =>
    let u := update s a w
    let v := update u b ((!x)::s b)
    have h1 : Eval (Program.drop a) s u 1 := by simpa [u,he] using Eval.drop a s
    have h2 : Eval (Program.push b (!x)) u v 1 := by simpa [v,u,Ne.symm hab] using Eval.push b (!x) u
    have hr : Eval (readBit a (fun y => Program.seq (.drop a) (.push b (!y)))) s v 4 := by
      apply eval_readBit a _ s v 3
      simpa [he] using Eval.seq h1 h2
    have h3 := ih v (by simp [v,u,hab])
    have hh := Eval.whileCons (by simp [he]) hr h3
    have heq : update (update v a []) b ((w.map Bool.not).reverse++v b)=
        update (update s a []) b (((x::w).map Bool.not).reverse++s b) := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;>
        simp_all [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [flipReverse] ; omega

def flipWord (a b : K) : Program K := .seq (flipReverse a b) (reverse b a)

lemma eval_flipWord {a b : K} (hab : a≠b) (s : Store K) (hb : s b=[]) :
    Eval (flipWord a b) s (update s a ((s a).map Bool.not)) (7*(s a).length+3) := by
  let u := update (update s a []) b ((s a).map Bool.not).reverse
  have e1 : Eval (flipReverse a b) s u (5*(s a).length+1) := by
    simpa [u,hb] using eval_flipReverse hab s
  have e2 := eval_reverse (a:=b) (b:=a) (Ne.symm hab) u
  have heq : update (update u b []) a ((u b).reverse++u a)=update s a ((s a).map Bool.not) := by
    funext k; by_cases ha : k=a <;> by_cases hc : k=b <;> simp_all [u]
  rw [heq] at e2
  have hh := Eval.seq e1 e2
  convert hh using 1 <;> simp [flipWord,u] ; omega

def absoluteWord (a b : List Bool) : List Bool :=
  let r := subtractWord a b false
  if r.2 then incrementWord (r.1.map Bool.not) else r.1

lemma absoluteWord_length (a b : List Bool) :
    (absoluteWord a b).length≤ max a.length b.length+1 := by
  dsimp only [absoluteWord]
  split
  · exact (incrementWord_length _).trans (by simp [subtractWord_length])
  · rw [subtractWord_length]; omega

lemma absoluteWord_value (a b : List Bool) :
    wordValue (absoluteWord a b)=((wordValue a : ℤ)-(wordValue b : ℤ)).natAbs := by
  have hv := subtractWord_value a b false
  have hc := wordValue_complement (subtractWord a b false).1
  rw [subtractWord_length] at hc
  by_cases hlt : wordValue a<wordValue b
  · have hr := (subtractWord_borrow a b).mpr hlt
    simp only [absoluteWord,hr,ite_true,incrementWord_value]
    simp [hr,bitNat] at hv
    rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
    omega
  · obtain ⟨hr,he⟩ := subtractWord_nonnegative (by omega : wordValue b≤wordValue a)
    simp [absoluteWord,hr,he,Int.natAbs_natCast_sub_natCast_of_ge (by omega : wordValue b≤wordValue a)]

/-- Convert the modular subtraction result to an absolute magnitude according
to its genuinely computed borrow bit. -/
def absolutize : Program (Fin 5) :=
  .seq (.branch 3 .skip .skip (.seq (flipWord 0 1) (increment 0 1 2))) (normalize 0 1 2)

lemma eval_absolutize (s : Store (Fin 5)) (c : Bool) (h3 : s 3=[c]) (h1 : s 1=[]) (h2 : s 2=[]) :
    ∃ t ≤ 30*(s 0).length+52, Eval absolutize s
      (update s 0 (wordValue (if c then incrementWord ((s 0).map Bool.not) else s 0)).bits) t := by
  let w := if c then incrementWord ((s 0).map Bool.not) else s 0
  have hw : w.length≤(s 0).length+1 := by
    cases c <;> simp only [w,Bool.false_eq_true,ite_true,ite_false]
    · omega
    · simpa using incrementWord_length ((s 0).map Bool.not)
  have hpre : ∃ t ≤ 14*(s 0).length+23,
      Eval (Program.branch (3 : Fin 5) .skip .skip (.seq (flipWord 0 1) (increment 0 1 2)))
        s (update s 0 w) t := by
    cases c with
    | false => exact ⟨2,by omega,by simpa [w] using Eval.branchFalse h3 (Eval.skip s)⟩
    | true =>
      let u := update s 0 ((s 0).map Bool.not)
      have e1 := eval_flipWord (a:=0) (b:=1) (by decide) s h1
      obtain ⟨t,ht,e2⟩ := eval_increment (a:=0) (tmp:=1) (flag:=2)
        (by decide) (by decide) (by decide) u
      have hh := Eval.branchTrue (p:=.skip) (q:=.skip) h3 (Eval.seq e1 e2)
      have heq : update (update (update u 0 (incrementWord (u 0))) 1 []) 2 []=update s 0 w := by
        funext k; fin_cases k <;> simp [u,w,h1,h2]
      rw [heq] at hh
      refine ⟨_,?_,hh⟩
      simp [u,h1,h2] at ht
      omega
  obtain ⟨t,ht,e1⟩ := hpre
  let v := update s 0 w
  obtain ⟨u,hu,e2⟩ := eval_normalize (a:=0) (tmp:=1) (flag:=2)
    (by decide) (by decide) (by decide) v
  have heq : update (update (update v 0 (normalizeWord (v 0))) 1 []) 2 []=
      update s 0 (wordValue w).bits := by
    funext k; fin_cases k <;> simp [v,h1,h2,normalizeWord_eq_bits]
  rw [heq] at e2
  refine ⟨1+t+u,?_,Eval.seq e1 e2⟩
  simp [v,h1,h2] at hu
  omega

/-- Signed difference of arbitrary naturals, in canonical signed magnitude. -/
def signedDifference : Program (Fin 5) := .seq subtract absolutize

lemma eval_signedDifference (s : Store (Fin 5)) (h2 : s 2=[]) (h3 : s 3=[]) (h4 : s 4=[]) :
    ∃ t ≤ 100*((s 0).length+(s 1).length+1), Eval signedDifference s
      (update (update (update s 0 (((wordValue (s 0):ℤ)-(wordValue (s 1):ℤ)).natAbs).bits) 1 [])
        3 [decide (wordValue (s 0)<wordValue (s 1))]) t := by
  obtain ⟨t,ht,e1⟩ := eval_subtract s
  let r := subtractWord (s 0) (s 1) false
  let v := update (update s 0 r.1) 1 []
  let u := update v 3 [r.2]
  have ev1 : Eval subtract s u t := by
    have he : update (update (update (update (update s 0 r.1) 1 []) 2 []) 3 [r.2]) 4 []=u := by
      funext k; fin_cases k <;> simp [u,v,h2,h4]
    change Eval subtract s (update (update (update (update (update s 0 r.1) 1 []) 2 []) 3 [r.2]) 4 []) t at e1
    simpa only [he] using e1
  obtain ⟨u',hu,e2⟩ := eval_absolutize u r.2 (by simp [u])
    (by simp [u,v]) (by simp [u,v,h2])
  have hh := Eval.seq ev1 e2
  have hr : r.2=decide (wordValue (s 0)<wordValue (s 1)) := by
    have he := subtractWord_borrow (s 0) (s 1)
    cases hc : r.2 <;> simp_all [r]
  have heq : update u 0 (wordValue (if r.2 then incrementWord ((u 0).map Bool.not) else u 0)).bits=
      update (update (update s 0 (((wordValue (s 0):ℤ)-(wordValue (s 1):ℤ)).natAbs).bits) 1 [])
        3 [decide (wordValue (s 0)<wordValue (s 1))] := by
    have hv : wordValue (if r.2 then incrementWord ((u 0).map Bool.not) else u 0)=
        ((wordValue (s 0):ℤ)-(wordValue (s 1):ℤ)).natAbs := by
      simpa [u,v,absoluteWord,r] using absoluteWord_value (s 0) (s 1)
    rw [hv]
    funext k; fin_cases k <;> simp [u,v,hr]
  rw [heq] at hh
  refine ⟨1+t+u',?_,hh⟩
  simp [u,v,r,subtractWord_length] at hu
  simp [h2,h3,h4] at ht
  omega

end RationalHitting.StackLanguage

end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.RationalHitting.SignedBinary

-- OAI/Computability/RationalHitting/RationalBinary.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

lemma eval_copy9 (s : Store (Fin 12)) (a b : Fin 12)
    (hab : a≠b) (ha : a≠9) (hb : b≠9) (h9 : s 9=[]) :
    Eval (copy a b 9) s (update s b (s a)) (7*(s a).length+2*(s b).length+7) := by
  have hh := eval_copy hab ha hb s
  have he : update (update s b (s a)) 9 []=update s b (s a) := by
    funext k; by_cases hk : k=9 <;> simp_all [Ne.symm hb]
  rw [he] at hh
  simpa [h9] using hh

/-- Euclid followed by two binary divisions, destructively producing the
coprime numerator and positive denominator magnitudes. -/
def fractionReduce : Program (Fin 12) :=
  .seq (copy 0 10 9) (.seq (copy 5 11 9) (.seq (gcdLoop.rename fractionArith)
    (.seq (copy 0 5 9) (.seq (copy 10 0 9) (.seq (quotient.rename fractionArith)
    (.seq (copy 0 10 9) (.seq (copy 11 0 9) (.seq (quotient.rename fractionArith)
    (.seq (copy 0 5 9) (.seq (copy 10 0 9) (.seq (clear 10) (clear 11))))))))))))

lemma eval_fractionReduce (s : Store (Fin 12)) (hs : fractionScratch s)
    (h10 : s 10=[]) (h11 : s 11=[])
    (hcan0 : (wordValue (s 0)).bits=s 0) (hcan5 : (wordValue (s 5)).bits=s 5)
    (hb : 0<wordValue (s 5)) (B : ℕ) (h0 : (s 0).length≤B) (h5 : (s 5).length≤B) :
    ∃ t ≤ 3000*(B+1)^3,
      Eval fractionReduce s
        (update (update s 0 (wordValue (s 0)/Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits)
          5 (wordValue (s 5)/Nat.gcd (wordValue (s 0)) (wordValue (s 5))).bits) t := by
  let A := wordValue (s 0)
  let D := wordValue (s 5)
  let g := Nat.gcd A D
  have hg : 0<g := Nat.gcd_pos_of_pos_right A hb
  have h9 : s 9=[] := hs 9 (by decide) (by decide)
  have hgl : g.bits.length≤B := by
    apply le_trans _ h5
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.le_of_dvd hb (Nat.gcd_dvd_right A D)).trans_lt (wordValue_lt _)
  have hAl : (A/g).bits.length≤B := by
    apply le_trans _ h0; rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt (wordValue_lt _)
  have hDl : (D/g).bits.length≤B := by
    apply le_trans _ h5; rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt (wordValue_lt _)
  let u1 := update s 10 (s 0)
  let u2 := update u1 11 (s 5)
  let u3 := update (update u2 0 g.bits) 5 []
  let u4 := update u3 5 g.bits
  let u5 := update u4 0 (s 0)
  let u6 := update u5 0 (A/g).bits
  let u7 := update u6 10 (A/g).bits
  let u8 := update u7 0 (s 5)
  let u9 := update u8 0 (D/g).bits
  let u10 := update u9 5 (D/g).bits
  let u11 := update u10 0 (A/g).bits
  let u12 := update u11 10 []
  have e1 : Eval (copy 0 10 9) s u1 (7*(s 0).length+7) := by
    simpa [u1,h10] using eval_copy9 s 0 10 (by decide) (by decide) (by decide) h9
  have e2 : Eval (copy 5 11 9) u1 u2 (7*(s 5).length+7) := by
    simpa [u2,u1,h11] using eval_copy9 u1 5 11 (by decide) (by decide) (by decide) (by simp [u1,h9])
  have hs2 : fractionScratch u2 :=
    fractionScratch_update _ (fractionScratch_update _ hs 10 (by simp) _) 11 (by simp) _
  obtain ⟨t3,ht3,e3⟩ := eval_fractionGcd u2 hs2 (by simpa [u2,u1] using hcan0)
    (by simpa [u2,u1] using hcan5) B (by simpa [u2,u1] using h0) (by simpa [u2,u1] using h5)
  change Eval (gcdLoop.rename fractionArith) u2 u3 t3 at e3
  have e4 : Eval (copy 0 5 9) u3 u4 (7*g.bits.length+7) := by
    simpa [u4,u3,u2,u1] using eval_copy9 u3 0 5 (by decide) (by decide) (by decide) (by simp [u3,u2,u1,h9])
  have e5 : Eval (copy 10 0 9) u4 u5 (7*(s 0).length+2*g.bits.length+7) := by
    simpa [u5,u4,u3,u2,u1] using eval_copy9 u4 10 0 (by decide) (by decide) (by decide)
      (by simp [u4,u3,u2,u1,h9])
  have hs5 : fractionScratch u5 := by
    apply fractionScratch_update _ (fractionScratch_update _
      (fractionScratch_update _ (fractionScratch_update _ hs2 0 (by simp) _) 5 (by simp) _)
      5 (by simp) _) 0 (by simp)
  obtain ⟨t6,ht6,e6⟩ := eval_fractionQuotient u5 hs5 (by simpa [u5,u4] using hg) B
    (by simpa [u5] using h0) (by simpa [u5,u4] using hgl)
  have ev6 : Eval (quotient.rename fractionArith) u5 u6 t6 := by
    simpa [u6,u5,u4,A] using e6
  have e7 : Eval (copy 0 10 9) u6 u7 (7*(A/g).bits.length+2*(s 0).length+7) := by
    simpa [u7,u6,u5,u4,u3,u2,u1] using eval_copy9 u6 0 10 (by decide) (by decide) (by decide)
      (by simp [u6,u5,u4,u3,u2,u1,h9])
  have e8 : Eval (copy 11 0 9) u7 u8 (7*(s 5).length+2*(A/g).bits.length+7) := by
    simpa [u8,u7,u6,u5,u4,u3,u2,u1] using eval_copy9 u7 11 0 (by decide) (by decide) (by decide)
      (by simp [u7,u6,u5,u4,u3,u2,u1,h9])
  have hs8 : fractionScratch u8 :=
    fractionScratch_update _ (fractionScratch_update _ (fractionScratch_update _ hs5
      0 (by simp) _) 10 (by simp) _) 0 (by simp) _
  obtain ⟨t9,ht9,e9⟩ := eval_fractionQuotient u8 hs8 (by simpa [u8,u7,u6,u5,u4] using hg) B
    (by simpa [u8] using h5) (by simpa [u8,u7,u6,u5,u4] using hgl)
  have ev9 : Eval (quotient.rename fractionArith) u8 u9 t9 := by
    simpa [u9,u8,u7,u6,u5,u4,D] using e9
  have e10 : Eval (copy 0 5 9) u9 u10 (7*(D/g).bits.length+2*g.bits.length+7) := by
    simpa [u10,u9,u8,u7,u6,u5,u4] using eval_copy9 u9 0 5 (by decide) (by decide) (by decide)
      (by simp [u9,u8,u7,u6,u5,u4,u3,u2,u1,h9])
  have e11 : Eval (copy 10 0 9) u10 u11 (7*(A/g).bits.length+2*(D/g).bits.length+7) := by
    simpa [u11,u10,u9,u8,u7] using eval_copy9 u10 10 0 (by decide) (by decide) (by decide)
      (by simp [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,h9])
  have e12 : Eval (clear 10) u11 u12 (2*(A/g).bits.length+1) := by
    simpa [u12,u11,u10,u9,u8,u7] using eval_clear (10 : Fin 12) u11
  have e13 := eval_clear (11 : Fin 12) u12
  have heq : update u12 11 [] = update (update s 0 (A/g).bits) 5 (D/g).bits := by
    funext k; fin_cases k <;> simp [u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,h10,h11]
  rw [heq] at e13
  have hh := Eval.seq e1 (Eval.seq e2 (Eval.seq e3 (Eval.seq e4 (Eval.seq e5 (Eval.seq ev6
    (Eval.seq e7 (Eval.seq e8 (Eval.seq ev9 (Eval.seq e10 (Eval.seq e11 (Eval.seq e12 e13)))))))))))
  refine ⟨_,?_,hh⟩
  simp only [show u12 11=s 5 by simp [u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1]]
  nlinarith [Nat.zero_le (B^3)]

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

/-- Consume a word, emitting its unary length, independently of its bits. -/
def unaryLength (a b : K) : Program K := .loop a (.seq (.drop a) (.push b true))

lemma eval_unaryLength {a b : K} (hab : a≠b) (s : Store K) :
    Eval (unaryLength a b) s
      (update (update s a []) b (List.replicate (s a).length true ++ s b))
      (4*(s a).length+1) := by
  generalize he : s a=w
  induction w generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b)=s := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all
    simpa [unaryLength,he,hh] using (Eval.whileNil (p:=Program.seq (.drop a) (.push b true)) he)
  | cons x w ih =>
    let u := update s a w
    let v := update u b (true::s b)
    have e1 : Eval (Program.drop a) s u 1 := by simpa [u,he] using Eval.drop a s
    have e2 : Eval (Program.push b true) u v 1 := by simpa [v,u,Ne.symm hab] using Eval.push b true u
    have e3 := ih v (by simp [v,u,hab])
    have hh := Eval.whileCons (by simp [he]) (Eval.seq e1 e2) e3
    have heq : update (update v a []) b (List.replicate w.length true ++ v b) =
        update (update s a []) b (List.replicate (x::w).length true ++ s b) := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;>
        simp_all [v,u,List.replicate_add,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [unaryLength] ; omega

/-- Canonical output's self-delimiting natural-number encoding, applied to
an already canonical little-endian binary word. -/
def encodedWord (w : List Bool) : List Bool :=
  List.replicate w.length true ++ [false] ++ w

def encodeWord : Program (Fin 4) :=
  .seq (duplicateReverse 0 2 3) (.seq (reverse 2 1)
    (.seq (.push 1 false) (unaryLength 3 1)))

lemma eval_encodeWord (s : Store (Fin 4)) (h2 : s 2=[]) (h3 : s 3=[]) :
    Eval encodeWord s (update (update s 0 []) 1 (encodedWord (s 0)++s 1))
      (11*(s 0).length+7) := by
  let u := update (update (update s 0 []) 2 (s 0).reverse) 3 (s 0).reverse
  let v := update (update u 2 []) 1 (s 0++s 1)
  let z := update v 1 (false::s 0++s 1)
  have e1 : Eval (duplicateReverse 0 2 3) s u (5*(s 0).length+1) := by
    simpa [u,h2,h3] using eval_duplicateReverse (a:=0) (b:=2) (c:=3)
      (by decide) (by decide) (by decide) s
  have e2 : Eval (reverse 2 1) u v (2*(s 0).length+1) := by
    simpa [v,u] using eval_reverse (a:=2) (b:=1) (by decide) u
  have e3 : Eval (Program.push 1 false) v z 1 := by
    simpa [z,v,u] using Eval.push (1 : Fin 4) false v
  have e4 := eval_unaryLength (a:=3) (b:=1) (by decide) z
  have hh := Eval.seq e1 (Eval.seq e2 (Eval.seq e3 e4))
  have heq : update (update z 3 []) 1 (List.replicate (z 3).length true ++ z 1) =
      update (update s 0 []) 1 (encodedWord (s 0)++s 1) := by
    funext k; fin_cases k <;> simp [z,v,u,h2,h3,encodedWord,List.append_assoc]
  rw [heq] at hh
  convert hh using 1 <;> simp [encodeWord,z,v,u] ; omega

lemma digits_bool_bits (a : ℕ) :
    (Nat.digits 2 a).map (fun b => b != 0)=a.bits := by
  rw [Nat.digits_two_eq_bits,List.map_map]
  convert List.map_id a.bits using 1
  congr 1
  funext b; cases b <;> rfl

end RationalHitting.StackLanguage

namespace RationalHitting.RationalCanonical

lemma divInt_num_abs (a b : ℤ) (hb : b≠0) :
    (Rat.divInt a b).num.natAbs = a.natAbs/Nat.gcd a.natAbs b.natAbs := by
  rw [Rat.num_divInt,Int.natAbs_ediv_of_dvd (dvd_mul_of_dvd_right (Int.gcd_dvd_right b a) b.sign),
    Int.natAbs_mul,Int.natAbs_sign_of_ne_zero hb,Int.natAbs_natCast,one_mul]
  simp only [Int.gcd, Nat.gcd_comm]

lemma divInt_den (a b : ℤ) (hb : b≠0) :
    (Rat.divInt a b).den = b.natAbs/Nat.gcd a.natAbs b.natAbs := by
  simp [Rat.den_divInt,hb,Int.gcd,Nat.gcd_comm]

/-- The sign used by the canonical binary rational encoder. -/
lemma divInt_sign (a b : ℤ) (hb : b≠0) :
    decide ((Rat.divInt a b).num<0) =
      if a=0 then false else (decide (a<0) ^^ decide (b<0)) := by
  have hs : (Rat.divInt a b).num<0 ↔ (a:ℚ)/(b:ℚ)<0 := by
    rw [←Rat.num_neg, Rat.divInt_eq_div]
  simp only [hs]
  by_cases ha : a=0
  · simp [ha]
  · rw [ite_eq_right ha]
    rcases lt_or_gt_of_ne ha with hna|hpa <;> rcases lt_or_gt_of_ne hb with hnb|hpb
    · have hp : (0:ℚ)<(a:ℚ)/(b:ℚ) := div_pos_of_neg_of_neg (by exact_mod_cast hna) (by exact_mod_cast hnb)
      simp [hna,hnb,not_lt_of_ge hp.le]
    · have hn : (a:ℚ)/(b:ℚ)<0 := div_neg_of_neg_of_pos (by exact_mod_cast hna) (by exact_mod_cast hpb)
      simp [hna,not_lt_of_gt hpb,hn]
    · have hn : (a:ℚ)/(b:ℚ)<0 := div_neg_of_pos_of_neg (by exact_mod_cast hpa) (by exact_mod_cast hnb)
      simp [not_lt_of_gt hpa,hnb,hn]
    · have hp : (0:ℚ)<(a:ℚ)/(b:ℚ) := div_pos (by exact_mod_cast hpa) (by exact_mod_cast hpb)
      simp [not_lt_of_gt hpa,not_lt_of_gt hpb,not_lt_of_ge hp.le]

end RationalHitting.RationalCanonical

namespace RationalHitting
namespace StackLanguage
open Function

lemma encodedWord_bits (a : ℕ) : encodedWord a.bits=encodeNat a := by
  simp [encodeNat,digits_bool_bits,encodedWord]

lemma eval_encodeWord_rename {K : Type} [DecidableEq K] (f : Fin 4 → K)
    (hf : Injective f) (s : Store K) (h2 : s (f 2)=[]) (h3 : s (f 3)=[]) :
    Eval (encodeWord.rename f) s
      (update (update s (f 0) []) (f 1) (encodedWord (s (f 0))++s (f 1)))
      (11*(s (f 0)).length+7) := by
  have h := eval_rename_from f hf s (eval_encodeWord (fun k => s (f k)) h2 h3)
  simpa only [extend_update_store f hf,extend_pull_store f hf] using h

lemma eval_fractionReduce_rename {K : Type} [DecidableEq K] (f : Fin 12 → K)
    (hf : Injective f) (s : Store K) (hs : fractionScratch (fun k => s (f k)))
    (h10 : s (f 10)=[]) (h11 : s (f 11)=[]) (A D B : ℕ)
    (h0 : s (f 0)=A.bits) (h5 : s (f 5)=D.bits) (hD : 0<D)
    (ha : A.bits.length≤B) (hd : D.bits.length≤B) :
    ∃ t ≤ 3000*(B+1)^3, Eval (fractionReduce.rename f) s
      (update (update s (f 0) (A/Nat.gcd A D).bits) (f 5) (D/Nat.gcd A D).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_fractionReduce (fun k => s (f k)) hs h10 h11
    (by simp [h0]) (by simp [h5]) (by simpa [h5] using hD) B
    (by simpa [h0] using ha) (by simpa [h5] using hd)
  refine ⟨t,ht,?_⟩
  have h := eval_rename_from f hf s he
  simpa only [extend_update_store f hf,extend_pull_store f hf,h0,h5,wordValue_bits] using h

/-- Registers 12 and 13 hold signed-magnitude signs; 15 stores the canonical
result's sign and remains disjoint from the twelve arithmetic registers. -/
def fractionSign : Program (Fin 16) :=
  .branch 0 (.push 15 false)
    (readBit 12 (fun a => readBit 13 (fun b => .push 15 (a ^^ b))))
    (readBit 12 (fun a => readBit 13 (fun b => .push 15 (a ^^ b))))

lemma eval_fractionSign (s : Store (Fin 16)) (a b : Bool) (h12 : s 12=[a]) (h13 : s 13=[b]) :
    ∃ t ≤ 4, Eval fractionSign s
      (update s 15 ((if s 0=[] then false else a ^^ b)::s 15)) t := by
  cases h0 : s 0 with
  | nil =>
    refine ⟨2,by omega,?_⟩
    simpa [fractionSign,h0] using (Eval.branchNone h0 (Eval.push (15 : Fin 16) false s))
  | cons c w =>
    have hr : Eval (readBit 12 (fun a => readBit 13 (fun b => Program.push 15 (a ^^ b)))) s
        (update s 15 ((a ^^ b)::s 15)) 3 := by
      apply eval_readBit 12 _ s _ 2
      simp only [h12,List.headD_cons]
      apply eval_readBit 13 _ s _ 1
      simpa [h13] using Eval.push (15 : Fin 16) (a ^^ b) s
    cases c with
    | false => exact ⟨4,by omega,by simpa [fractionSign,h0] using Eval.branchFalse h0 hr⟩
    | true => exact ⟨4,by omega,by simpa [fractionSign,h0] using Eval.branchTrue h0 hr⟩

def reduceReg (i : Fin 12) : Fin 16 := ⟨i.val,by omega⟩
lemma reduceReg_inj : Injective reduceReg := by intro a b h; apply Fin.ext; exact congrArg (fun x : Fin 16 => x.val) h

def denominatorReg : Fin 4 → Fin 16 := ![5,14,1,2]
def numeratorReg : Fin 4 → Fin 16 := ![0,14,1,2]
lemma denominatorReg_inj : Injective denominatorReg := by decide
lemma numeratorReg_inj : Injective numeratorReg := by decide

/-- Full signed canonical rational output. No gcd, comparison or sign oracle
occurs in this fixed finite binary-stack program. -/
def rationalEncode : Program (Fin 16) :=
  .seq fractionSign (.seq (fractionReduce.rename reduceReg)
    (.seq (encodeWord.rename denominatorReg)
      (.seq (encodeWord.rename numeratorReg) (.transfer 15 14))))

end StackLanguage
end RationalHitting

namespace RationalHitting.StackLanguage
open Function

/-- Exact final canonical binary fraction, with a cubic bit-time stack implementation.
This supplies the output-format obligation of the uniform list generator. -/
theorem eval_rationalEncode (s : Store (Fin 16)) (a b : ℤ) (hb : b≠0)
    (h0 : s 0=a.natAbs.bits) (h5 : s 5=b.natAbs.bits)
    (h12 : s 12=[decide (a<0)]) (h13 : s 13=[decide (b<0)]) (h15 : s 15=[])
    (hs : ∀ i : Fin 16, i.val<12 → i≠0 → i≠5 → s i=[])
    (B : ℕ) (ha : a.natAbs.bits.length≤B) (hd : b.natAbs.bits.length≤B) :
    ∃ t ≤ 3100*(B+1)^3, Eval rationalEncode s
      (update (update (update s 0 []) 5 []) 14 (encodeRat (Rat.divInt a b)++s 14)) t := by
  let g := Nat.gcd a.natAbs b.natAbs
  let A := a.natAbs/g
  let D := b.natAbs/g
  let sign := decide ((Rat.divInt a b).num<0)
  have hsg : (if s 0=[] then false else decide (a<0) ^^ decide (b<0))=sign := by
    have hz : a.natAbs.bits=[] ↔ a=0 := by
      constructor
      · intro he
        have hy := congrArg wordValue he
        simpa using hy
      · intro he; simp [he]
    simp only [h0,hz]
    exact (RationalCanonical.divInt_sign a b hb).symm
  have hA : A.bits.length≤B := by
    apply le_trans _ ha
    rw [Nat.size_eq_bits_len,Nat.size_le]
    have he := wordValue_lt a.natAbs.bits
    simp only [wordValue_bits] at he
    exact (Nat.div_le_self _ _).trans_lt he
  have hD : D.bits.length≤B := by
    apply le_trans _ hd
    rw [Nat.size_eq_bits_len,Nat.size_le]
    have he := wordValue_lt b.natAbs.bits
    simp only [wordValue_bits] at he
    exact (Nat.div_le_self _ _).trans_lt he
  let u1 := update s 15 [sign]
  let u2 := update (update u1 0 A.bits) 5 D.bits
  let u3 := update (update u2 5 []) 14 (encodedWord D.bits++s 14)
  let u4 := update (update u3 0 []) 14 (encodedWord A.bits++encodedWord D.bits++s 14)
  obtain ⟨t1,ht1,e1⟩ := eval_fractionSign s (decide (a<0)) (decide (b<0)) h12 h13
  have ev1 : Eval fractionSign s u1 t1 := by simpa [u1,hsg,h15] using e1
  have hs1 : fractionScratch (fun k => u1 (reduceReg k)) := by
    intro k hk0 hk5
    have hv : (reduceReg (fractionArith k)).val<12 := by simp [reduceReg,fractionArith]
    have hn : reduceReg (fractionArith k) ≠ (15 : Fin 16) := by
      intro hh; have hh' := congrArg (fun x : Fin 16 => x.val) hh; change k.val=15 at hh'; omega
    have hn0 : reduceReg (fractionArith k) ≠ (0 : Fin 16) := by
      intro hh; apply hk0; apply Fin.ext; exact congrArg (fun x : Fin 16 => x.val) hh
    have hn5 : reduceReg (fractionArith k) ≠ (5 : Fin 16) := by
      intro hh; apply hk5; apply Fin.ext; exact congrArg (fun x : Fin 16 => x.val) hh
    simpa [u1,hn] using hs _ hv hn0 hn5
  obtain ⟨t2,ht2,e2⟩ := eval_fractionReduce_rename reduceReg reduceReg_inj u1 hs1
    (by simpa [u1,reduceReg] using hs 10 (by decide) (by decide) (by decide))
    (by simpa [u1,reduceReg] using hs 11 (by decide) (by decide) (by decide))
    a.natAbs b.natAbs B (by simpa [u1,reduceReg] using h0)
    (by simpa [u1,reduceReg] using h5) (Int.natAbs_pos.mpr hb) ha hd
  have ev2 : Eval (fractionReduce.rename reduceReg) u1 u2 t2 := e2
  have h1 : s 1=[] := hs 1 (by decide) (by decide) (by decide)
  have h2 : s 2=[] := hs 2 (by decide) (by decide) (by decide)
  have ev3 : Eval (encodeWord.rename denominatorReg) u2 u3 (11*D.bits.length+7) := by
    simpa [denominatorReg,u3,u2,u1] using
      eval_encodeWord_rename denominatorReg denominatorReg_inj u2
        (by simp [denominatorReg,u2,u1,h1]) (by simp [denominatorReg,u2,u1,h2])
  have ev4 : Eval (encodeWord.rename numeratorReg) u3 u4 (11*A.bits.length+7) := by
    simpa [numeratorReg,u4,u3,u2,u1,List.append_assoc] using
      eval_encodeWord_rename numeratorReg numeratorReg_inj u3
        (by simp [numeratorReg,u3,u2,u1,h1]) (by simp [numeratorReg,u3,u2,u1,h2])
  have ev5 := Eval.transfer (15 : Fin 16) 14 u4
  have hh := Eval.seq ev1 (Eval.seq ev2 (Eval.seq ev3 (Eval.seq ev4 ev5)))
  have heq : transfer 15 14 u4 =
      update (update (update s 0 []) 5 []) 14 (encodeRat (Rat.divInt a b)++s 14) := by
    rw [transfer_cons (by decide) u4 sign [] (by simp [u4,u3,u2,u1])]
    funext k
    by_cases hk0 : k=0 <;> by_cases hk5 : k=5 <;> by_cases hk14 : k=14 <;> by_cases hk15 : k=15 <;>
      simp_all [u4,u3,u2,u1,encodeRat,encodedWord_bits,
        RationalCanonical.divInt_num_abs a b hb,RationalCanonical.divInt_den a b hb,A,D,g,sign,
        List.append_assoc]
  refine ⟨1+t1+(1+t2+(1+(11*D.bits.length+7)+(1+(11*A.bits.length+7)+1))),?_,?_⟩
  · nlinarith only [ht1,ht2,hA,hD,Nat.zero_le (B^2),Nat.zero_le (B^3)]
  · simpa only [rationalEncode,heq] using hh

end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/Procedures.lean
section

namespace OAI


namespace RationalHitting

/-- A concrete syntax for nonnegative polynomial bounds. This is only used to
bound actual stack transitions, never as an additional machine instruction. -/
inductive TimeBound where
  | const : ℕ → TimeBound
  | variable : TimeBound
  | add : TimeBound → TimeBound → TimeBound
  | mul : TimeBound → TimeBound → TimeBound
  deriving DecidableEq

namespace TimeBound
instance {n : ℕ} : OfNat TimeBound n := ⟨const n⟩
instance : Add TimeBound := ⟨add⟩
instance : Mul TimeBound := ⟨mul⟩

def eval : TimeBound → ℕ → ℕ
  | .const c, _ => c
  | .variable, n => n
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n

@[simp] lemma eval_const (a n : ℕ) : (const a).eval n = a := rfl
@[simp] lemma eval_variable (n : ℕ) : variable.eval n = n := rfl
@[simp] lemma eval_add (a b : TimeBound) (n : ℕ) : (a+b).eval n=a.eval n+b.eval n := rfl
@[simp] lemma eval_mul (a b : TimeBound) (n : ℕ) : (a*b).eval n=a.eval n*b.eval n := rfl
@[simp] lemma eval_numeral (a n : ℕ) : (ofNat(a) : TimeBound).eval n = a := rfl

lemma monotone (p : TimeBound) : Monotone p.eval := by
  induction p with
  | const c => exact monotone_const
  | «variable» => exact monotone_id
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact fun a b h => Nat.mul_le_mul (hp h) (hq h)

/-- Substitution is again a polynomial with nonnegative coefficients. -/
def comp : TimeBound → TimeBound → TimeBound
  | .const c, _ => .const c
  | .variable, q => q
  | .add a b, q => a.comp q + b.comp q
  | .mul a b, q => a.comp q * b.comp q

@[simp] lemma eval_comp (p q : TimeBound) (n : ℕ) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p <;> simp_all [comp,eval]

/-- These certificates imply an ordinary fixed positive-coefficient, positive-
degree power bound. This prevents any hidden superpolynomial time allowance. -/
theorem growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc p.eval n*q.eval n ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
         _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

end TimeBound
end RationalHitting


/-! Compositional finite-stack implementation. All the constants introduced
here describe actual finite programs, not arithmetic-operation oracles. -/
namespace RationalHitting.StackLanguage
open Function

variable {K L : Type} [DecidableEq K] [DecidableEq L]

def single (k : K) (w : List Bool) : Store K := update (fun _ => []) k w

@[simp] lemma single_self (k : K) (w : List Bool) : single k w k = w := by
  simp [single]
@[simp] lemma single_other {k j : K} (w : List Bool) (h : j≠k) : single k w j = [] := by
  simp [single,h]
@[simp] lemma single_nil (k : K) : single k [] = fun _ => [] := by
  funext j; by_cases h : j=k <;> simp [single,h]

lemma extend_single (f : K → L) (hf : Injective f) (k : K) (w : List Bool) :
    extend f (single k w) (fun _ => []) = single (f k) w := by
  rw [single, extend_update_store f hf]
  congr 1
  funext l
  by_cases h : ∃ a, f a=l
  · obtain ⟨a,rfl⟩ := h; simp [hf.extend_apply]
  · simp [extend_apply' _ _ _ h]

lemma Eval.rename_single {p : Program K} {i o : K} {x y : List Bool} {t : ℕ}
    (h : Eval p (single i x) (single o y) t) (f : K → L) (hf : Injective f) :
    Eval (p.rename f) (single (f i) x) (single (f o) y) t := by
  simpa only [extend_single f hf] using h.rename f hf (fun _ => [])

/-- A quantitative implementation, with completely clean stack input and
output. Both execution and result size are polynomially bounded. -/
structure Procedure {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (f : A → B) where
  Registers : Type
  finite : Fintype Registers
  decEq : DecidableEq Registers
  input : Registers
  output : Registers
  program : @Program Registers
  bound : TimeBound
  correct : ∀ a, ∃ t ≤ bound.eval ((ca a).length+1),
    @Eval Registers decEq program (@single Registers decEq input (ca a))
      (@single Registers decEq output (cb (f a))) t
  size : ∀ a, (cb (f a)).length ≤ bound.eval ((ca a).length+1)

attribute [instance] Procedure.finite Procedure.decEq

/-- A compositional polynomial-time feasibility predicate. -/
def Feasible {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (f : A → B) : Prop :=
  Nonempty (Procedure ca cb f)


/-- Order-preserving transfer, implemented using two stack reversals. -/
def move (a b tmp : K) : Program K := .seq (reverse a tmp) (reverse tmp b)

lemma eval_move {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (s : Store K) (hb : s b=[]) (ht : s tmp=[]) :
    Eval (move a b tmp) s (update (update s a []) b (s a)) (4*(s a).length+3) := by
  have h₁ := eval_reverse hat s
  have h₂ := eval_reverse hbt.symm (update (update s a []) tmp ((s a).reverse++s tmp))
  have hh := Eval.seq h₁ h₂
  have he : update (update (update (update s a []) tmp ((s a).reverse++s tmp)) tmp []) b
      (((update (update s a []) tmp ((s a).reverse++s tmp)) tmp).reverse ++
        (update (update s a []) tmp ((s a).reverse++s tmp)) b) =
      update (update s a []) b (s a) := by
    funext j
    by_cases hja : j=a <;> by_cases hjb : j=b <;> by_cases hjt : j=tmp <;>
      simp_all
  rw [he] at hh
  convert hh using 1 <;> simp [move,ht]; omega

lemma Eval.move_single {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (w : List Bool) :
    Eval (move a b tmp) (single a w) (single b w) (4*w.length+3) := by
  have h := eval_move hab hat hbt (single a w) (by simp [hab.symm]) (by simp [hat.symm])
  have he : update (update (single a w) a []) b w=single b w := by
    simp [single,update_idem]
  simpa only [single_self,he] using h

/-- Run in an embedded register bank, preserving every register outside it. -/
lemma Eval.runAt {p : Program K} {i o : K} {x y : List Bool} {t : ℕ}
    (h : Eval p (single i x) (single o y) t) (f : K → L) (hf : Injective f)
    (s : Store L) (hs : ∀ k, s (f k)=single i x k) :
    Eval (p.rename f) s (update (update s (f i) []) (f o) y) t := by
  have hi : (fun k => s (f k))=single i x := funext hs
  have he : extend f (fun _ => []) s=update s (f i) [] := by
    funext l
    by_cases hl : ∃ k, f k=l
    · obtain ⟨k,rfl⟩ := hl
      rw [hf.extend_apply]
      by_cases hk : k=i
      · subst k; simp
      · simp [update_of_ne (fun hh => hk (hf hh)),hs,single,hk]
    · have hn : l≠f i := fun hh => hl ⟨i,hh.symm⟩
      simp [extend_apply' _ _ _ hl,hn]
  have hh := eval_rename_from f hf s (hi.symm ▸ h)
  simpa only [single,extend_update_store f hf,he] using hh

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : B → C}

/-- Identity has no operation of unbounded cost. -/
def identity (ca : A → List Bool) : Procedure ca ca id where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .skip
  bound := TimeBound.variable+1
  correct a := ⟨1,by simp,Eval.skip _⟩
  size a := by simp; omega

/-- Composition uses disjoint scratch banks and an actual order-preserving
stack transfer. -/
def comp (q : Procedure cb cc g) (p : Procedure ca cb f) : Procedure ca cc (g ∘ f) where
  Registers := p.Registers ⊕ (q.Registers ⊕ Unit)
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl p.input
  output := Sum.inr (Sum.inl q.output)
  program := .seq (p.program.rename Sum.inl)
    (.seq (move (Sum.inl p.output) (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ())))
      (q.program.rename (Sum.inr ∘ Sum.inl)))
  bound := 5*p.bound + q.bound.comp (p.bound+1) + 5
  correct a := by
    obtain ⟨t,ht,he⟩ := p.correct a
    obtain ⟨u,hu,hq⟩ := q.correct (f a)
    refine ⟨1+t+(1+(4*(cb (f a)).length+3)+u),?_,?_⟩
    · have hsize := p.size a
      have hu' := hu.trans (q.bound.monotone (Nat.add_le_add_right hsize 1))
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_comp] at *
      omega
    · exact Eval.seq (he.rename_single Sum.inl Sum.inl_injective)
        (Eval.seq (Eval.move_single (by simp) (by simp) (by simp) _)
          (hq.rename_single (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)))
  size a := by
    have hs := (q.size (f a)).trans (q.bound.monotone (Nat.add_le_add_right (p.size a) 1))
    simp only [comp_apply,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_comp]
    omega

/-- Reinterpret equal input/output words, with no additional computation. -/
def recode {A' B' : Type} (p : Procedure ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a, ca (e a)=ca' a) (ho : ∀ a, cb (f (e a))=cb' (f' a)) :
    Procedure ca' cb' f' where
  Registers := p.Registers
  finite := p.finite
  decEq := p.decEq
  input := p.input
  output := p.output
  program := p.program
  bound := p.bound
  correct a := by
    obtain ⟨t,ht,he⟩ := p.correct (e a)
    rw [hi,ho] at he
    rw [hi] at ht
    exact ⟨t,ht,he⟩
  size a := by simpa only [hi,ho] using p.size (e a)


end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/ProcedurePairs.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Serialization of a typed pair. Only the first field needs a delimiter. -/
def pairCode {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (p : A×B) : List Bool :=
  codeWord (ca p.1) ++ cb p.2
@[simp] lemma pairCode_length {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (p : A×B) :
    (pairCode ca cb p).length=2*(ca p.1).length+1+(cb p.2).length := by
  simp [pairCode]

def both (a b : K) (x y : List Bool) : Store K := update (single a x) b y
@[simp] lemma both_first {a b : K} (hab : a≠b) (x y : List Bool) : both a b x y a=x := by
  simp [both,hab]
@[simp] lemma both_second (a b : K) (x y : List Bool) : both a b x y b=y := by simp [both]
lemma both_comm {a b : K} (hab : a≠b) (x y : List Bool) : both a b x y=both b a y x := by
  exact update_comm hab _ _ _
@[simp] lemma both_nil_left (a b : K) (y : List Bool) : both a b [] y=single b y := by
  simp [both,single]
@[simp] lemma both_nil_right {a b : K} (hab : a≠b) (x : List Bool) : both a b x []=single a x := by
  exact update_eq_self_iff.mpr (by simp [hab.symm])

lemma extend_single_both (f : K → L) (hf : Injective f) (i : K) (x : List Bool)
    (k : L) (y : List Bool) (hk : ∀ a, f a≠k) :
    extend f (single i x) (single k y)=both (f i) k x y := by
  funext l
  by_cases hl : ∃ a, f a=l
  · obtain ⟨a,rfl⟩ := hl
    by_cases ha : a=i
    · subst a; simp [hf.extend_apply,both,hk]
    · have hf' : f a≠f i := fun hh => ha (hf hh)
      simp [hf.extend_apply,single,both,ha,hf',hk]
  · have hli : l≠f i := fun hh => hl ⟨i,hh.symm⟩
    rw [extend_apply' _ _ _ hl]
    by_cases hlk : l=k <;> simp [both,single,hli,hlk]

lemma Eval.rename_both {p : Program K} {i o : K} {x y : List Bool} {t : ℕ}
    (h : Eval p (single i x) (single o y) t) (f : K → L) (hf : Injective f)
    (k : L) (z : List Bool) (hk : ∀ a, f a≠k) :
    Eval (p.rename f) (both (f i) k x z) (both (f o) k y z) t := by
  simpa only [extend_single_both f hf _ _ k z hk] using h.rename f hf (single k z)

lemma eval_copy_single {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp) (w : List Bool) :
    Eval (copy a b tmp) (single a w) (both a b w w) (7*w.length+7) := by
  have he : update (update (single a w) b w) tmp []=both a b w w := by
    apply update_eq_self_iff.mpr
    simp [single,hat.symm,hbt.symm]
  simpa only [single_self,single_other _ hab.symm,single_other _ hat.symm,List.length_nil,
    Nat.mul_zero,Nat.add_zero,he] using eval_copy hab hat hbt (single a w)

def threeRegs (a b c : K) : Fin 3 → K := ![a,b,c]
lemma threeRegs_inj {K : Type} [DecidableEq K] {a b c : K} (hab : a ≠ b)
  (hac : a ≠ c) (hbc : b ≠ c) : Function.Injective (RationalHitting.StackLanguage.threeRegs a b c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [threeRegs]

/-- Prefix a record in its original order, consuming the first stack. -/
def prependRecord (a b tmp : K) : Program K :=
  .seq (reverse a tmp) (packRecord.rename (threeRegs tmp b a))

lemma eval_prependRecord {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (s : Store K) (ht : s tmp=[]) :
    Eval (prependRecord a b tmp) s
      (update (update s a []) b (codeWord (s a)++s b)) (6*(s a).length+5) := by
  let f := threeRegs tmp b a
  have hf : Injective f := threeRegs_inj hbt.symm hat.symm hab.symm
  let u := update (update s a []) tmp (s a).reverse
  have h₁ : Eval (reverse a tmp) s u (2*(s a).length+1) := by
    simpa only [ht,List.append_nil] using eval_reverse hat s
  have h₂ := eval_rename_from f hf u (eval_packRecord (fun k => u (f k)))
  simp only [extend_update_store f hf,extend_pull_store f hf] at h₂
  have he : update (update u (f 0) []) (f 1) (codeWord (u (f 0)).reverse++u (f 1)) =
      update (update s a []) b (codeWord (s a)++s b) := by
    funext k
    by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hkt : k=tmp <;>
      simp_all [u,f,threeRegs]
  rw [he] at h₂
  have hh := Eval.seq h₁ h₂
  convert hh using 1 <;> simp [prependRecord,u,f,threeRegs] ; omega

lemma eval_prependRecord_both {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (x y : List Bool) :
    Eval (prependRecord a b tmp) (both a b x y) (single b (codeWord x++y)) (6*x.length+5) := by
  have ht : both a b x y tmp=[] := by simp [both,single,hat.symm,hbt.symm]
  have he : update (update (both a b x y) a []) b (codeWord x++y)=single b (codeWord x++y) := by
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [both,single]
  simpa only [both_first hab,both_second,he] using eval_prependRecord hab hat hbt (both a b x y) ht

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : A → C}

def pair (p : Procedure ca cb f) (q : Procedure ca cc g) :
    Procedure ca (pairCode cb cc) (fun a => (f a,g a)) where
  Registers := p.Registers ⊕ (q.Registers ⊕ Unit)
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl p.input
  output := Sum.inr (Sum.inl q.output)
  program := .seq (copy (Sum.inl p.input) (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ())))
    (.seq (p.program.rename Sum.inl)
      (.seq (q.program.rename (Sum.inr ∘ Sum.inl))
        (prependRecord (Sum.inl p.output) (Sum.inr (Sum.inl q.output)) (Sum.inr (Sum.inr ())))))
  bound := 7*TimeBound.variable + 7*p.bound + q.bound + 16
  correct a := by
    obtain ⟨t,ht,hp⟩ := p.correct a
    obtain ⟨u,hu,hq⟩ := q.correct a
    refine ⟨1+(7*(ca a).length+7)+(1+t+(1+u+(6*(cb (f a)).length+5))),?_,?_⟩
    · have hs := p.size a
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
      omega
    · have hp' := hp.rename_both (Sum.inl : p.Registers → p.Registers ⊕ (q.Registers ⊕ Unit)) Sum.inl_injective (Sum.inr (Sum.inl q.input)) (ca a)
        (by intro k; simp)
      have hq' := hq.rename_both (Sum.inr ∘ Sum.inl : q.Registers → p.Registers ⊕ (q.Registers ⊕ Unit)) (Sum.inr_injective.comp Sum.inl_injective)
        (Sum.inl p.output) (cb (f a)) (by intro k; simp)
      simp only [comp_apply] at hq'
      rw [both_comm (by simp : (Sum.inr (Sum.inl q.input) : p.Registers ⊕ (q.Registers ⊕ Unit))≠Sum.inl p.output),
        both_comm (by simp : (Sum.inr (Sum.inl q.output) : p.Registers ⊕ (q.Registers ⊕ Unit))≠Sum.inl p.output)] at hq'
      exact Eval.seq (eval_copy_single (by simp) (by simp) (by simp) _)
        (Eval.seq hp' (Eval.seq hq' (eval_prependRecord_both (by simp) (by simp) (by simp) _ _)))
  size a := by
    have hp := p.size a
    have hq := q.size a
    simp only [pairCode_length,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
    omega

end Procedure
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma eval_clear_both {a b : K} (hab : a≠b) (x y : List Bool) :
    Eval (clear a) (both a b x y) (single b y) (2*x.length+1) := by
  have he : update (both a b x y) a []=single b y := by
    funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [both,single]
  simpa only [both_first hab,he] using eval_clear a (both a b x y)

lemma eval_reverse_both {a b : K} (hab : a≠b) (x y : List Bool) :
    Eval (reverse a b) (both a b x y) (single b (x.reverse++y)) (2*x.length+1) := by
  have he : update (update (both a b x y) a []) b (x.reverse++y)=single b (x.reverse++y) := by
    funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [both,single]
  simpa only [both_first hab,both_second,he] using eval_reverse hab (both a b x y)

lemma eval_reverse_single {a b : K} (hab : a≠b) (x : List Bool) :
    Eval (reverse a b) (single a x) (single b x.reverse) (2*x.length+1) := by
  simpa only [both_nil_right hab,List.append_nil] using eval_reverse_both hab x []

lemma eval_clear_single (a : K) (x : List Bool) :
    Eval (clear a) (single a x) (fun _ => []) (2*x.length+1) := by
  simpa [single,update_idem] using eval_clear a (single a x)

/-- A finite literal is written by a finite sequence; it is not a primitive
which can materialize a word of unbounded length in one step. -/
def pushWord (k : K) : List Bool → Program K
  | [] => .skip
  | b::w => .seq (pushWord k w) (.push k b)
lemma eval_pushWord (k : K) (w : List Bool) (s : Store K) :
    Eval (pushWord k w) s (update s k (w++s k)) (2*w.length+1) := by
  induction w with
  | nil => simpa [pushWord] using Eval.skip s
  | cons b w ih =>
    have hp := Eval.push k b (update s k (w++s k))
    have hh := Eval.seq ih hp
    convert hh using 1 <;> simp [pushWord]; omega

lemma eval_unpack_pair (x y : List Bool) :
    Eval unpackRecord (single (0 : Fin 3) (codeWord x++y))
      (both 0 1 y x.reverse) (5*x.length+8) := by
  have he := eval_unpackRecord x y (single (0 : Fin 3) (codeWord x++y)) (by simp) (by simp)
  have hs : update (update (update (single (0 : Fin 3) (codeWord x++y)) 0 y) 1 x.reverse) 2 [] =
      both 0 1 y x.reverse := by
    funext k; fin_cases k <;> simp [single,both]
  simpa only [single_other _ (by decide : (1 : Fin 3)≠0),List.append_nil,hs] using he

namespace Procedure
variable {A B : Type}

def const (ca : A → List Bool) (cb : B → List Bool) (b : B) : Procedure ca cb (fun _ => b) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .seq (clear ()) (pushWord () (cb b))
  bound := 2*TimeBound.variable + TimeBound.const (2*(cb b).length+3)
  correct a := by
    refine ⟨1+(2*(ca a).length+1)+(2*(cb b).length+1),?_,?_⟩
    · simp; omega
    · exact Eval.seq (eval_clear_single () _) (by simpa [single] using eval_pushWord () (cb b) (fun _ => []))
  size a := by simp; omega

def fst (ca : A → List Bool) (cb : B → List Bool) : Procedure (pairCode ca cb) ca Prod.fst where
  Registers := Fin 3
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 2
  program := .seq unpackRecord (.seq (clear 0) (reverse 1 2))
  bound := 12*TimeBound.variable+12
  correct a := by
    refine ⟨1+(5*(ca a.1).length+8)+(1+(2*(cb a.2).length+1)+(2*(ca a.1).length+1)),?_,?_⟩
    · simp; omega
    · exact Eval.seq (eval_unpack_pair (ca a.1) (cb a.2))
        (Eval.seq (eval_clear_both (by decide) _ _)
          (by simpa only [List.reverse_reverse,List.length_reverse] using
            eval_reverse_single (by decide : (1 : Fin 3)≠2) (ca a.1).reverse))
  size a := by simp; omega

def snd (ca : A → List Bool) (cb : B → List Bool) : Procedure (pairCode ca cb) cb Prod.snd where
  Registers := Fin 3
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 0
  program := .seq unpackRecord (clear 1)
  bound := 12*TimeBound.variable+12
  correct a := by
    refine ⟨1+(5*(ca a.1).length+8)+(2*(ca a.1).length+1),?_,?_⟩
    · simp; omega
    · apply Eval.seq (eval_unpack_pair (ca a.1) (cb a.2))
      rw [both_comm (by decide : (0 : Fin 3)≠1)]
      simpa only [List.length_reverse] using eval_clear_both (by decide : (1 : Fin 3)≠0) (ca a.1).reverse (cb a.2)
  size a := by simp; omega

def appendWord : Procedure (pairCode id id) id (fun p : List Bool×List Bool => p.1++p.2) where
  Registers := Fin 3
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 0
  program := .seq unpackRecord (reverse 1 0)
  bound := 12*TimeBound.variable+12
  correct a := by
    refine ⟨1+(5*a.1.length+8)+(2*a.1.length+1),?_,?_⟩
    · simp; omega
    · apply Eval.seq (eval_unpack_pair a.1 a.2)
      rw [both_comm (by decide : (0 : Fin 3)≠1)]
      simpa only [List.length_reverse,List.reverse_reverse,id_eq] using
        eval_reverse_both (by decide : (1 : Fin 3)≠0) a.1.reverse a.2
  size a := by simp; omega

def reverseWord : Procedure id id (List.reverse : List Bool → List Bool) where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := reverse 0 1
  bound := 2*TimeBound.variable+1
  correct a := ⟨2*a.length+1,by simp,eval_reverse_single (by decide) a⟩
  size a := by simp; omega

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/ProcedureControl.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Procedure
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}

/-- Give a procedure a single external input/output port. The two transfers
are real stack programs; scratch registers remain clean. -/
def toPort (p : Procedure ca cb f) : Procedure ca cb f where
  Registers := p.Registers ⊕ Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inr 0
  output := Sum.inr 0
  program := .seq (move (Sum.inr 0) (Sum.inl p.input) (Sum.inr 1))
    (.seq (p.program.rename Sum.inl) (move (Sum.inl p.output) (Sum.inr 0) (Sum.inr 1)))
  bound := 5*p.bound+4*TimeBound.variable+8
  correct a := by
    obtain ⟨t,ht,hp⟩ := p.correct a
    refine ⟨1+(4*(ca a).length+3)+(1+t+(4*(cb (f a)).length+3)),?_,?_⟩
    · have hs := p.size a
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
      omega
    · exact Eval.seq (Eval.move_single (by simp) (by simp) (by simp) _)
        (Eval.seq (hp.rename_single Sum.inl Sum.inl_injective)
          (Eval.move_single (by simp) (by simp) (by simp) _))
  size a := by
    have hs := p.size a
    simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
    omega

end Procedure

def splitPair {K : Type} [DecidableEq K] (a b tmp : K) : Program K :=
  .seq (unpackRecord.rename (threeRegs b tmp a)) (reverse tmp a)

lemma eval_splitPair {K : Type} [DecidableEq K] {a b tmp : K}
    (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp) (x y : List Bool) :
    Eval (splitPair a b tmp) (single b (codeWord x++y)) (both a b x y) (7*x.length+10) := by
  let f := threeRegs b tmp a
  have hf : Injective f := threeRegs_inj hbt hab.symm hat.symm
  have he := (eval_unpack_pair x y).rename f hf (fun _ => [])
  have hx : extend f (both (0 : Fin 3) 1 y x.reverse) (fun _ => [])=both b tmp y x.reverse := by
    simp only [both,extend_update_store f hf,extend_single f hf]
    rfl
  rw [extend_single f hf,hx] at he
  have hrev := eval_reverse hat.symm (both b tmp y x.reverse)
  have heq : update (update (both b tmp y x.reverse) tmp []) a
      ((both b tmp y x.reverse tmp).reverse++both b tmp y x.reverse a)=both a b x y := by
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht : k=tmp <;>
      simp_all [both,single]
  rw [heq] at hrev
  have hh := Eval.seq he hrev
  convert hh using 1 <;> simp [splitPair,f,threeRegs,both] ; omega

lemma extend_both {K L : Type} [DecidableEq K] [DecidableEq L] (f : K → L) (hf : Injective f)
    (i j : K) (x y : List Bool) :
    extend f (both i j x y) (fun _ => [])=both (f i) (f j) x y := by
  simp only [both,extend_update_store f hf,extend_single f hf]

namespace Procedure
variable {A B C K : Type} [Fintype K] [DecidableEq K]
  {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool} {f : A×B → C}

/-- Package an independently proved two-input clean register routine as a
serialized procedure. Its polynomial bound is not an operation oracle: the
actual Eval proof is required. -/
def fromBinary (p : Program K) (i j o : K) (hij : i≠j) (bnd : TimeBound)
    (hp : ∀ a b, ∃ t ≤ bnd.eval ((ca a).length+(cb b).length+1),
      Eval p (both i j (ca a) (cb b)) (single o (cc (f (a,b)))) t)
    (hs : ∀ a b, (cc (f (a,b))).length ≤ bnd.eval ((ca a).length+(cb b).length+1)) :
    Procedure (pairCode ca cb) cc f where
  Registers := K ⊕ Unit
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl j
  output := Sum.inl o
  program := .seq (splitPair (Sum.inl i) (Sum.inl j) (Sum.inr ())) (p.rename Sum.inl)
  bound := bnd + 7*TimeBound.variable+12
  correct a := by
    obtain ⟨t,ht,he⟩ := hp a.1 a.2
    refine ⟨1+(7*(ca a.1).length+10)+t,?_,?_⟩
    · have hh : (ca a.1).length+(cb a.2).length+1 ≤ (pairCode ca cb a).length+1 := by simp; omega
      have ht' := ht.trans (bnd.monotone hh)
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
      simp only [pairCode_length] at *
      omega
    · exact Eval.seq (eval_splitPair (by simpa using hij) (by simp) (by simp) _ _)
        (by simpa only [extend_single Sum.inl Sum.inl_injective,extend_both Sum.inl Sum.inl_injective]
          using he.rename (Sum.inl : K → K ⊕ Unit) Sum.inl_injective (fun _ => []))
  size a := by
    have hh : (ca a.1).length+(cb a.2).length+1 ≤ (pairCode ca cb a).length+1 := by simp; omega
    have ht := (hs a.1 a.2).trans (bnd.monotone hh)
    simp only [Prod.mk.eta] at ht
    simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
    omega

end Procedure
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

def boolCode (b : Bool) : List Bool := [b]
@[simp] lemma boolCode_length (b : Bool) : (boolCode b).length=1 := rfl

namespace Procedure
variable {A B K : Type} [Fintype K] [DecidableEq K]
  {ca : A → List Bool} {cb : B → List Bool} {f g : A → B}

def rename (p : Procedure ca cb f) (e : p.Registers → K) (he : Injective e) : Procedure ca cb f where
  Registers := K
  finite := inferInstance
  decEq := inferInstance
  input := e p.input
  output := e p.output
  program := p.program.rename e
  bound := p.bound
  correct a := by
    obtain ⟨t,ht,he'⟩ := p.correct a
    exact ⟨t,ht,he'.rename_single e he⟩
  size := p.size

/-- Deterministic Boolean branching on a serialized pair. Only the selected
finite subprogram runs; the tag is physically consumed. -/
def branch (p : Procedure ca cb f) (q : Procedure ca cb g) :
    Procedure (pairCode boolCode ca) cb (fun a => if a.1 then f a.2 else g a.2) := by
  let R := (p.Registers ⊕ q.Registers) ⊕ Fin 3
  let e₁ : p.toPort.Registers → R := Sum.map Sum.inl Fin.castSucc
  let e₂ : q.toPort.Registers → R := Sum.map Sum.inr Fin.castSucc
  have he₁ : Injective e₁ := Sum.inl_injective.sumMap (Fin.castSucc_injective 2)
  have he₂ : Injective e₂ := Sum.inr_injective.sumMap (Fin.castSucc_injective 2)
  let p' := p.toPort.rename e₁ he₁
  let q' := q.toPort.rename e₂ he₂
  let port : R := Sum.inr 0
  let flag : R := Sum.inr 2
  let tmp : R := Sum.inr 1
  have hfp : flag≠port := by simp [flag,port,R]
  have hft : flag≠tmp := by simp [flag,tmp,R]
  have hpt : port≠tmp := by simp [port,tmp,R]
  have hp : p'.input=port ∧ p'.output=port := ⟨rfl,rfl⟩
  have hq : q'.input=port ∧ q'.output=port := ⟨rfl,rfl⟩
  let P := Program.seq (splitPair flag port tmp)
    (.branch flag .skip (.seq (.drop flag) q'.program) (.seq (.drop flag) p'.program))
  refine {
    Registers := R
    finite := inferInstance
    decEq := inferInstance
    input := port
    output := port
    program := P
    bound := p'.bound+q'.bound+25
    correct := ?_
    size := ?_ }
  · intro a
    have hs := eval_splitPair (a:=flag) (b:=port) (tmp:=tmp) hfp hft hpt
      (boolCode a.1) (ca a.2)
    simp only [boolCode_length] at hs
    have hd : Eval (.drop flag) (both flag port (boolCode a.1) (ca a.2)) (single port (ca a.2)) 1 := by
      have hh := Eval.drop flag (both flag port (boolCode a.1) (ca a.2))
      have hx : update (both flag port (boolCode a.1) (ca a.2)) flag [] = single port (ca a.2) := by
        rw [both_comm hfp]
        simp only [both,update_idem]
        exact update_eq_self_iff.mpr (by simp [hfp])
      rw [both_first hfp] at hh
      change Eval _ _ (update (both flag port (boolCode a.1) (ca a.2)) flag []) 1 at hh
      rw [hx] at hh
      exact hh
    have hlen : (ca a.2).length+1≤(pairCode boolCode ca a).length+1 := by simp
    cases hb : a.1 with
    | false =>
      obtain ⟨t,ht,he⟩ := q'.correct a.2
      rw [hq.1,hq.2] at he
      refine ⟨1+17+(1+(1+1+t)),?_,?_⟩
      · have ht' := ht.trans (q'.bound.monotone hlen)
        simp only [TimeBound.eval_add,TimeBound.eval_numeral]
        omega
      · simp only [Bool.false_eq_true,↓reduceIte]
        exact Eval.seq hs (Eval.branchFalse (ls:=[]) (by simp only [both_first hfp,boolCode,hb]) (Eval.seq hd he))
    | true =>
      obtain ⟨t,ht,he⟩ := p'.correct a.2
      rw [hp.1,hp.2] at he
      refine ⟨1+17+(1+(1+1+t)),?_,?_⟩
      · have ht' := ht.trans (p'.bound.monotone hlen)
        simp only [TimeBound.eval_add,TimeBound.eval_numeral]
        omega
      · simp only [↓reduceIte]
        exact Eval.seq hs (Eval.branchTrue (ls:=[]) (by simp only [both_first hfp,boolCode,hb]) (Eval.seq hd he))
  · intro a
    have hlen : (ca a.2).length+1≤(pairCode boolCode ca a).length+1 := by simp
    have h₁ := (p'.size a.2).trans (p'.bound.monotone hlen)
    have h₂ := (q'.size a.2).trans (q'.bound.monotone hlen)
    simp only [TimeBound.eval_add,TimeBound.eval_numeral]
    split <;> omega

end Procedure
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

/-- Unary loop count. These symbols are explicitly popped by the loop body. -/
def unaryCode (n : ℕ) : List Bool := List.replicate n true
@[simp] lemma unaryCode_length (n : ℕ) : (unaryCode n).length=n := by simp [unaryCode]
@[simp] lemma unaryCode_zero : unaryCode 0=[] := rfl
@[simp] lemma unaryCode_succ (n : ℕ) : unaryCode (n+1)=true::unaryCode n := rfl

namespace Procedure
variable {A : Type} {ca : A → List Bool} {f : A → A}

def iterateProgram (p : Procedure ca ca f) : Program (p.Registers ⊕ Unit) :=
  .loop (Sum.inr ()) (.seq (p.program.rename Sum.inl) (.drop (Sum.inr ())))

lemma eval_iterateProgram (p : Procedure ca ca f) (hport : p.output=p.input)
    (n : ℕ) (a : A) (B : ℕ) (hb : ∀ i≤n, (ca (f^[i] a)).length≤B) :
    ∃ t≤n*(p.bound.eval (B+1)+3)+1,
    Eval (iterateProgram p) (both (Sum.inl p.input) (Sum.inr ()) (ca a) (unaryCode n))
      (single (Sum.inl p.input) (ca (f^[n] a))) t := by
  induction n generalizing a with
  | zero =>
    refine ⟨1,by simp,?_⟩
    simpa only [unaryCode_zero,both_nil_right (by simp : (Sum.inl p.input : p.Registers ⊕ Unit)≠Sum.inr ()),iterate_zero,id_eq,iterateProgram] using
      (Eval.whileNil (p:=.seq (p.program.rename Sum.inl) (.drop (Sum.inr ())))
        (show both (Sum.inl p.input) (Sum.inr ()) (ca a) [] (Sum.inr ())=[] by simp))
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := p.correct a
    have hsize := hb 0 (by omega)
    simp only [iterate_zero,id_eq] at hsize
    have hu' := hu.trans (p.bound.monotone (Nat.add_le_add_right hsize 1))
    have hb' : ∀ i≤n, (ca (f^[i] (f a))).length≤B := by
      intro i hi
      simpa only [iterate_succ_apply] using hb (i+1) (by omega)
    obtain ⟨v,hv,hev⟩ := ih (f a) hb'
    rw [hport] at he
    have he' := he.rename_both (Sum.inl : p.Registers → p.Registers ⊕ Unit) Sum.inl_injective
      (Sum.inr ()) (unaryCode (n+1)) (by intro k; simp)
    have hd : Eval (.drop (Sum.inr ()))
        (both (Sum.inl p.input) (Sum.inr ()) (ca (f a)) (unaryCode (n+1)))
        (both (Sum.inl p.input) (Sum.inr ()) (ca (f a)) (unaryCode n)) 1 := by
      simpa only [both,both_second,unaryCode_succ,List.tail_cons,update_self,update_idem] using
        Eval.drop (Sum.inr ()) (both (Sum.inl p.input) (Sum.inr ()) (ca (f a)) (unaryCode (n+1)))
    refine ⟨1+(1+u+1)+v,?_,?_⟩
    · nlinarith only [hu',hv]
    · have hh := Eval.whileCons (by simp :
        both (Sum.inl p.input) (Sum.inr ()) (ca a) (unaryCode (n+1)) (Sum.inr ())≠[])
        (Eval.seq he' hd) hev
      simpa only [iterateProgram,iterate_succ_apply] using hh

/-- Bounded iteration is compiled to a real finite loop. The semantic size
invariant is a proof obligation, not a loop oracle or added main hypothesis. -/
def iterate (p : Procedure ca ca f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (ca (f^[i] a)).length≤Q.eval ((pairCode unaryCode ca (n,a)).length+1)) :
    Procedure (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  let q := p.toPort
  let r : Procedure (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := {
    Registers := (q.Registers ⊕ Unit) ⊕ Unit
    finite := inferInstance
    decEq := inferInstance
    input := Sum.inl (Sum.inl q.input)
    output := Sum.inl (Sum.inl q.input)
    program := .seq (splitPair (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl q.input)) (Sum.inr ()))
      ((iterateProgram q).rename Sum.inl)
    bound := TimeBound.variable*(q.bound.comp (Q+1)+3)+7*TimeBound.variable+Q+12
    correct a := by
      obtain ⟨t,ht,he⟩ := eval_iterateProgram q rfl a.1 a.2
        (Q.eval ((pairCode unaryCode ca a).length+1)) (by simpa only [Prod.mk.eta] using hQ a.1 a.2)
      refine ⟨1+(7*a.1+10)+t,?_,?_⟩
      · have hn : a.1 ≤ (pairCode unaryCode ca a).length+1 := by simp; omega
        have ht' := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
        simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
          TimeBound.eval_variable,TimeBound.eval_comp]
        omega
      · have hs := eval_splitPair (tmp:=Sum.inr ()) (by simp : (Sum.inl (Sum.inr ()) : (q.Registers ⊕ Unit) ⊕ Unit)≠Sum.inl (Sum.inl q.input))
          (by simp) (by simp) (unaryCode a.1) (ca a.2)
        simp only [unaryCode_length] at hs
        rw [both_comm (by simp : (Sum.inl (Sum.inr ()) : (q.Registers ⊕ Unit) ⊕ Unit)≠Sum.inl (Sum.inl q.input))] at hs
        exact Eval.seq hs (by
          simpa only [extend_both Sum.inl Sum.inl_injective,
            extend_single Sum.inl Sum.inl_injective] using
            he.rename (Sum.inl : (q.Registers ⊕ Unit) → (q.Registers ⊕ Unit) ⊕ Unit) Sum.inl_injective (fun _ => []))
    size a := by
      have hs := hQ a.1 a.2 a.1 le_rfl
      simp only [Prod.mk.eta] at hs
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
          TimeBound.eval_variable,TimeBound.eval_comp]
      omega }
  exact r

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/Feasibility.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Feasible
variable {A B C D : Type} {ca : A → List Bool} {cb : B → List Bool}
  {cc : C → List Bool} {cd : D → List Bool} {f : A → B} {g : B → C}

theorem id (ca : A → List Bool) : Feasible ca ca _root_.id := ⟨Procedure.identity ca⟩
theorem const (ca : A → List Bool) (cb : B → List Bool) (b : B) :
    Feasible ca cb (fun _ => b) := ⟨Procedure.const ca cb b⟩
theorem comp (hg : Feasible cb cc g) (hf : Feasible ca cb f) : Feasible ca cc (g ∘ f) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨q.comp p⟩
theorem pair {f : A → B} {g : A → C} (hf : Feasible ca cb f) (hg : Feasible ca cc g) :
    Feasible ca (pairCode cb cc) (fun a => (f a,g a)) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.pair q⟩
theorem fst (ca : A → List Bool) (cb : B → List Bool) :
    Feasible (pairCode ca cb) ca Prod.fst := ⟨Procedure.fst ca cb⟩
theorem snd (ca : A → List Bool) (cb : B → List Bool) :
    Feasible (pairCode ca cb) cb Prod.snd := ⟨Procedure.snd ca cb⟩
theorem prodMap {f : A → B} {g : C → D} (hf : Feasible ca cb f) (hg : Feasible cc cd g) :
    Feasible (pairCode ca cc) (pairCode cb cd) (Prod.map f g) :=
  (hf.comp (fst ca cc)).pair (hg.comp (snd ca cc))
theorem recode {A' B' : Type} (hf : Feasible ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a,ca (e a)=ca' a) (ho : ∀ a,cb (f (e a))=cb' (f' a)) : Feasible ca' cb' f' := by
  obtain ⟨p⟩ := hf; exact ⟨p.recode ca' cb' f' e hi ho⟩
theorem of_eq {g : A → B} (hf : Feasible ca cb f) (h : ∀ a,f a=g a) : Feasible ca cb g := by
  have : f=g := funext h
  simpa only [this] using hf

theorem branch {f g : A → B} (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible (pairCode boolCode ca) cb (fun a => if a.1 then f a.2 else g a.2) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.branch q⟩
theorem cond {c : A → Bool} {f g : A → B} (hc : Feasible ca boolCode c)
    (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible ca cb (fun a => if c a then f a else g a) :=
  (hf.branch hg).comp (hc.pair (id ca))

theorem iterate {f : A → A} (hf : Feasible ca ca f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (ca (f^[i] a)).length≤Q.eval ((pairCode unaryCode ca (n,a)).length+1)) :
    Feasible (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  obtain ⟨p⟩ := hf; exact ⟨p.iterate Q hQ⟩

theorem appendWord : Feasible (pairCode _root_.id _root_.id) _root_.id
    (fun a : List Bool×List Bool => a.1++a.2) := ⟨Procedure.appendWord⟩
theorem reverseWord : Feasible _root_.id _root_.id (List.reverse : List Bool → List Bool) :=
  ⟨Procedure.reverseWord⟩

end Feasible
end RationalHitting.StackLanguage


namespace RationalHitting.TimeBound

def power (p : TimeBound) : ℕ → TimeBound
  | 0 => 1
  | n+1 => power p n*p
instance : Pow TimeBound ℕ := ⟨power⟩
@[simp] lemma eval_pow (p : TimeBound) (k n : ℕ) : (p^k).eval n=(p.eval n)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (p^k*p).eval n=(p.eval n)^(k+1)
    rw [eval_mul,ih,pow_succ]
end RationalHitting.TimeBound


namespace RationalHitting.StackLanguage
open Function

lemma add_bits_length (a b : ℕ) : (a+b).bits.length≤a.bits.length+b.bits.length := by
  have hh := wordValue_lt (addWord a.bits b.bits)
  simp only [addWord_value,wordValue_bits] at hh
  exact (by rw [Nat.size_eq_bits_len,Nat.size_le]; exact hh :
    (a+b).bits.length≤(addWord a.bits b.bits).length) |>.trans (addWord_length _ _)

lemma eval_normalize_single {K : Type} [DecidableEq K] {a tmp flag : K}
    (hat : a≠tmp) (haf : a≠flag) (htf : tmp≠flag) (w : List Bool) :
    ∃ t≤7*w.length+16, Eval (normalize a tmp flag) (single a w)
      (single a (wordValue w).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_normalize hat haf htf (single a w)
  have hx : update (update (update (single a w) a (normalizeWord w)) tmp []) flag []=
      single a (wordValue w).bits := by
    funext k
    by_cases ha : k=a <;> by_cases ht : k=tmp <;> by_cases hf : k=flag <;>
      simp_all [single]
  rw [single_self,hx] at he
  refine ⟨t,?_,he⟩
  simpa [hat.symm,haf.symm] using ht

def addClean : Program (Fin 5) := .seq (add 0 1 2 3 4) (normalize 0 3 4)
lemma eval_addClean (a b : ℕ) : ∃ t≤50*(a.bits.length+b.bits.length+1)^2,
    Eval addClean (both (0 : Fin 5) 1 a.bits b.bits) (single 0 (a+b).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_add (a:=(0 : Fin 5)) (b:=1) (out:=2) (tmp:=3) (flag:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (both 0 1 a.bits b.bits)
  have hx : update (update (update (update (update (both (0 : Fin 5) 1 a.bits b.bits)
      0 (addWord a.bits b.bits)) 1 []) 2 []) 3 []) 4 []=single 0 (addWord a.bits b.bits) := by
    funext k; fin_cases k <;> simp [single,both]
  simp only [both_first (by decide : (0 : Fin 5)≠1),both_second,hx] at he
  obtain ⟨u,hu,he'⟩ := eval_normalize_single (a:=(0 : Fin 5)) (tmp:=3) (flag:=4)
    (by decide) (by decide) (by decide) (addWord a.bits b.bits)
  simp only [addWord_value,wordValue_bits] at he'
  refine ⟨1+t+u,?_,Eval.seq he he'⟩
  have hl := addWord_length a.bits b.bits
  simp [both,single] at ht
  nlinarith only [ht,hu,hl,Nat.zero_le (a.bits.length^2),Nat.zero_le (b.bits.length^2)]

namespace Procedure

def binaryAdd : Procedure (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  fromBinary addClean 0 1 0 (by decide) (50*TimeBound.variable^2)
    (by intro a b; simpa using eval_addClean a b) (by
      intro a b
      have h := add_bits_length a b
      simp
      nlinarith only [h,Nat.zero_le ((a.bits.length+b.bits.length)^2)])

def binaryMul : Procedure (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  fromBinary multiplyClean 0 1 0 (by decide) (200*(TimeBound.variable+1)^4)
    (by
      intro a b
      obtain ⟨t,ht,he⟩ := eval_multiplyClean (both (0 : Fin 8) 1 a.bits b.bits)
        (by intro k hk; simp [both,single,show k≠0 by omega,show k≠1 by omega])
        (a.bits.length+b.bits.length+1) (by simp; omega) (by simp; omega)
      have hx : update (update (both (0 : Fin 8) 1 a.bits b.bits) 0 (a*b).bits) 1 []=
          single 0 (a*b).bits := by funext k; by_cases h0 : k=0 <;> by_cases h1 : k=1 <;> simp_all [both,single]
      simp only [both_first (by decide : (0 : Fin 8)≠1),both_second,wordValue_bits,hx] at he
      exact ⟨t,ht,he⟩)
    (by
      intro a b
      have hl : (a*b).bits.length≤a.bits.length+b.bits.length := by
        simpa only [wordValue_bits] using product_bits_length a.bits b.bits
      have hpow : a.bits.length+b.bits.length+2≤(a.bits.length+b.bits.length+2)^4 :=
        Nat.le_self_pow (by omega) _
      simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_pow,
        TimeBound.eval_add,TimeBound.eval_variable,]
      simp only [Nat.add_assoc, show (1:ℕ)+1=2 from rfl] at hpow ⊢
      omega)

end Procedure
namespace Feasible

theorem binaryAdd : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  ⟨Procedure.binaryAdd⟩
theorem binaryMul : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  ⟨Procedure.binaryMul⟩

theorem unaryAdd : Feasible (pairCode unaryCode unaryCode) unaryCode (fun a => a.1+a.2) := by
  exact appendWord.recode _ _ _ (fun a => (unaryCode a.1,unaryCode a.2))
    (by intro a; rfl) (by intro a; simp only [unaryCode,id_eq,List.replicate_append_replicate])

end Feasible
end RationalHitting.StackLanguage

end OAI

end

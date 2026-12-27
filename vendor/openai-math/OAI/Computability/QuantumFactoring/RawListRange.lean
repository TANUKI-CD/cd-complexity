-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Computability.QuantumFactoring.WordResize

-- OAI/Computability/QuantumFactoring/ModularMultiply.lean
section

namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring.BitArithmetic
open BooleanNetwork

/-- Full double-width product followed by full double-width remainder, with no
word overflow. The narrow remainder is valid because the modulus is a word. -/
def mulMod {n w : ℕ} (a b m : BooleanNetwork n w) : BooleanNetwork n w :=
  let p := ((a.comp (padRight w w)).pair (b.comp (padRight w w))).comp (mul (w+w))
  ((p.pair (m.comp (padRight w w))).comp (mod (w+w))).rewire (Fin.castAdd w)

lemma mulMod_count {n w : ℕ} (a b m : BooleanNetwork n w) :
    (mulMod a b m).net.count ≤
      a.net.count + b.net.count + m.net.count + (1224*w*w+143*w+12) := by
  have h₁ := mul_count (w+w)
  have h₂ := mod_count (w+w)
  simp only [mulMod, count_rewire, count_comp, count_pair, count_padRight]
  nlinarith

lemma mulMod_word {n w : ℕ} (a b m : BooleanNetwork n w) (x : Basis n)
    (hm : 0 < (bitsValue (m.eval x)).toNat) :
    (bitsValue ((mulMod a b m).eval x)).toNat =
      (bitsValue (a.eval x)).toNat * (bitsValue (b.eval x)).toNat %
        (bitsValue (m.eval x)).toNat := by
  simp only [mulMod, eval_rewire, eval_comp, eval_pair]
  rw [bitsValue_take, mod_word, BitVec.toNat_setWidth, BitVec.toNat_umod,
    mul_word, BitVec.toNat_mul]
  simp only [padRight_word, setWidth_toNat_of_le (by omega : w ≤ w+w)]
  have hp : (bitsValue (a.eval x)).toNat * (bitsValue (b.eval x)).toNat < 2^(w+w) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (bitsValue (a.eval x)).isLt
      (bitsValue (b.eval x)).isLt
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt]
  exact (Nat.mod_lt _ hm).trans (bitsValue (m.eval x)).isLt

/-- A word mux shares previously computed word outputs via fanout; it does not
recompute the operand circuit separately at every bit. -/
def wordMux {n w : ℕ} (c : BooleanNetwork n 1) (a b : BooleanNetwork n w) :
    BooleanNetwork n w :=
  ((c.pair a).pair b).comp (vector (fun i =>
    mux (bit ⟨0,by omega⟩) (bit ⟨1+i.val,by omega⟩)
      (bit ⟨1+w+i.val,by omega⟩)))

lemma wordMux_eval {n w : ℕ} (c : BooleanNetwork n 1) (a b : BooleanNetwork n w)
    (x : Basis n) :
    (wordMux c a b).eval x = if c.eval x 0 then a.eval x else b.eval x := by
  funext i
  simp only [wordMux, eval_comp, eval_vector, eval_mux, eval_bit, eval_pair]
  have h₀ : (⟨0,by omega⟩ : Fin (1+w+w)) = (Fin.castAdd w ((0 : Fin 1).castAdd w)) := rfl
  have h₁ : (⟨1+i.val,by omega⟩ : Fin (1+w+w)) = (Fin.natAdd 1 i).castAdd w := rfl
  have h₂ : (⟨1+w+i.val,by omega⟩ : Fin (1+w+w)) = Fin.natAdd (1+w) i := rfl
  simp only [h₀,h₁,h₂,Fin.append_left,Fin.append_right]
  split <;> rfl

lemma wordMux_count {n w : ℕ} (c : BooleanNetwork n 1) (a b : BooleanNetwork n w) :
    (wordMux c a b).net.count = c.net.count+a.net.count+b.net.count+7*w := by
  simp [wordMux, count_comp, count_pair, Nat.mul_comm]

end ExactQuantumFactoring.BitArithmetic


end

end OAI

end

-- OAI/Computability/QuantumFactoring/ArithmeticPredicates.lean
section

namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring.BitArithmetic
open Std.Sat Std.Tactic.BVDecide
open AIGCompiler BooleanNetwork

def ult (w : ℕ) : BooleanNetwork (w+w) 1 :=
  let r := BVPred.mkUlt (inputs (w+w)).1 (binaryInputs w)
  compile r.aig (fun _ => r.ref)

lemma ult_correct (w : ℕ) (a b : Basis w) :
    (ult w).eval (Fin.append a b) 0 =
      decide ((bitsValue a).toNat < (bitsValue b).toNat) := by
  rw [ult,compile_correct]
  have h := BVPred.mkUlt_denote_eq (inputs (w+w)).1
    (leftWord (Fin.append a b)) (rightWord (Fin.append a b))
    (binaryInputs w) (Fin.append a b) (binaryInputs_left w _) (binaryInputs_right w _)
  simpa only [leftWord_append,rightWord_append,BitVec.ult] using h

lemma ult_count (w : ℕ) : (ult w).net.count ≤ 48*w+8 := by
  have h := compile_count (BVPred.mkUlt (inputs (w+w)).1 (binaryInputs w)).aig
    (m := 1) (fun _ => (BVPred.mkUlt (inputs (w+w)).1 (binaryInputs w)).ref)
  have hs := AIGBounds.ult_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [ult]
  omega

def wordLt {n w : ℕ} (a b : BooleanNetwork n w) : BooleanNetwork n 1 :=
  (a.pair b).comp (ult w)

lemma wordLt_eval {n w : ℕ} (a b : BooleanNetwork n w) (x : Basis n) :
    (wordLt a b).eval x 0 = decide ((bitsValue (a.eval x)).toNat < (bitsValue (b.eval x)).toNat) := by
  rw [wordLt,eval_comp,eval_pair,ult_correct]

lemma wordLt_count {n w : ℕ} (a b : BooleanNetwork n w) :
    (wordLt a b).net.count ≤ a.net.count+b.net.count+48*w+8 := by
  simp only [wordLt,count_comp,count_pair]
  have := ult_count w
  omega

def wordLe {n w : ℕ} (a b : BooleanNetwork n w) : BooleanNetwork n 1 :=
  (wordLt b a).bnot

lemma wordLe_eval {n w : ℕ} (a b : BooleanNetwork n w) (x : Basis n) :
    (wordLe a b).eval x 0 = decide ((bitsValue (a.eval x)).toNat ≤ (bitsValue (b.eval x)).toNat) := by
  rw [wordLe,eval_bnot,wordLt_eval]
  by_cases h : (bitsValue (a.eval x)).toNat ≤ (bitsValue (b.eval x)).toNat
  · simp [h,Nat.not_lt.mpr h]
  · simp [h,Nat.lt_of_not_ge h]

lemma wordLe_count {n w : ℕ} (a b : BooleanNetwork n w) :
    (wordLe a b).net.count ≤ a.net.count+b.net.count+48*w+9 := by
  simp only [wordLe,count_bnot]
  have := wordLt_count b a
  omega

def wordEq (w : ℕ) : BooleanNetwork (w+w) 1 :=
  ((ult w).bor (((select (Fin.addCases (Fin.natAdd w) (Fin.castAdd w))).comp (ult w)))).bnot

lemma wordEq_eval (w : ℕ) (a b : Basis w) :
    (wordEq w).eval (Fin.append a b) 0 = decide (bitsValue a = bitsValue b) := by
  have he : (select (Fin.addCases (Fin.natAdd w) (Fin.castAdd w))).eval (Fin.append a b) =
      Fin.append b a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [eval_select,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
        Fin.append_left,Fin.append_right]
  rw [wordEq,eval_bnot,eval_bor,eval_comp,he,ult_correct,ult_correct]
  have hh : bitsValue a = bitsValue b ↔ (bitsValue a).toNat=(bitsValue b).toNat := by
    constructor
    · exact congrArg BitVec.toNat
    · exact BitVec.eq_of_toNat_eq
  simp only [hh]
  cases h₁ : decide ((bitsValue a).toNat < (bitsValue b).toNat) <;>
    cases h₂ : decide ((bitsValue b).toNat < (bitsValue a).toNat) <;>
    simp_all <;> omega

lemma wordEq_count (w : ℕ) : (wordEq w).net.count ≤ 96*w+21 := by
  simp only [wordEq,count_bnot,count_bor,count_comp,count_select,zero_add]
  have := ult_count w
  omega

/-- Static natural exponent, with retained accumulator and no repeated
construction of earlier expressions. This circuit has O(e w²) Boolean nodes. -/
def staticPowerStep (w : ℕ) : BooleanNetwork (w+w) (w+w) :=
  (select (Fin.castAdd w)).pair (mul w)

def staticPower (w e : ℕ) : BooleanNetwork w w :=
  ((select id).pair (wordConstant (BitVec.ofNat w 1))).comp
    (((staticPowerStep w).iterate e).rewire (Fin.natAdd w))

lemma staticPowerStep_eval (w : ℕ) (a b : Basis w) :
    (staticPowerStep w).eval (Fin.append a b) =
      Fin.append a ((mul w).eval (Fin.append a b)) := by
  simp only [staticPowerStep,eval_pair,eval_select]
  congr 1
  funext i
  exact Fin.append_left a b i

lemma staticPower_iterate (w e : ℕ) (a b : Basis w) :
    ∃ z : Basis w,
      ((staticPowerStep w).iterate e).eval (Fin.append a b) = Fin.append a z ∧
      bitsValue z = bitsValue a^e * bitsValue b := by
  induction e generalizing b with
  | zero => refine ⟨b,?_,?_⟩ <;> simp [eval_iterate]
  | succ e ih =>
    rw [eval_iterate,Function.iterate_succ_apply,staticPowerStep_eval]
    have h := ih ((mul w).eval (Fin.append a b))
    rw [eval_iterate] at h
    obtain ⟨z,hz,hv⟩ := h
    refine ⟨z,hz,?_⟩
    rw [hv,mul_word,pow_succ]
    exact (mul_assoc _ _ _).symm

lemma staticPower_eval (w e : ℕ) (a : Basis w) :
    bitsValue ((staticPower w e).eval a) = bitsValue a^e := by
  simp only [staticPower,eval_comp,eval_pair,eval_select,Function.comp_id,eval_rewire]
  obtain ⟨z,hz,hv⟩ := staticPower_iterate w e a ((wordConstant (BitVec.ofNat w 1)).eval a)
  rw [hz]
  have he : Fin.append a z ∘ Fin.natAdd w = z := by funext i; exact Fin.append_right _ _ i
  rw [he,hv,wordConstant_eval]
  simp

lemma staticPower_count (w e : ℕ) : (staticPower w e).net.count ≤
    w+e*(90*w*w+14*w+6) := by
  simp only [staticPower,count_comp,count_pair,count_select,wordConstant_count,zero_add,
    count_rewire,count_iterate,staticPowerStep]
  have h := mul_count w
  exact Nat.add_le_add_left (Nat.mul_le_mul_left e h) w

end ExactQuantumFactoring.BitArithmetic


end

end OAI

end

-- OAI/Computability/QuantumFactoring/BitNumbers.lean
section

namespace OAI

section
open scoped BigOperators


namespace ExactQuantumFactoring
open scoped BigOperators

lemma bitsValue_toNat {b : ℕ} (x : Fin b → Bool) :
    (bitsValue x).toNat = ∑ i : Fin b, 2^i.val*(x i).toNat := by
  induction b with
  | zero => simp [bitsValue]
  | succ b ih =>
    rw [bitsValue, BitVec.toNat_cons', Nat.shiftLeft_eq, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    ring

lemma bitsValue_ofFn {b : ℕ} (v : Fin (2^b)) :
    (bitsValue (fun i : Fin b => v.val.testBit i.val)).toNat = v.val := by
  have he : (fun i : Fin b => v.val.testBit i.val) =
      (fun i : Fin b => (BitVec.ofNat b v.val).getLsbD i.val) := by simp
  rw [he, bitsValue_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

end ExactQuantumFactoring


end

end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackPrograms.lean
section

namespace OAI



section

/-! A literal finite Boolean-stack compiler for circuit descriptions.
Branches inspect and consume one symbol, not an entire encoded word.
Operational derivations below count actual finite-state TM2 transitions.
-/
namespace ExactQuantumFactoring.BitStackProgram
open Turing.TM2 StateTransition

inductive Program (K : Type) where
  | skip
  | push (k : K) (b : Bool)
  | seq (p q : Program K)
  | cases (k : K) (nil ff tt : Program K)
  | loop (k : K) (ff tt : Program K)

def Node {K : Type} : Program K → Type
  | .skip | .push _ _ => Unit
  | .seq p q => Node p ⊕ Node q
  | .cases _ a b c => Unit ⊕ (Node a ⊕ (Node b ⊕ Node c))
  | .loop _ b c => Unit ⊕ (Node b ⊕ Node c)

noncomputable instance nodeFintype {K : Type} (p : Program K) : Fintype (Node p) := by
  induction p with
  | skip => exact inferInstanceAs (Fintype Unit)
  | push => exact inferInstanceAs (Fintype Unit)
  | seq p q hp hq => letI := hp; letI := hq; exact inferInstanceAs (Fintype (Node p ⊕ Node q))
  | cases k a b c ha hb hc =>
    letI := ha; letI := hb; letI := hc
    exact inferInstanceAs (Fintype (Unit ⊕ (Node a ⊕ (Node b ⊕ Node c))))
  | loop k b c hb hc =>
    letI := hb; letI := hc
    exact inferInstanceAs (Fintype (Unit ⊕ (Node b ⊕ Node c)))

def entry {K : Type} : (p : Program K) → Node p
  | .skip | .push _ _ => ()
  | .seq p _ => .inl (entry p)
  | .cases _ _ _ _ | .loop _ _ _ => .inl ()

abbrev Store (K : Type) := K → List Bool
abbrev Config (K Λ : Type) := Cfg (fun _ : K => Bool) Λ (Option Bool)
def configured {K Λ : Type} (l : Λ) (s : Store K) : Config K Λ := ⟨some l,none,s⟩
def jump {K Λ : Type} (l : Λ) : Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .load (fun _ => none) (.goto (fun _ => l))
def dispatch {K Λ : Type} (k : K) (nil ff tt : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop k (fun _ b => b) (.branch Option.isSome
    (.branch (fun b => b.getD false) (jump tt) (jump ff)) (jump nil))

def statement {K Λ : Type} : (p : Program K) → Λ → (Node p → Λ) → Node p →
    Stmt (fun _ : K => Bool) Λ (Option Bool)
  | .skip,e,_,_ => jump e
  | .push k b,e,_,_ => .push k (fun _ => b) (jump e)
  | .seq p q,_e,w,.inl i => statement p (w (.inr (entry q))) (w ∘ Sum.inl) i
  | .seq _ q,e,w,.inr i => statement q e (w ∘ Sum.inr) i
  | .cases k a b c,_,w,.inl _ => dispatch k
      (w (.inr (.inl (entry a)))) (w (.inr (.inr (.inl (entry b)))))
      (w (.inr (.inr (.inr (entry c)))))
  | .cases _ a _ _,e,w,.inr (.inl i) => statement a e (w ∘ Sum.inr ∘ Sum.inl) i
  | .cases _ _ b _,e,w,.inr (.inr (.inl i)) =>
      statement b e (w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) i
  | .cases _ _ _ c,e,w,.inr (.inr (.inr i)) =>
      statement c e (w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) i
  | .loop k b c,e,w,.inl _ => dispatch k e
      (w (.inr (.inl (entry b)))) (w (.inr (.inr (entry c))))
  | .loop _ b _,_,w,.inr (.inl i) =>
      statement b (w (.inl ())) (w ∘ Sum.inr ∘ Sum.inl) i
  | .loop _ _ c,_,w,.inr (.inr i) =>
      statement c (w (.inl ())) (w ∘ Sum.inr ∘ Sum.inr) i

inductive Runs {K : Type} [DecidableEq K] : Program K → Store K → Store K → ℕ → Prop
  | skip (s) : Runs .skip s s 1
  | push (s) (k) (b) : Runs (.push k b) s (Function.update s k (b :: s k)) 1
  | seq {p q s t u a b} : Runs p s t a → Runs q t u b → Runs (.seq p q) s u (b+a)
  | cases_nil {k p q r s t a} : s k=[] → Runs p s t a → Runs (.cases k p q r) s t (a+1)
  | cases_false {k p q r s t xs a} : s k=false::xs →
      Runs q (Function.update s k xs) t a → Runs (.cases k p q r) s t (a+1)
  | cases_true {k p q r s t xs a} : s k=true::xs →
      Runs r (Function.update s k xs) t a → Runs (.cases k p q r) s t (a+1)
  | loop_nil {k p q s} : s k=[] → Runs (.loop k p q) s s 1
  | loop_false {k p q s t u xs a b} : s k=false::xs →
      Runs p (Function.update s k xs) t a → Runs (.loop k p q) t u b →
      Runs (.loop k p q) s u (b+a+1)
  | loop_true {k p q s t u xs a b} : s k=true::xs →
      Runs q (Function.update s k xs) t a → Runs (.loop k p q) t u b →
      Runs (.loop k p q) s u (b+a+1)

lemma iterate_step {α : Type*} (f : α → Option α) (a b : α) (h : f a=some b) :
    (flip bind f)^[1] (some a) = some b := h
lemma iterate_comp {α : Type*} (f : α → Option α) (a b c : α) (k l : ℕ)
    (h : (flip bind f)^[k] (some a)=some b)
    (g : (flip bind f)^[l] (some b)=some c) :
    (flip bind f)^[l+k] (some a)=some c := by
  rw [Function.iterate_add_apply,h,g]

lemma dispatch_nil {K Λ : Type} [DecidableEq K] (s : Store K) (k : K) (a b c : Λ)
    (hs : s k=[]) : stepAux (dispatch k a b c) none s = configured a s := by
  simp only [dispatch,stepAux,hs,List.head?_nil,List.tail_nil,Option.isSome_none,
    Bool.cond_false,jump]
  rw [← hs,Function.update_eq_self]
  rfl
lemma dispatch_false {K Λ : Type} [DecidableEq K] (s : Store K) (k : K) (a b c : Λ)
    (xs : List Bool) (hs : s k=false::xs) :
    stepAux (dispatch k a b c) none s = configured b (Function.update s k xs) := by
  simp only [dispatch,stepAux,hs,List.head?_cons,List.tail_cons,Option.isSome_some,
    Bool.cond_true,Option.getD_some,Bool.cond_false,jump]
  rfl
lemma dispatch_true {K Λ : Type} [DecidableEq K] (s : Store K) (k : K) (a b c : Λ)
    (xs : List Bool) (hs : s k=true::xs) :
    stepAux (dispatch k a b c) none s = configured c (Function.update s k xs) := by
  simp only [dispatch,stepAux,hs,List.head?_cons,List.tail_cons,Option.isSome_some,
    Bool.cond_true,Option.getD_some,jump]
  rfl

theorem compile_runs {K : Type} [DecidableEq K] {p : Program K}
    {s t : Store K} {c : ℕ} (h : Runs p s t c) :
    ∀ {Λ : Type} (e : Λ) (w : Node p → Λ)
      (M : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)),
      (∀ i, M (w i) = statement p e w i) →
      (flip bind (step M))^[c] (some (configured (w (entry p)) s)) = some (configured e t) := by
  induction h with
  | skip s =>
    intro Λ e w M hM
    apply iterate_step
    change some (stepAux (M (w ())) none s) = _
    rw [hM ()]
    rfl
  | push s k b =>
    intro Λ e w M hM
    apply iterate_step
    change some (stepAux (M (w ())) none s) = _
    rw [hM ()]
    rfl
  | @seq p q s t u a b hp hq ihp ihq =>
    intro Λ e w M hM
    apply iterate_comp (step M) _ (configured (w (.inr (entry q))) t) _ a b
    · exact ihp _ _ M (fun i => hM (.inl i))
    · exact ihq _ _ M (fun i => hM (.inr i))
  | @cases_nil k p q r s t a hs hp ih =>
    intro Λ e w M hM
    apply iterate_comp (step M) _ (configured (w (.inr (.inl (entry p)))) s) _ 1 a
    · apply iterate_step
      change some (stepAux (M (w (.inl ()))) none s) = _
      rw [hM (.inl ()),statement,dispatch_nil _ _ _ _ _ hs]
    · exact ih _ _ M (fun i => hM (.inr (.inl i)))
  | @cases_false k p q r s t xs a hs hp ih =>
    intro Λ e w M hM
    apply iterate_comp (step M) _ (configured (w (.inr (.inr (.inl (entry q)))))
      (Function.update s k xs)) _ 1 a
    · apply iterate_step
      change some (stepAux (M (w (.inl ()))) none s) = _
      rw [hM (.inl ()),statement,dispatch_false _ _ _ _ _ _ hs]
    · exact ih _ _ M (fun i => hM (.inr (.inr (.inl i))))
  | @cases_true k p q r s t xs a hs hp ih =>
    intro Λ e w M hM
    apply iterate_comp (step M) _ (configured (w (.inr (.inr (.inr (entry r)))))
      (Function.update s k xs)) _ 1 a
    · apply iterate_step
      change some (stepAux (M (w (.inl ()))) none s) = _
      rw [hM (.inl ()),statement,dispatch_true _ _ _ _ _ _ hs]
    · exact ih _ _ M (fun i => hM (.inr (.inr (.inr i))))
  | @loop_nil k p q s hs =>
    intro Λ e w M hM
    apply iterate_step
    change some (stepAux (M (w (.inl ()))) none s) = _
    rw [hM (.inl ()),statement,dispatch_nil _ _ _ _ _ hs]
  | @loop_false k p q s t u xs a b hs hp hq ihp ihq =>
    intro Λ e w M hM
    apply iterate_comp (step M) _ (configured (w (.inr (.inl (entry p))))
      (Function.update s k xs)) _ 1 (b+a)
    · apply iterate_step
      change some (stepAux (M (w (.inl ()))) none s) = _
      rw [hM (.inl ()),statement,dispatch_false _ _ _ _ _ _ hs]
    · apply iterate_comp (step M) _ (configured (w (.inl ())) t) _ a b
      · exact ihp _ _ M (fun i => hM (.inr (.inl i)))
      · exact ihq _ _ M hM
  | @loop_true k p q s t u xs a b hs hp hq ihp ihq =>
    intro Λ e w M hM
    apply iterate_comp (step M) _ (configured (w (.inr (.inr (entry q))))
      (Function.update s k xs)) _ 1 (b+a)
    · apply iterate_step
      change some (stepAux (M (w (.inl ()))) none s) = _
      rw [hM (.inl ()),statement,dispatch_true _ _ _ _ _ _ hs]
    · apply iterate_comp (step M) _ (configured (w (.inl ())) t) _ a b
      · exact ihp _ _ M (fun i => hM (.inr (.inr i)))
      · exact ihq _ _ M hM

noncomputable def machine {K : Type} [Fintype K] [DecidableEq K] (input output : K) (p : Program K) :
    Turing.FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ _ := Bool
  Λ := Option (Node p)
  main := some (entry p)
  σ := Option Bool
  initialState := none
  m
    | none => .halt
    | some i => statement p none some i

lemma machine_alphabets_finite {K : Type} [Fintype K] [DecidableEq K]
    (input output : K) (p : Program K) : ∀ k, Finite ((machine input output p).Γ k) :=
  fun _ => (inferInstance : Finite Bool)

def singletonStore {K : Type} [DecidableEq K] (k : K) (v : List Bool) : Store K :=
  Function.update (fun _ => []) k v

noncomputable def machine_outputs {K : Type} [Fintype K] [DecidableEq K]
    (input output : K) (p : Program K) (s t : List Bool) (c : ℕ)
    (h : Runs p (singletonStore input s) (singletonStore output t) c) :
    Turing.TM2OutputsInTime (machine input output p) s (some t) (c+1) := by
  let tm := machine input output p
  have hi : Turing.initList tm s = configured (some (entry p)) (singletonStore input s) := by
    change Turing.initList (machine input output p) s = _
    unfold machine Turing.initList configured singletonStore
    congr 1
    funext k
    by_cases hk : k=input
    · subst k; simp
    · simp [hk,Function.update]
  have hf : Turing.haltList tm t =
      (⟨none,none,singletonStore output t⟩ : Config K (Option (Node p))) := by
    change Turing.haltList (machine input output p) t = _
    unfold machine Turing.haltList singletonStore
    congr 1
    funext k
    by_cases hk : k=output
    · subst k; simp
    · simp [hk,Function.update]
  have hr := compile_runs h (none : Option (Node p)) some tm.m (fun _ => rfl)
  refine ⟨⟨c+1,?_⟩,le_rfl⟩
  change (flip bind (step tm.m))^[c+1] (some (Turing.initList tm s)) =
    some (Turing.haltList tm t)
  rw [hi,hf]
  have hend : step tm.m (configured (none : Option (Node p)) (singletonStore output t)) =
      some (⟨none,none,singletonStore output t⟩ : Config K (Option (Node p))) := rfl
  rw [Nat.add_comm c 1]
  exact iterate_comp (step tm.m) _ _ _ c 1 hr (iterate_step _ _ _ hend)
end ExactQuantumFactoring.BitStackProgram

end



end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackProcedures.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {K : Type} [DecidableEq K]

lemma Runs.length_le {p : Program K} {s t : Store K} {c : ℕ} (h : Runs p s t c) (k : K) :
    (t k).length ≤ (s k).length+c := by
  induction h with
  | skip s => omega
  | push s a b =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self,List.length_cons]; omega
    · simp only [Function.update_of_ne hk]; omega
  | seq hp hq ip iq => omega
  | cases_nil hs hr ih => omega
  | @cases_false a p q r s t xs c hs hr ih =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self] at ih; rw [hs,List.length_cons]; omega
    · simp only [Function.update_of_ne hk] at ih; omega
  | @cases_true a p q r s t xs c hs hr ih =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self] at ih; rw [hs,List.length_cons]; omega
    · simp only [Function.update_of_ne hk] at ih; omega
  | loop_nil hs => omega
  | @loop_false a p q s t u xs c d hs hp hq ip iq =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self] at ip; rw [hs,List.length_cons]; omega
    · simp only [Function.update_of_ne hk] at ip; omega
  | @loop_true a p q s t u xs c d hs hp hq ip iq =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self] at ip; rw [hs,List.length_cons]; omega
    · simp only [Function.update_of_ne hk] at ip; omega

/-- A completely explicit finite-state Boolean-stack subroutine, with the
same clean input/output convention as the frozen TM2 uniformity target. -/
structure Procedure {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) where
  K : Type
  finiteK : Fintype K
  decideK : DecidableEq K
  input : K
  output : K
  program : Program K
  bound : Polynomial ℕ
  runs : ∀ a, ∃ c, c ≤ bound.eval (ea a).length ∧
    @Runs K decideK program (@singletonStore K decideK input (ea a)) (@singletonStore K decideK output (eb (f a))) c

attribute [instance] Procedure.finiteK Procedure.decideK
namespace Procedure
variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}

lemma output_length_le (p : Procedure ea eb f) (a : α) :
    (eb (f a)).length ≤ (ea a).length+p.bound.eval (ea a).length := by
  obtain ⟨c,hc,hr⟩ := p.runs a
  have h := hr.length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases he : p.output=p.input
  · simp only [he,Function.update_self] at h; omega
  · simp only [Function.update_of_ne he,List.length_nil,Nat.zero_add] at h; omega

noncomputable def toTM2 (p : Procedure ea eb f) : Turing.TM2ComputableInPolyTime ea eb f where
  tm := machine p.input p.output p.program
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := p.bound+1
  outputsFun a := by
    classical
    let c := Classical.choose (p.runs a)
    have hc := (Classical.choose_spec (p.runs a)).1
    have hr := (Classical.choose_spec (p.runs a)).2
    have h := machine_outputs p.input p.output p.program (ea a) (eb (f a)) c hr
    have ht : Turing.TM2OutputsInTime (machine p.input p.output p.program)
        (ea a) (some (eb (f a))) (p.bound.eval (ea a).length+1) :=
      ⟨h.1, h.2.trans (Nat.add_le_add_right hc 1)⟩
    convert ht using 1
    simp only [Polynomial.eval_add,Polynomial.eval_one]
    congr 1
    · exact List.map_id _
    · congr 1
      exact List.map_id _

lemma toTM2_finite (p : Procedure ea eb f) : ∀ k, Finite (p.toTM2.tm.Γ k) :=
  machine_alphabets_finite _ _ _
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackLists.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {K : Type} [DecidableEq K]

/-- Reverse one stack onto another, preserving all symbols. -/
def reverseMove (a b : K) : Program K := .loop a (.push b false) (.push b true)
def clear (a : K) : Program K := .loop a .skip .skip

def duplicateReverse (a b t : K) : Program K :=
  .seq (.loop a (.seq (.push b false) (.push t false))
    (.seq (.push b true) (.push t true))) (reverseMove t a)

lemma update_comm (s : Store K) (a b : K) (x y : List Bool) (hab : a≠b) :
    Function.update (Function.update s a x) b y =
      Function.update (Function.update s b y) a x := by
  funext k
  by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [Function.update]

lemma clear_runs (a : K) (s : Store K) :
    Runs (clear a) s (Function.update s a []) (2*(s a).length+1) := by
  generalize hs : s a=xs at *
  induction xs generalizing s with
  | nil =>
    have he : Function.update s a []=s := by rw [←hs,Function.update_eq_self]
    rw [he]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    have ht : Function.update s a xs a=xs := by simp
    have hh := ih (Function.update s a xs) ht
    cases x
    · have hr := Runs.loop_false hs (Runs.skip (Function.update s a xs)) hh
      convert hr using 1 <;> first | rfl | simp only [Function.update_idem]
    · have hr := Runs.loop_true hs (Runs.skip (Function.update s a xs)) hh
      convert hr using 1 <;> first | rfl | simp only [Function.update_idem]

lemma reverseMove_runs (a b : K) (hab : a≠b) (s : Store K) :
    Runs (reverseMove a b) s
      (Function.update (Function.update s a []) b ((s a).reverse++s b))
      (2*(s a).length+1) := by
  generalize hs : s a=xs at *
  induction xs generalizing s with
  | nil =>
    have he : Function.update (Function.update s a []) b ([].reverse++s b)=s := by
      rw [List.reverse_nil,List.nil_append,←hs,Function.update_eq_self,Function.update_eq_self]
    rw [he]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let t := Function.update s a xs
    let u := Function.update t b (x::t b)
    have hua : u a=xs := by simp [u,t,hab]
    have htail := ih u hua
    have body : Runs (.push b x) t u 1 := Runs.push _ _ _
    have hr : Runs (reverseMove a b) s
        (Function.update (Function.update u a []) b (xs.reverse++u b)) (2*xs.length+1+1+1) := by
      cases x
      · exact Runs.loop_false (a:=1) (b:=2*xs.length+1) hs body htail
      · exact Runs.loop_true (a:=1) (b:=2*xs.length+1) hs body htail
    convert hr using 1
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;>
      simp_all [u,t,Function.update,List.reverse_cons,List.append_assoc]

lemma duplicateReverse_loop_runs (a b t : K) (hab : a≠b) (hat : a≠t) (hbt : b≠t)
    (s : Store K) :
    Runs (.loop a (.seq (.push b false) (.push t false))
      (.seq (.push b true) (.push t true))) s
      (Function.update (Function.update (Function.update s a []) b ((s a).reverse++s b))
        t ((s a).reverse++s t)) (3*(s a).length+1) := by
  generalize hs : s a=xs at *
  induction xs generalizing s with
  | nil =>
    have he : Function.update (Function.update (Function.update s a []) b ([].reverse++s b))
        t ([].reverse++s t)=s := by
      rw [List.reverse_nil,List.nil_append,List.nil_append,←hs,Function.update_eq_self,
        Function.update_eq_self,Function.update_eq_self]
    rw [he]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let u := Function.update s a xs
    let w := Function.update u b (x::u b)
    let v := Function.update w t (x::w t)
    have hva : v a=xs := by simp [v,w,u,hab,hat]
    have htail := ih v hva
    have body : Runs (.seq (.push b x) (.push t x)) u v 2 :=
      Runs.seq (Runs.push _ _ _) (Runs.push _ _ _)
    have hr : Runs (.loop a (.seq (.push b false) (.push t false))
      (.seq (.push b true) (.push t true))) s
      (Function.update (Function.update (Function.update v a []) b (xs.reverse++v b))
        t (xs.reverse++v t)) (3*xs.length+1+2+1) := by
      cases x
      · exact Runs.loop_false (a:=2) (b:=3*xs.length+1) hs body htail
      · exact Runs.loop_true (a:=2) (b:=3*xs.length+1) hs body htail
    convert hr using 1
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht : k=t <;>
      simp_all [v,w,u,Function.update,List.reverse_cons,List.append_assoc]

lemma duplicateReverse_runs (a b t : K) (hab : a≠b) (hat : a≠t) (hbt : b≠t)
    (s : Store K) (ht : s t=[]) :
    Runs (duplicateReverse a b t) s (Function.update s b ((s a).reverse++s b))
      (5*(s a).length+2) := by
  let v := Function.update (Function.update (Function.update s a []) b ((s a).reverse++s b))
    t ((s a).reverse++s t)
  have hr := reverseMove_runs t a hat.symm v
  have hh := Runs.seq (duplicateReverse_loop_runs a b t hab hat hbt s) hr
  change Runs (.seq _ _) _ _ _
  convert hh using 1
  · funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht' : k=t <;>
      simp_all [v,Function.update]
  · simp only [v,Function.update_self,ht,List.append_nil,List.length_reverse]; omega

end ExactQuantumFactoring.BitStackProgram

end


end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackQuotation.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram

/-- Prefix-free quoting for one Boolean word. Both constructor tags and payload
bits are literal stack symbols. It is used only by the classical generator. -/
def quoteBits (xs : List Bool) : List Bool :=
  xs.flatMap (fun b=>[true,b]) ++ [false]
@[simp] lemma quoteBits_nil : quoteBits []=[false] := rfl
@[simp] lemma quoteBits_cons (b : Bool) (xs : List Bool) :
    quoteBits (b::xs)=true::b::quoteBits xs := rfl
lemma quoteBits_length (xs : List Bool) : (quoteBits xs).length=2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [quoteBits_cons,List.length_cons,ih]; omega

def pairBits (xs ys : List Bool) : List Bool := quoteBits xs++ys
lemma pairBits_length (xs ys : List Bool) :
    (pairBits xs ys).length=2*xs.length+ys.length+1 := by
  simp only [pairBits,List.length_append,quoteBits_length]; omega

variable {K : Type} [DecidableEq K]
def quoteLoop (a t : K) : Program K :=
  .loop a (.seq (.push t true) (.push t false)) (.seq (.push t true) (.push t true))
def quoteMove (a b t : K) : Program K :=
  .seq (quoteLoop a t) (.seq (.push t false) (reverseMove t b))

lemma quoteLoop_runs (a t : K) (hat : a≠t) (s : Store K) :
    Runs (quoteLoop a t) s
      (Function.update (Function.update s a []) t
        (((s a).flatMap (fun b=>[true,b])).reverse++s t)) (3*(s a).length+1) := by
  generalize hs : s a=xs at *
  induction xs generalizing s with
  | nil =>
    have h : Function.update (Function.update s a []) t
        (([].flatMap (fun b=>[true,b])).reverse++s t)=s := by
      simp only [List.flatMap_nil,List.reverse_nil,List.nil_append]
      rw [←hs,Function.update_eq_self,Function.update_eq_self]
    rw [h]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let u := Function.update s a xs
    let v := Function.update u t (x::true::u t)
    have hva : v a=xs := by simp [v,u,hat]
    have hb : Runs (.seq (.push t true) (.push t x)) u v 2 := by
      have hh := Runs.seq (Runs.push u t true)
        (Runs.push (Function.update u t (true::u t)) t x)
      simpa only [Function.update_self,Function.update_idem] using hh
    have hh : Runs (quoteLoop a t) s
        (Function.update (Function.update v a []) t
          ((xs.flatMap (fun b=>[true,b])).reverse++v t)) (3*xs.length+1+2+1) := by
      cases x
      · exact Runs.loop_false (a:=2) (b:=3*xs.length+1) hs hb (ih v hva)
      · exact Runs.loop_true (a:=2) (b:=3*xs.length+1) hs hb (ih v hva)
    convert hh using 1
    · funext k
      by_cases ha : k=a <;> by_cases ht : k=t <;>
        simp_all [v,u,Function.update,List.reverse_cons,List.append_assoc]

lemma quoteMove_runs (a b t : K) (hab : a≠b) (hat : a≠t) (hbt : b≠t)
    (s : Store K) (ht : s t=[]) :
    Runs (quoteMove a b t) s
      (Function.update (Function.update s a []) b (quoteBits (s a)++s b))
      (7*(s a).length+5) := by
  let u := Function.update (Function.update s a []) t
    (((s a).flatMap (fun b=>[true,b])).reverse++s t)
  let v := Function.update u t (false::u t)
  have hh := Runs.seq (quoteLoop_runs a t hat s)
    (Runs.seq (Runs.push u t false) (reverseMove_runs t b hbt.symm v))
  change Runs (.seq _ _) _ _ _
  convert hh using 1
  · funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht' : k=t <;>
      simp_all [u,v,Function.update,quoteBits,Ne.symm hat,Ne.symm hab,Ne.symm hbt]
  · simp only [v,Function.update_self,u,Function.update_self,ht,List.append_nil,
      List.length_cons,List.length_reverse]
    have hl : ((s a).flatMap (fun b=>[true,b])).length=2*(s a).length := by
      have h:=quoteBits_length (s a)
      simp only [quoteBits,List.length_append,List.length_cons,List.length_nil] at h
      omega
    rw [hl]; omega

def unquoteBody (a t c : K) : Program K :=
  .cases a .skip .skip
    (.cases a .skip (.seq (.push t false) (.push c true))
      (.seq (.push t true) (.push c true)))
def unquoteLoop (a t c : K) : Program K :=
  .loop c (unquoteBody a t c) (unquoteBody a t c)
def unquoteMove (a b t c : K) : Program K :=
  .seq (.push c true) (.seq (unquoteLoop a t c) (reverseMove t b))

lemma unquoteLoop_runs (a t c : K) (hat : a≠t) (hac : a≠c) (htc : t≠c)
    (xs ys : List Bool) (s : Store K) (ha : s a=quoteBits xs++ys) (hc : s c=[true]) :
    Runs (unquoteLoop a t c) s
      (Function.update (Function.update (Function.update s a ys) c []) t (xs.reverse++s t))
      (5*xs.length+4) := by
  induction xs generalizing s with
  | nil =>
    let u := Function.update s c []
    let v := Function.update u a ys
    have hua : u a=false::ys := by simp [u,hac,ha]
    have hvc : v c=[] := by simp [v,u,hac.symm]
    have hb : Runs (unquoteBody a t c) u v 2 := Runs.cases_false hua (Runs.skip v)
    have hh := Runs.loop_true (p:=unquoteBody a t c) hc hb (Runs.loop_nil hvc)
    change Runs (.loop _ _ _) _ _ _
    convert hh using 1
    · funext k
      by_cases ha' : k=a <;> by_cases hc' : k=c <;> by_cases ht' : k=t <;>
        simp_all [v,u,Function.update,Ne.symm hat,Ne.symm hac,Ne.symm htc]
  | cons x xs ih =>
    let u := Function.update s c []
    let v := Function.update u a (x::quoteBits xs++ys)
    let w := Function.update v a (quoteBits xs++ys)
    let z := Function.update (Function.update w t (x::w t)) c [true]
    have hua : u a=true::x::quoteBits xs++ys := by simp [u,hac,ha]
    have hva : v a=x::quoteBits xs++ys := by simp [v]
    have hzc : z c=[true] := by simp [z]
    have hza : z a=quoteBits xs++ys := by simp [z,w,v,hat,hac]
    have hb : Runs (unquoteBody a t c) u z 4 := by
      apply Runs.cases_true hua
      have hh := Runs.seq (Runs.push w t x)
        (Runs.push (Function.update w t (x::w t)) c true)
      have hc0 : Function.update w t (x::w t) c=[] := by simp [w,v,u,htc.symm,hac.symm]
      rw [hc0] at hh
      cases x
      · exact Runs.cases_false hva hh
      · exact Runs.cases_true hva hh
    have hh := Runs.loop_true hc hb (ih z hza hzc)
    change Runs (.loop _ _ _) _ _ _
    convert hh using 1
    · funext k
      by_cases ha' : k=a <;> by_cases hc' : k=c <;> by_cases ht' : k=t <;>
        simp_all [z,w,v,u,Function.update,Ne.symm hat,Ne.symm hac,Ne.symm htc,
          List.reverse_cons,List.append_assoc]

lemma unquoteMove_runs (a b t c : K) (hab : a≠b) (hat : a≠t) (hac : a≠c)
    (hbt : b≠t) (hbc : b≠c) (htc : t≠c)
    (xs ys : List Bool) (s : Store K) (ha : s a=quoteBits xs++ys)
    (ht : s t=[]) (hc : s c=[]) :
    Runs (unquoteMove a b t c) s
      (Function.update (Function.update s a ys) b (xs++s b)) (7*xs.length+6) := by
  let u := Function.update s c [true]
  let v := Function.update (Function.update (Function.update u a ys) c []) t (xs.reverse++u t)
  have hua : u a=quoteBits xs++ys := by simp [u,hac,ha]
  have huc : u c=[true] := by simp [u]
  have hp : Runs (.push c true) s u 1 := by simpa only [hc] using Runs.push s c true
  have hh := Runs.seq hp (Runs.seq (unquoteLoop_runs a t c hat hac htc xs ys u hua huc)
    (reverseMove_runs t b hbt.symm v))
  change Runs (.seq _ _) _ _ _
  convert hh using 1
  · funext k
    by_cases ha' : k=a <;> by_cases hb' : k=b <;> by_cases ht' : k=t <;> by_cases hc' : k=c <;>
      simp_all [v,u,Function.update,Ne.symm hab,Ne.symm hat,Ne.symm hac,Ne.symm hbt,
        Ne.symm hbc,Ne.symm htc]
  · simp only [v,Function.update_self,u,Function.update_of_ne htc,ht,List.append_nil,
      List.length_reverse]; omega
end ExactQuantumFactoring.BitStackProgram

end


end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackConstants.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {K : Type} [DecidableEq K]
/-- A fixed finite list is part of the program, not a run-time oracle. -/
def pushWord (k : K) : List Bool→Program K
  | []=>.skip
  | b::bs=>.seq (pushWord k bs) (.push k b)
lemma pushWord_runs (k : K) (xs : List Bool) (s : Store K) :
    Runs (pushWord k xs) s (Function.update s k (xs++s k)) (xs.length+1) := by
  induction xs with
  | nil=>simpa [pushWord] using Runs.skip s
  | cons b bs ih=>
    have hh:=Runs.seq ih (Runs.push (Function.update s k (bs++s k)) k b)
    simpa only [pushWord,Function.update_self,Function.update_idem,List.cons_append,
      List.length_cons,Nat.add_comm] using hh
namespace Procedure
variable {α β : Type} (ea : α→List Bool) (eb : β→List Bool)
noncomputable def constant (b : β) : Procedure ea eb (fun _=>b) where
  K:=Fin 1
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=0
  program:=.seq (clear 0) (pushWord 0 (eb b))
  bound:=Polynomial.C 2*Polynomial.X+Polynomial.C ((eb b).length+2)
  runs a:=by
    let s : Store (Fin 1):=singletonStore 0 (ea a)
    let u : Store (Fin 1):=Function.update s 0 []
    have hc:=clear_runs (0 : Fin 1) s
    have hp:=pushWord_runs (0 : Fin 1) (eb b) u
    have hh:=Runs.seq hc hp
    refine ⟨((eb b).length+1)+(2*(ea a).length+1),by simp;omega,?_⟩
    convert hh using 1
    · funext k;fin_cases k;simp [u,s,singletonStore]
    · simp [s,singletonStore]

noncomputable def quote (ea : α→List Bool) : Procedure ea (fun a=>quoteBits (ea a)) id where
  K:=Fin 3
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=1
  program:=quoteMove 0 1 2
  bound:=Polynomial.C 7*Polynomial.X+Polynomial.C 5
  runs a:=by
    have hh:=quoteMove_runs (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
      (singletonStore 0 (ea a)) (by simp [singletonStore])
    refine ⟨7*(ea a).length+5,by simp,?_⟩
    convert hh using 1
    · funext k; fin_cases k <;> simp [singletonStore,Function.update]
    · simp [singletonStore]

/-- Count each actual symbol, returning a unary length. -/
noncomputable def length : Procedure (id : List Bool→List Bool)
    (fun n=>List.replicate n true) List.length where
  K:=Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=1
  program:=.loop 0 (.push 1 true) (.push 1 true)
  bound:=Polynomial.C 2*Polynomial.X+1
  runs xs:=by
    have h : ∀ xs (s : Store (Fin 2)),s 0=xs→
        Runs (.loop 0 (.push 1 true) (.push 1 true)) s
          (Function.update (Function.update s 0 []) 1 (List.replicate xs.length true++s 1))
          (2*xs.length+1) := by
      intro ys; induction ys with
      | nil=>
        intro s hs
        have he : Function.update (Function.update s 0 []) 1
            (List.replicate ([] : List Bool).length true++s 1)=s := by
          simp only [List.length_nil,List.replicate_zero,List.nil_append]
          rw [←hs,Function.update_eq_self,Function.update_eq_self]
        rw [he];exact Runs.loop_nil hs
      | cons y ys ih=>
        intro s hs
        let u:=Function.update s 0 ys
        let v:=Function.update u 1 (true::u 1)
        have hv : v 0=ys:=by simp [v,u]
        have htail:=ih v hv
        have hh : Runs (.loop 0 (.push 1 true) (.push 1 true)) s
            (Function.update (Function.update v 0 []) 1 (List.replicate ys.length true++v 1))
            (2*ys.length+1+1+1) := by
          cases y
          · exact Runs.loop_false (a:=1) (b:=2*ys.length+1) hs (Runs.push u 1 true) htail
          · exact Runs.loop_true (a:=1) (b:=2*ys.length+1) hs (Runs.push u 1 true) htail
        convert hh using 1
        · funext k;fin_cases k <;> simp [u,v,Function.update,List.replicate_succ]
          rw [←List.cons_append,←List.replicate_succ,List.replicate_succ',List.append_assoc]
          rfl
    refine ⟨2*xs.length+1,by simp,?_⟩
    convert h xs (singletonStore 0 xs) (by simp [singletonStore]) using 1 <;>
      (funext k;fin_cases k <;> simp [singletonStore,Function.update])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end


end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackRelabel.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram

variable {K L : Type}
def Program.relabel (f : K → L) : Program K → Program L
  | .skip => .skip
  | .push k b => .push (f k) b
  | .seq p q => .seq (p.relabel f) (q.relabel f)
  | .cases k p q r => .cases (f k) (p.relabel f) (q.relabel f) (r.relabel f)
  | .loop k p q => .loop (f k) (p.relabel f) (q.relabel f)

/-- An extension of a small register store with arbitrary untouched registers. -/
noncomputable def overlay (f : K ↪ L) (base : Store L) (s : Store K) : Store L := by
  classical
  exact fun j => if h : ∃ i, f i=j then s (Classical.choose h) else base j

lemma overlay_at (f : K ↪ L) (base : Store L) (s : Store K) (i : K) :
    overlay f base s (f i)=s i := by
  classical
  unfold overlay
  rw [dite_eq_left ⟨i,rfl⟩]
  congr 1
  apply f.injective
  exact Classical.choose_spec (show ∃ k, f k=f i from ⟨i,rfl⟩)

lemma overlay_outside (f : K ↪ L) (base : Store L) (s : Store K) (j : L)
    (h : ∀ i, f i≠j) : overlay f base s j=base j := by
  classical
  unfold overlay
  exact dite_eq_right (by simpa only [not_exists] using h)

variable [DecidableEq K] [DecidableEq L]

lemma overlay_update (f : K ↪ L) (base : Store L) (s : Store K) (k : K) (xs : List Bool) :
    overlay f base (Function.update s k xs)=Function.update (overlay f base s) (f k) xs := by
  funext j
  by_cases hj : ∃ i,f i=j
  · rcases hj with ⟨i,rfl⟩
    rw [overlay_at]
    by_cases h : i=k
    · subst i; simp
    · have hf : f i≠f k := fun h' => h (f.injective h')
      simp only [Function.update_of_ne h,Function.update_of_ne hf,overlay_at]
  · have h : ∀ i,f i≠j := by simpa only [not_exists] using hj
    rw [overlay_outside f base _ j h,Function.update_of_ne (Ne.symm (h k)),
      overlay_outside f base s j h]

omit [DecidableEq K] [DecidableEq L] in
lemma overlay_self (f : K ↪ L) (s : Store L) : overlay f s (s ∘ f)=s := by
  funext j
  by_cases h : ∃ i,f i=j
  · rcases h with ⟨i,rfl⟩
    exact overlay_at f s (s ∘ f) i
  · exact overlay_outside f s (s ∘ f) j (by simpa only [not_exists] using h)

/-- Exact-cost subroutine embedding. Scratch separation is proved, not assumed
as an extra TM operation. -/
lemma Runs.relabel {p : Program K} {s t : Store K} {c : ℕ}
    (h : Runs p s t c) (f : K ↪ L) (base : Store L) :
    Runs (p.relabel f) (overlay f base s) (overlay f base t) c := by
  induction h with
  | skip s => exact Runs.skip _
  | push s k b =>
    rw [overlay_update]
    simpa only [overlay_at, Program.relabel] using Runs.push (overlay f base s) (f k) b
  | seq hp hq ip iq => exact Runs.seq ip iq
  | @cases_nil k p q r s t a hs hr ih =>
    exact Runs.cases_nil (by rw [overlay_at,hs]) ih
  | @cases_false k p q r s t xs a hs hr ih =>
    rw [overlay_update] at ih
    exact Runs.cases_false (by rw [overlay_at,hs]) ih
  | @cases_true k p q r s t xs a hs hr ih =>
    rw [overlay_update] at ih
    exact Runs.cases_true (by rw [overlay_at,hs]) ih
  | @loop_nil k p q s hs => exact Runs.loop_nil (by rw [overlay_at,hs])
  | @loop_false k p q s t u xs a b hs hp hq ip iq =>
    rw [overlay_update] at ip
    exact Runs.loop_false (by rw [overlay_at,hs]) ip iq
  | @loop_true k p q s t u xs a b hs hp hq ip iq =>
    rw [overlay_update] at ip
    exact Runs.loop_true (by rw [overlay_at,hs]) ip iq
end ExactQuantumFactoring.BitStackProgram

end


end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackComposition.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {K L : Type} [DecidableEq K] [DecidableEq L]

omit [DecidableEq K] [DecidableEq L] in
lemma overlay_empty (f : K ↪ L) : overlay f (fun _=>[]) (fun _=>[])=fun _=>[] := by
  funext j
  by_cases h : ∃ i,f i=j
  · rcases h with ⟨i,rfl⟩; exact overlay_at f _ _ i
  · exact overlay_outside f _ _ j (by simpa only [not_exists] using h)
lemma overlay_singleton (f : K ↪ L) (k : K) (xs : List Bool) :
    overlay f (fun _=>[]) (singletonStore k xs)=singletonStore (f k) xs := by
  rw [singletonStore,overlay_update,overlay_empty]
  rfl

/-- Move an entire word without reversing its order. Each symbol is pushed
and popped twice; this is not an atomic bulk-copy instruction. -/
def moveWord (a b t : K) : Program K := .seq (reverseMove a t) (reverseMove t b)
lemma moveWord_runs (a b t : K) (hab : a≠b) (hat : a≠t) (hbt : b≠t) (xs : List Bool) :
    Runs (moveWord a b t) (singletonStore a xs) (singletonStore b xs) (4*xs.length+2) := by
  let s := singletonStore a xs
  let u := Function.update (Function.update s a []) t ((s a).reverse++s t)
  have hh := Runs.seq (reverseMove_runs a t hat s) (reverseMove_runs t b hbt.symm u)
  change Runs (.seq _ _) _ _ _
  convert hh using 1
  · funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht : k=t <;>
      simp_all [u,s,singletonStore,Function.update,Ne.symm hat,Ne.symm hab,Ne.symm hbt]
  · simp only [u,Function.update_self,s,singletonStore,Function.update_self]
    simp only [Function.update_of_ne hat.symm,List.append_nil,List.length_reverse]
    omega

namespace Procedure
variable {α β γ : Type} {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool}
  {f : α→β} {g : β→γ}

def joinLeft (A B : Type) : A ↪ A ⊕ (B ⊕ Unit) := ⟨Sum.inl,Sum.inl_injective⟩
def joinRight (A B : Type) : B ↪ A ⊕ (B ⊕ Unit) :=
  ⟨Sum.inr ∘ Sum.inl,Sum.inr_injective.comp Sum.inl_injective⟩

lemma eval_nat_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum,Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i))

/-- Checked composition for actual finite Boolean-stack procedures. This
constructs the combined program and accounts for the intermediate-word copy;
it does NOT invoke Mathlib's unproved TM2 polytime-composition declaration. -/
noncomputable def comp (q : Procedure eb ec g) (p : Procedure ea eb f) :
    Procedure ea ec (g ∘ f) where
  K := p.K ⊕ (q.K ⊕ Unit)
  finiteK := inferInstance
  decideK := inferInstance
  input := Sum.inl p.input
  output := Sum.inr (Sum.inl q.output)
  program := .seq (p.program.relabel (joinLeft p.K q.K))
    (.seq (moveWord (Sum.inl p.output) (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ())))
      (q.program.relabel (joinRight p.K q.K)))
  bound := p.bound+(Polynomial.C 4*(Polynomial.X+p.bound)+Polynomial.C 2)+
    q.bound.comp (Polynomial.X+p.bound)
  runs a := by
    obtain ⟨cp,hcp,hp⟩ := p.runs a
    obtain ⟨cq,hcq,hq⟩ := q.runs (f a)
    have hleft := hp.relabel (joinLeft p.K q.K) (fun _=>[])
    have hright := hq.relabel (joinRight p.K q.K) (fun _=>[])
    simp only [overlay_singleton] at hleft hright
    have hmove := moveWord_runs (K:=p.K ⊕ (q.K ⊕ Unit)) (Sum.inl p.output)
      (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ()))
      (by simp) (by simp) (by simp) (eb (f a))
    refine ⟨cq+(4*(eb (f a)).length+2)+cp,?_,Runs.seq hleft (Runs.seq hmove hright)⟩
    have hlen := p.output_length_le a
    have hmono := eval_nat_mono q.bound hlen
    dsimp only at hmono
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp]
    omega
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackFrames.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {K L : Type}
def sumStore (s : Store K) (t : Store L) : Store (K ⊕ L) := Sum.elim s t
@[simp] lemma sumStore_left (s : Store K) (t : Store L) (k : K) :
    sumStore s t (Sum.inl k)=s k := rfl
@[simp] lemma sumStore_right (s : Store K) (t : Store L) (l : L) :
    sumStore s t (Sum.inr l)=t l := rfl
lemma sumStore_empty : sumStore (fun _ : K=>[]) (fun _ : L=>[])=fun _=>[] := by
  funext j; cases j <;> rfl

def leftEmbed (K L : Type) : K ↪ K ⊕ L := ⟨Sum.inl,Sum.inl_injective⟩
lemma overlay_left (s : Store K) (t : Store L) :
    overlay (leftEmbed K L) (sumStore (fun _=>[]) t) s=sumStore s t := by
  funext j
  cases j with
  | inl j => exact overlay_at _ _ _ j
  | inr j => exact overlay_outside _ _ _ _ (by intro i; simp [leftEmbed])

variable [DecidableEq K] [DecidableEq L]
@[simp] lemma sumStore_update_left (s : Store K) (t : Store L) (k : K) (xs : List Bool) :
    Function.update (sumStore s t) (Sum.inl k) xs=sumStore (Function.update s k xs) t := by
  funext j; cases j <;> simp [Function.update,sumStore]
@[simp] lemma sumStore_update_right (s : Store K) (t : Store L) (k : L) (xs : List Bool) :
    Function.update (sumStore s t) (Sum.inr k) xs=sumStore s (Function.update t k xs) := by
  funext j; cases j <;> simp [Function.update,sumStore]
lemma sumStore_singleton_left (k : K) (xs : List Bool) :
    singletonStore (Sum.inl k) xs=sumStore (singletonStore k xs) (fun _ : L=>[]) := by
  rw [singletonStore,←sumStore_empty,sumStore_update_left]; rfl
lemma sumStore_singleton_right (k : L) (xs : List Bool) :
    singletonStore (Sum.inr k) xs=sumStore (fun _ : K=>[]) (singletonStore k xs) := by
  rw [singletonStore,←sumStore_empty,sumStore_update_right]; rfl
lemma Runs.left {p : Program K} {s u : Store K} {c : ℕ} (h : Runs p s u c) (t : Store L) :
    Runs (p.relabel Sum.inl) (sumStore s t) (sumStore u t) c := by
  have hh := h.relabel (leftEmbed K L) (sumStore (fun _=>[]) t)
  rw [overlay_left,overlay_left] at hh
  exact hh

namespace Procedure
variable {α β : Type} {ea : α→List Bool} {eb : β→List Bool} {f g : α→β}
def congrFun (p : Procedure ea eb f) (h : ∀ a,f a=g a) : Procedure ea eb g where
  K:=p.K
  finiteK:=p.finiteK
  decideK:=p.decideK
  input:=p.input
  output:=p.output
  program:=p.program
  bound:=p.bound
  runs a:=by simpa only [h a] using p.runs a

noncomputable def identity (ea : α→List Bool) : Procedure ea ea id where
  K:=Unit
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=()
  output:=()
  program:=.skip
  bound:=1
  runs a:=⟨1,by simp,Runs.skip _⟩
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackProducts.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram

def prodCode {α β : Type} (ea : α→List Bool) (eb : β→List Bool) (x : α×β) : List Bool :=
  pairBits (ea x.1) (eb x.2)

namespace Procedure
variable {α β γ : Type} {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool} {f : α→β}

/-- Run a procedure on the first component, keeping the second component
literally on a disjoint stack. Parsing and re-quoting are explicitly charged. -/
noncomputable def left (p : Procedure ea eb f) (ec : γ→List Bool) :
    Procedure (prodCode ea ec) (prodCode eb ec) (fun x=>(f x.1,x.2)) where
  K:=p.K ⊕ Fin 3
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.seq (unquoteMove (Sum.inr 0) (Sum.inl p.input) (Sum.inr 1) (Sum.inr 2))
    (.seq (p.program.relabel Sum.inl)
      (quoteMove (Sum.inl p.output) (Sum.inr 0) (Sum.inr 1)))
  bound:=Polynomial.C 14*Polynomial.X+Polynomial.C 8*p.bound+Polynomial.C 11
  runs x:=by
    obtain ⟨cp,hcp,hp⟩:=p.runs x.1
    let s : Store (p.K ⊕ Fin 3):=singletonStore (Sum.inr 0) (prodCode ea ec x)
    let u : Store (p.K ⊕ Fin 3):=sumStore (singletonStore p.input (ea x.1))
      (singletonStore 0 (ec x.2))
    let v : Store (p.K ⊕ Fin 3):=sumStore (singletonStore p.output (eb (f x.1)))
      (singletonStore 0 (ec x.2))
    have hparse : Runs (unquoteMove (Sum.inr 0) (Sum.inl p.input) (Sum.inr 1) (Sum.inr 2))
        s u (7*(ea x.1).length+6) := by
      have hh:=unquoteMove_runs (Sum.inr 0 : p.K ⊕ Fin 3) (Sum.inl p.input)
        (Sum.inr 1) (Sum.inr 2) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (ea x.1) (ec x.2) s (by simp [s,singletonStore,prodCode,pairBits])
        (by simp [s,singletonStore]) (by simp [s,singletonStore])
      convert hh using 1
      funext k
      cases k with
      | inl k => by_cases hk : k=p.input <;> simp_all [s,u,singletonStore,sumStore,Function.update]
      | inr k => fin_cases k <;> simp [s,u,singletonStore,sumStore,Function.update]
    have hcall : Runs (p.program.relabel Sum.inl) u v cp := hp.left (singletonStore (0 : Fin 3) (ec x.2))
    have hquote : Runs (quoteMove (Sum.inl p.output) (Sum.inr 0) (Sum.inr 1)) v
        (singletonStore (Sum.inr 0) (pairBits (eb (f x.1)) (ec x.2)))
        (7*(eb (f x.1)).length+5) := by
      have hh:=quoteMove_runs (Sum.inl p.output : p.K ⊕ Fin 3)
        (Sum.inr 0) (Sum.inr 1) (by simp) (by simp) (by simp) v (by simp [v,singletonStore])
      convert hh using 1
      · funext k
        cases k with
        | inl k => by_cases hk : k=p.output <;>
            simp_all [v,singletonStore,sumStore,Function.update]
        | inr k => fin_cases k <;> simp [v,singletonStore,sumStore,Function.update,pairBits]
      · simp [v,singletonStore]
    refine ⟨(7*(eb (f x.1)).length+5)+cp+(7*(ea x.1).length+6),?_,
      Runs.seq hparse (Runs.seq hcall hquote)⟩
    have hlen:=p.output_length_le x.1
    have hx : (ea x.1).length≤(prodCode ea ec x).length := by
      simp only [prodCode,pairBits_length]; omega
    have hm:=eval_nat_mono p.bound hx
    dsimp only at hm
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

/-- Exchange two quoted word fields, without a unit-cost tuple operation. -/
noncomputable def swap (ea : α→List Bool) (eb : β→List Bool) :
    Procedure (prodCode ea eb) (prodCode eb ea) Prod.swap where
  K:=Fin 4
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=1
  program:=.seq (unquoteMove 0 1 2 3) (quoteMove 0 1 2)
  bound:=Polynomial.C 7*Polynomial.X+Polynomial.C 11
  runs x:=by
    let s : Store (Fin 4):=singletonStore 0 (prodCode ea eb x)
    let u : Store (Fin 4):=Function.update (singletonStore 0 (eb x.2)) 1 (ea x.1)
    have h1 : Runs (unquoteMove 0 1 2 3) s u (7*(ea x.1).length+6) := by
      have hh:=unquoteMove_runs (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (ea x.1) (eb x.2) s
        (by simp [s,singletonStore,prodCode,pairBits])
        (by simp [s,singletonStore]) (by simp [s,singletonStore])
      convert hh using 1
      funext k; fin_cases k <;> simp [s,u,singletonStore,Function.update]
    have h2 : Runs (quoteMove 0 1 2) u (singletonStore 1 (prodCode eb ea x.swap))
        (7*(eb x.2).length+5) := by
      have hh:=quoteMove_runs (0 : Fin 4) 1 2 (by decide) (by decide) (by decide) u
        (by simp [u,singletonStore])
      convert hh using 1
      · funext k; fin_cases k <;> simp [u,singletonStore,Function.update,prodCode,pairBits]
      · simp [u,singletonStore]
    refine ⟨(7*(eb x.2).length+5)+(7*(ea x.1).length+6),?_,Runs.seq h1 h2⟩
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      prodCode,pairBits_length]
    omega

/-- Two arbitrary already verified subroutines acting independently on a pair. -/
noncomputable def parallel {δ : Type} {ed : δ→List Bool} {g : γ→δ}
    (p : Procedure ea eb f) (q : Procedure ec ed g) :
    Procedure (prodCode ea ec) (prodCode eb ed) (fun x=>(f x.1,g x.2)) :=
  (((swap ed eb).comp ((q.left eb).comp ((swap eb ec).comp (p.left ec)))).congrFun
    (by intro x; rfl))
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI

end

-- OAI/Computability/QuantumFactoring/RawListRange.lean
section

namespace OAI



section
namespace ExactQuantumFactoring
lemma ofFn_val_range (n : ℕ) : (List.ofFn fun i : Fin n => i.val) = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp
end ExactQuantumFactoring

end



end OAI

end

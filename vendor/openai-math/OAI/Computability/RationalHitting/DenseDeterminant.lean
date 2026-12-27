-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.RationalHitting.Feasibility

-- OAI/Computability/RationalHitting/Tabulation.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Reusable dense records. Individual word lengths need not be fixed. -/
def listCode {A : Type} (ca : A → List Bool) (l : List A) : List Bool :=
  l.flatMap (fun a => codeWord (ca a))
@[simp] lemma listCode_nil {A : Type} (ca : A → List Bool) : listCode ca []=[] := rfl
@[simp] lemma listCode_cons {A : Type} (ca : A → List Bool) (a : A) (l : List A) :
    listCode ca (a::l)=codeWord (ca a)++listCode ca l := rfl
@[simp] lemma listCode_append {A : Type} (ca : A → List Bool) (l m : List A) :
    listCode ca (l++m)=listCode ca l++listCode ca m := by simp [listCode]
@[simp] lemma listCode_singleton {A : Type} (ca : A → List Bool) (a : A) :
    listCode ca [a]=codeWord (ca a) := by simp
lemma length_le_listCode {A : Type} (ca : A → List Bool) (l : List A) :
    l.length≤(listCode ca l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp; omega
lemma listCode_length_le {A : Type} (ca : A → List Bool) (l : List A) (B : ℕ)
    (h : ∀ a∈l,(ca a).length≤B) : (listCode ca l).length≤l.length*(2*B+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (by intro b hb; exact h b (by simp [hb]))
    simp
    nlinarith only [ht,ha]
lemma listCode_element {A : Type} (ca : A → List Bool) (l : List A) (a : A) (h : a∈l) :
    (ca a).length≤(listCode ca l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl|h
    · simp; omega
    · have ht := ih h; simp; omega

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

theorem listCons (ca : A → List Bool) :
    Feasible (pairCode ca (listCode ca)) (listCode ca) (fun a => a.1::a.2) :=
  (id (pairCode ca (listCode ca))).recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem listSingleton (ca : A → List Bool) : Feasible ca (listCode ca) (fun a => [a]) :=
  (listCons ca).comp ((id ca).pair (const ca (listCode ca) []))

theorem listAppend (ca : A → List Bool) :
    Feasible (pairCode (listCode ca) (listCode ca)) (listCode ca) (fun a => a.1++a.2) :=
  appendWord.recode _ _ _ (fun a => (listCode ca a.1,listCode ca a.2))
    (by intro a; rfl) (by intro a; exact (listCode_append ca a.1 a.2).symm)

end Feasible
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

namespace Feasible

theorem unarySucc : Feasible unaryCode unaryCode Nat.succ := by
  exact (unaryAdd.comp ((id unaryCode).pair (const unaryCode unaryCode 1))).of_eq
    (by intro n; rfl)

end Feasible

/-- A complete uniform table-building step: evaluation of a compiled callback,
indexed counter update, and append of an escaped dense record. -/
def tableStep {A B : Type} (f : A × ℕ → B) (a : A × (ℕ × List B)) : A × (ℕ × List B) :=
  (a.1, (a.2.1+1, a.2.2 ++ [f (a.1,a.2.1)]))

def tableStateCode {A B : Type} (ca : A → List Bool) (cb : B → List Bool) :=
  pairCode ca (pairCode unaryCode (listCode cb))

@[simp] lemma tableStateCode_length {A B : Type} (ca : A → List Bool)
    (cb : B → List Bool) (a : A × (ℕ × List B)) :
    (tableStateCode ca cb a).length = 2*(ca a.1).length+2*a.2.1+(listCode cb a.2.2).length+2 := by
  simp [tableStateCode]; omega

lemma tableStep_iterate_fields {A B : Type} (f : A × ℕ → B) (a : A × (ℕ × List B)) (j : ℕ) :
    ((tableStep f)^[j] a).1 = a.1 ∧ ((tableStep f)^[j] a).2.1 = a.2.1+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    simp [tableStep,ih.1,ih.2,Nat.add_assoc]

lemma tableStep_iterate_size {A B : Type} {ca : A → List Bool} {cb : B → List Bool}
    {f : A × ℕ → B} (p : Procedure (pairCode ca unaryCode) cb f)
    (n : ℕ) (a : A × (ℕ × List B)) (j : ℕ) (hj : j≤n) :
    (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (TimeBound.variable*(2*p.bound+4)).eval
        ((pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1) := by
  let N := (pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1
  let P := p.bound.eval N
  have hN : N = 2*n+2*(ca a.1).length+2*a.2.1+(listCode cb a.2.2).length+4 := by
    dsimp [N]
    simp only [pairCode_length,unaryCode_length,tableStateCode_length]
    omega
  have hb : ∀ j≤n, (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (tableStateCode ca cb a).length+j*(2*P+3) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih := ih (by omega)
      have hh := tableStep_iterate_fields f a j
      have hf : (cb (f (((tableStep f)^[j] a).1,((tableStep f)^[j] a).2.1))).length≤P := by
        refine (p.size _).trans (p.bound.monotone ?_)
        simp only [pairCode_length,unaryCode_length,hh.1,hh.2]
        omega
      rw [iterate_succ_apply']
      simp only [tableStateCode_length,tableStep,listCode_append,
        listCode_singleton,List.length_append,codeWord_length] at *
      nlinarith only [ih,hf]
  have hb' := hb j hj
  have hbase : (tableStateCode ca cb a).length≤N := by
    rw [tableStateCode_length,hN]; omega
  have hjN : j≤N := by omega
  change _ ≤ N*(2*P+4)
  nlinarith only [hb',hbase,Nat.mul_le_mul_right (2*P+3) hjN]

lemma tableStep_iterate_start {A B : Type} (f : A × ℕ → B) (a : A) (n : ℕ) :
    (tableStep f)^[n] (a,0,[]) = (a,n,(List.range n).map (fun i => f (a,i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    simp [tableStep,List.range_succ]

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

theorem tableStep (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (tableStateCode ca cb) (tableStateCode ca cb) (StackLanguage.tableStep f) := by
  have ha := fst ca (pairCode unaryCode (listCode cb))
  have hr := snd ca (pairCode unaryCode (listCode cb))
  have hi := (fst unaryCode (listCode cb)).comp hr
  have hl := (snd unaryCode (listCode cb)).comp hr
  have hv := hf.comp (ha.pair hi)
  exact (ha.pair ((unarySucc.comp hi).pair
    ((listAppend cb).comp (hl.pair ((listSingleton cb).comp hv))))).of_eq (by intro a; rfl)

/-- Polynomial-time tabulation of an arbitrary polynomial-time callback.
The construction uses only one finite stack program, including all indexing,
record layout, and loop control; the counter is unary. -/
theorem tabulate (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (pairCode unaryCode ca) (listCode cb)
      (fun a => (List.range a.1).map (fun i => f (a.2,i))) := by
  obtain ⟨p⟩ := hf
  have ht := tableStep (show Feasible (pairCode ca unaryCode) cb f from ⟨p⟩)
  have hi := ht.iterate (TimeBound.variable*(2*p.bound+4)) (tableStep_iterate_size p)
  have ha := snd unaryCode ca
  have hn := fst unaryCode ca
  have hinit := ha.pair ((const (pairCode unaryCode ca) unaryCode 0).pair
    (const (pairCode unaryCode ca) (listCode cb) []))
  have he := hi.comp (hn.pair hinit)
  have ho := ((snd unaryCode (listCode cb)).comp (snd ca (pairCode unaryCode (listCode cb)))).comp he
  exact ho.of_eq (by intro a; simp only [comp_apply,tableStep_iterate_start])

end Feasible
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage

/-- Canonical storage format for the compositional finite-program proofs. -/
class Coding (A : Type) where
  code : A → List Bool
export Coding (code)

instance : Coding ℕ := ⟨Nat.bits⟩
instance : Coding Bool := ⟨boolCode⟩
instance {A B : Type} [Coding A] [Coding B] : Coding (A×B) := ⟨pairCode code code⟩
instance {A : Type} [Coding A] : Coding (List A) := ⟨listCode code⟩
instance {A : Type} [Coding A] (P : A → Prop) : Coding {a // P a} := ⟨fun a => code a.val⟩

structure Unary where
  val : ℕ
  deriving DecidableEq
instance : Coding Unary := ⟨fun n => unaryCode n.val⟩

structure BitWord where
  val : List Bool
  deriving DecidableEq
instance : Coding BitWord := ⟨BitWord.val⟩

/-- Polynomial time means a concrete finite clean stack program and actual
step bound, through Procedure. It is not machine advice or an oracle. -/
@[fun_prop] def Poly {A B : Type} [Coding A] [Coding B] (f : A → B) : Prop :=
  Feasible code code f

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]

@[fun_prop] theorem id : Poly (fun a : A => a) := Feasible.id code
@[fun_prop] theorem const (b : B) : Poly (fun _ : A => b) := Feasible.const code code b
@[fun_prop] theorem comp {f : A → B} {g : B → C} (hg : Poly g) (hf : Poly f) :
    Poly (fun a => g (f a)) := Feasible.comp hg hf
@[fun_prop] theorem pair {f : A → B} {g : A → C} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a,g a)) := Feasible.pair hf hg
@[fun_prop] theorem fst : Poly (Prod.fst : A×B → A) := Feasible.fst code code
@[fun_prop] theorem snd : Poly (Prod.snd : A×B → B) := Feasible.snd code code
@[fun_prop] theorem subtypeVal (P : A → Prop) : Poly (Subtype.val : {a // P a} → A) :=
  (Feasible.id (code : A → List Bool)).recode _ _ _ Subtype.val (by intro a; rfl) (by intro a; rfl)

theorem subtypeMk {f : A → B} {P : B → Prop} (hf : Poly f) (h : ∀ a,P (f a)) :
    Poly (fun a => (⟨f a,h a⟩ : {b // P b})) :=
  hf.recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem of_eq {f g : A → B} (hf : Poly f) (h : ∀ a,f a=g a) : Poly g :=
  Feasible.of_eq hf h

@[fun_prop] theorem cond {c : A → Bool} {f g : A → B} (hc : Poly c)
    (hf : Poly f) (hg : Poly g) : Poly (fun a => if c a then f a else g a) :=
  Feasible.cond hc hf hg

@[fun_prop] theorem natAdd : Poly (fun a : ℕ×ℕ => a.1+a.2) := Feasible.binaryAdd
@[fun_prop] theorem natMul : Poly (fun a : ℕ×ℕ => a.1*a.2) := Feasible.binaryMul

@[fun_prop] theorem unarySucc : Poly (fun a : Unary => Unary.mk (a.val+1)) :=
  Feasible.unarySucc.recode _ _ _ Unary.val (by intro a; rfl) (by intro a; rfl)
@[fun_prop] theorem unaryAdd : Poly (fun a : Unary×Unary => Unary.mk (a.1.val+a.2.val)) :=
  Feasible.unaryAdd.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

@[fun_prop] theorem listCons : Poly (fun a : A×List A => a.1::a.2) := Feasible.listCons code
@[fun_prop] theorem listSingleton : Poly (fun a : A => [a]) := Feasible.listSingleton code
@[fun_prop] theorem listAppend : Poly (fun a : List A×List A => a.1++a.2) := Feasible.listAppend code
@[fun_prop] theorem wordAppend : Poly (fun a : BitWord×BitWord => BitWord.mk (a.1.val++a.2.val)) :=
  Feasible.appendWord.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

theorem tabulate {f : A×Unary → B} (hf : Poly f) :
    Poly (fun a : Unary×A => (List.range a.1.val).map (fun i => f (a.2,⟨i⟩))) := by
  have h := hf.recode (pairCode (code : A→List Bool) unaryCode) code
    (fun a : A×ℕ => f (a.1,⟨a.2⟩)) (fun a => (a.1,Unary.mk a.2))
    (by intro a; rfl) (by intro a; rfl)
  exact h.tabulate.recode _ _ _ (fun a => (a.1.val,a.2)) (by intro a; rfl) (by intro a; rfl)

example : Poly (fun a : ℕ×ℕ => a.1*a.2+a.2) := by fun_prop
example : Poly (fun a : (ℕ×ℕ)×ℕ => (a.1.1+a.2,a.1.2*a.2)) := by fun_prop

end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/ListProcedures.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

def padEmpty (w : List Bool) : Procedure _root_.id _root_.id
    (fun a : List Bool => if a=[] then w else a) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (pushWord () w) .skip .skip
  bound := TimeBound.variable+TimeBound.const (2*w.length+3)
  correct a := by
    cases a with
    | nil =>
      refine ⟨1+(2*w.length+1),by simp,?_⟩
      have h := eval_pushWord () w (single () [])
      simp only [single_self,List.append_nil] at h
      have e : update (single () []) () w=single () w := by simp [single]
      rw [e] at h
      exact Eval.branchNone (by simp) h
    | cons b a =>
      refine ⟨2,by simp; omega,?_⟩
      cases b
      · exact Eval.branchFalse (ls:=a) (by simp [single]) (Eval.skip _)
      · exact Eval.branchTrue (ls:=a) (by simp [single]) (Eval.skip _)
  size a := by split_ifs <;> simp_all <;> omega

def wordEmpty : Procedure _root_.id boolCode (fun a : List Bool => a.isEmpty) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (.push () true) (.seq (clear ()) (.push () false))
    (.seq (clear ()) (.push () false))
  bound := 2*TimeBound.variable+4
  correct a := by
    cases a with
    | nil =>
      refine ⟨2,by simp,?_⟩
      have h : Eval (.push () true) (single () []) (single () (boolCode true)) 1 := by
        simpa [single,boolCode] using Eval.push () true (single () [])
      exact Eval.branchNone (by simp) h
    | cons b a =>
      have h := Eval.seq (eval_clear_single () (b::a)) (Eval.push () false (fun _ : Unit => []))
      have h' : Eval (.seq (clear ()) (.push () false)) (single () (b::a))
          (single () (boolCode false)) (2*(b::a).length+3) := by
        convert h using 1 <;> simp [single,boolCode]; omega
      refine ⟨1+(2*(b::a).length+3),by simp; omega,?_⟩
      cases b
      · exact Eval.branchFalse (ls:=a) (by simp [single]) h'
      · exact Eval.branchTrue (ls:=a) (by simp [single]) h'
  size a := by simp

end Procedure

namespace Feasible
variable {A : Type} (ca : A → List Bool)

theorem listUncons (z : A) : Feasible (listCode ca) (pairCode ca (listCode ca))
    (fun a => (a.headD z,a.tail)) := by
  refine (show Feasible _root_.id _root_.id _ from ⟨Procedure.padEmpty (codeWord (ca z))⟩).recode
    _ _ _ (listCode ca) (by intro a; rfl) ?_
  intro a
  cases a with
  | nil => simp [pairCode]
  | cons b a =>
    have hne : codeWord (ca b)++listCode ca a≠[] := by
      intro h
      have := congrArg List.length h
      simp at this
    simp [pairCode,hne]

theorem listTail (z : A) : Feasible (listCode ca) (listCode ca) List.tail :=
  (snd ca (listCode ca)).comp (listUncons ca z)

theorem listHeadD (z : A) : Feasible (listCode ca) ca (fun a => a.headD z) :=
  (fst ca (listCode ca)).comp (listUncons ca z)

theorem listEmpty : Feasible (listCode ca) boolCode (List.isEmpty : List A → Bool) := by
  refine (show Feasible _root_.id boolCode _ from ⟨Procedure.wordEmpty⟩).recode
    _ _ _ (listCode ca) (by intro a; rfl) ?_
  intro a
  cases a with
  | nil => rfl
  | cons b a =>
    cases h : ca b <;> simp [listCode,codeWord,h]

end Feasible

lemma listCode_tail_le {A : Type} (ca : A → List Bool) (a : List A) :
    (listCode ca a.tail).length≤(listCode ca a).length := by
  cases a <;> simp

lemma listCode_iterate_tail_le {A : Type} (ca : A → List Bool) (a : List A) (n : ℕ) :
    (listCode ca (List.tail^[n] a)).length≤(listCode ca a).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (listCode_tail_le ca _).trans ih

namespace Poly
variable {A : Type} [Coding A]

@[fun_prop] theorem listTail [Inhabited A] : Poly (List.tail : List A → List A) :=
  Feasible.listTail code default
@[fun_prop] theorem listHeadD (z : A) : Poly (fun a : List A => a.headD z) :=
  Feasible.listHeadD code z
@[fun_prop] theorem listEmpty : Poly (List.isEmpty : List A → Bool) := Feasible.listEmpty code

theorem iterate {f : A → A} (hf : Poly f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (code (f^[i] a)).length≤Q.eval ((pairCode unaryCode code (n,a)).length+1)) :
    Poly (fun a : Unary×A => f^[a.1.val] a.2) :=
  (Feasible.iterate hf Q hQ).recode _ _ _ (fun a => (a.1.val,a.2))
    (by intro a; rfl) (by intro a; rfl)

theorem listDrop [Inhabited A] : Poly (fun a : Unary×List A => a.2.drop a.1.val) := by
  have hh := (listTail (A:=A)).iterate TimeBound.variable (by
    intro n a i hi
    have h := listCode_iterate_tail_le (code : A → List Bool) a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    change (listCode code (List.tail^[i] a)).length≤_ at ⊢
    change _≤2*n+1+(listCode code a).length+1
    omega)
  refine hh.of_eq ?_
  intro a
  exact List.tail_iterate _ _

theorem listGetD [Inhabited A] (z : A) :
    Poly (fun a : Unary×List A => (a.2.drop a.1.val).headD z) :=
  (listHeadD z).comp listDrop

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

/-- Count record delimiters, skipping both the escape bit and payload bit. -/
def recordCount : List Bool → ℕ
  | [] => 0
  | true::w => recordCount w+1
  | false::[] => 0
  | false::_::w => recordCount w

@[simp] lemma recordCount_false (w : List Bool) : recordCount (false::w)=recordCount w.tail := by
  cases w <;> rfl

def countRecordsBody : Program (Fin 2) :=
  .branch 0 .skip (.seq (.drop 0) (.drop 0)) (.seq (.drop 0) (.push 1 true))
def countRecords : Program (Fin 2) := .loop 0 countRecordsBody

lemma drop_both_left (w v : List Bool) :
    Eval (.drop (0 : Fin 2)) (both 0 1 w v) (both 0 1 w.tail v) 1 := by
  convert Eval.drop (0 : Fin 2) (both 0 1 w v) using 1
  funext k; fin_cases k <;> simp [both,single]
lemma push_both_right (w v : List Bool) (b : Bool) :
    Eval (.push (1 : Fin 2) b) (both 0 1 w v) (both 0 1 w (b::v)) 1 := by
  simpa [both] using Eval.push (1 : Fin 2) b (both 0 1 w v)

lemma eval_countRecords (w v : List Bool) : ∃ t≤5*w.length+1,
    Eval countRecords (both 0 1 w v)
      (single 1 (unaryCode (recordCount w)++v)) t := by
  cases w with
  | nil =>
    refine ⟨1,by simp,?_⟩
    simpa [countRecords,both,single,recordCount,unaryCode] using
      (Eval.whileNil (p:=countRecordsBody) (show both (0 : Fin 2) 1 [] v 0=[] by simp [both,single]))
  | cons b w =>
    cases b with
    | false =>
      obtain ⟨t,ht,he⟩ := eval_countRecords w.tail v
      have hb : Eval countRecordsBody (both 0 1 (false::w) v) (both 0 1 w.tail v) 4 :=
        Eval.branchFalse (ls:=w) (by simp [both,single])
          (Eval.seq (drop_both_left (false::w) v) (drop_both_left w v))
      refine ⟨1+4+t,?_,?_⟩
      · simp at ht ⊢; omega
      · simpa only [recordCount_false,countRecords] using Eval.whileCons (by simp [both,single]) hb he
    | true =>
      obtain ⟨t,ht,he⟩ := eval_countRecords w (true::v)
      have hb : Eval countRecordsBody (both 0 1 (true::w) v) (both 0 1 w (true::v)) 4 :=
        Eval.branchTrue (ls:=w) (by simp [both,single])
          (Eval.seq (drop_both_left (true::w) v) (push_both_right w v true))
      have hout : unaryCode (recordCount w)++true::v=unaryCode (recordCount (true::w))++v := by
        simp only [recordCount,unaryCode,List.replicate_add,List.replicate_one,List.append_assoc,
          List.singleton_append]
      rw [hout] at he
      exact ⟨1+4+t,by simp at ht ⊢;omega,Eval.whileCons (by simp [both,single]) hb he⟩
termination_by w.length

lemma recordCount_codeWord (w tail : List Bool) :
    recordCount (codeWord w++tail)=recordCount tail+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [codeWord,recordCount] using ih

lemma recordCount_listCode {A : Type} (ca : A → List Bool) (l : List A) :
    recordCount (listCode ca l)=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [recordCount_codeWord,ih]

namespace Procedure

def listLength {A : Type} (ca : A → List Bool) : Procedure (listCode ca) unaryCode List.length where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := countRecords
  bound := 5*TimeBound.variable+1
  correct a := by
    obtain ⟨t,ht,he⟩ := eval_countRecords (listCode ca a) []
    refine ⟨t,by simp;omega,?_⟩
    simpa [both_nil_right (by decide : (0 : Fin 2)≠1),recordCount_listCode] using he
  size a := by
    have hh := length_le_listCode ca a
    simpa only [unaryCode_length,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_variable] using (by omega : a.length≤5*((listCode ca a).length+1)+1)

end Procedure
namespace Poly

@[fun_prop] theorem listLength {A : Type} [Coding A] : Poly (fun a : List A => Unary.mk a.length) :=
  (show Feasible (listCode code) unaryCode List.length from ⟨Procedure.listLength code⟩).recode
    _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma range_map_drop_headD {A : Type} (l : List A) (z : A) :
    (List.range l.length).map (fun i => (l.drop i).headD z) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    rw [List.headD_eq_getD, List.getD_eq_getElem]
    · exact List.getElem_drop
    · simp;omega

namespace Poly
variable {A B C : Type} [Coding A] [Coding B] [Coding C]

theorem listMap [Inhabited B] {f : A×B → C} (hf : Poly f) :
    Poly (fun a : A×List B => a.2.map (fun b => f (a.1,b))) := by
  have hb : Poly (fun a : (A×List B)×Unary => (a.1.2.drop a.2.val).headD default) :=
    (listGetD (default : B)).comp (show Poly (fun a : (A×List B)×Unary => (a.2,a.1.2)) by fun_prop)
  have hg := hf.comp ((show Poly (fun a : (A×List B)×Unary => a.1.1) by fun_prop).pair hb)
  have ht := hg.tabulate.comp
    ((listLength.comp (show Poly (Prod.snd : A×List B → List B) from snd)).pair
      (show Poly (fun a : A×List B => a) from id))
  refine ht.of_eq ?_
  intro a
  have hh := congrArg (List.map (fun b => f (a.1,b))) (range_map_drop_headD a.2 default)
  rw [List.map_map] at hh
  exact hh

end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/SignedArithmetic.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

def intCode (z : ℤ) : List Bool := pairCode boolCode Nat.bits (decide (z<0),z.natAbs)
instance : Coding ℤ := ⟨intCode⟩
@[simp] lemma intCode_length (z : ℤ) : (intCode z).length=z.natAbs.bits.length+3 := by
  simp [intCode];omega

lemma nat_bits_mono {a b : ℕ} (h : a≤b) : a.bits.length≤b.bits.length :=
  by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h

lemma difference_bits_length (a b : ℕ) :
    ((a:ℤ)-(b:ℤ)).natAbs.bits.length≤a.bits.length+b.bits.length := by
  have h := Int.natAbs_sub_le (a:ℤ) (b:ℤ)
  simp only [Int.natAbs_natCast] at h
  exact (nat_bits_mono h).trans (add_bits_length a b)

def differenceAbs : Program (Fin 5) := .seq signedDifference (clear 3)
def differenceSign : Program (Fin 5) := .seq signedDifference (clear 0)

lemma eval_difference_base (a b : ℕ) : ∃ t≤100*(a.bits.length+b.bits.length+1),
    Eval signedDifference (both (0 : Fin 5) 1 a.bits b.bits)
      (both 0 3 (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)]) t := by
  obtain ⟨t,ht,he⟩ := eval_signedDifference (both (0 : Fin 5) 1 a.bits b.bits)
    (by simp [both,single]) (by simp [both,single]) (by simp [both,single])
  have hx : update (update (update (both (0 : Fin 5) 1 a.bits b.bits)
       0 (((a:ℤ)-(b:ℤ)).natAbs).bits) 1 []) 3 [decide (a<b)]=
       both 0 3 (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)] := by
    funext k; fin_cases k <;> simp [both,single]
  simp only [both_first (by decide : (0 : Fin 5)≠1),both_second,wordValue_bits,hx] at ht he
  exact ⟨t,ht,he⟩

lemma eval_differenceAbs (a b : ℕ) : ∃ t≤200*(a.bits.length+b.bits.length+1),
    Eval differenceAbs (both (0 : Fin 5) 1 a.bits b.bits)
      (single 0 (((a:ℤ)-(b:ℤ)).natAbs).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_difference_base a b
  have hc : Eval (clear (3 : Fin 5))
      (both 0 3 (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)])
      (single 0 (((a:ℤ)-(b:ℤ)).natAbs).bits) 3 := by
    rw [both_comm (by decide : (0 : Fin 5)≠3)]
    exact eval_clear_both (by decide) _ _
  exact ⟨1+t+3,by omega,Eval.seq he hc⟩

lemma eval_differenceSign (a b : ℕ) : ∃ t≤200*(a.bits.length+b.bits.length+1),
    Eval differenceSign (both (0 : Fin 5) 1 a.bits b.bits)
      (single 3 [decide (a<b)]) t := by
  obtain ⟨t,ht,he⟩ := eval_difference_base a b
  have hc := eval_clear_both (by decide : (0 : Fin 5)≠3)
    (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)]
  have hl := difference_bits_length a b
  exact ⟨1+t+(2*(((a:ℤ)-(b:ℤ)).natAbs).bits.length+1),by omega,Eval.seq he hc⟩

namespace Procedure

def differenceAbs : Procedure (pairCode Nat.bits Nat.bits) Nat.bits
    (fun a => ((a.1:ℤ)-(a.2:ℤ)).natAbs) :=
  fromBinary StackLanguage.differenceAbs 0 1 0 (by decide) (200*TimeBound.variable)
    (by intro a b; simpa using eval_differenceAbs a b)
    (by intro a b; have h := difference_bits_length a b; simp;omega)

def differenceSign : Procedure (pairCode Nat.bits Nat.bits) boolCode
    (fun a => decide (a.1<a.2)) :=
  fromBinary StackLanguage.differenceSign 0 1 3 (by decide) (200*TimeBound.variable)
    (by intro a b; simpa [boolCode] using eval_differenceSign a b) (by intro a b;simp;omega)

end Procedure
namespace Poly

@[fun_prop] theorem natDifferenceAbs : Poly (fun a : ℕ×ℕ => ((a.1:ℤ)-(a.2:ℤ)).natAbs) :=
  ⟨Procedure.differenceAbs⟩
@[fun_prop] theorem natLt : Poly (fun a : ℕ×ℕ => decide (a.1<a.2)) := ⟨Procedure.differenceSign⟩

@[fun_prop] theorem natDifference : Poly (fun a : ℕ×ℕ => (a.1:ℤ)-(a.2:ℤ)) := by
  have h := Feasible.pair natLt natDifferenceAbs
  refine h.recode _ _ _ _root_.id (by intro a;rfl) ?_
  intro a
  change pairCode boolCode Nat.bits (decide (a.1<a.2),_) = intCode _
  have hsign : decide (a.1<a.2)=decide ((a.1:ℤ)-(a.2:ℤ)<0) := by
    simp only [sub_neg, Int.ofNat_lt]
  simp only [intCode,hsign, id_eq]

@[fun_prop] theorem intSign : Poly (fun a : ℤ => decide (a<0)) :=
  (Feasible.fst boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)
@[fun_prop] theorem intAbs : Poly (Int.natAbs : ℤ → ℕ) :=
  (Feasible.snd boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage

def positivePart (z : ℤ) : ℕ := if decide (z<0) then 0 else z.natAbs
def negativePart (z : ℤ) : ℕ := if decide (z<0) then z.natAbs else 0

lemma int_decompose (z : ℤ) : (positivePart z : ℤ)-(negativePart z : ℤ)=z := by
  by_cases h : z<0
  · simp [positivePart,negativePart,h,abs_of_neg h]
  · simp [positivePart,negativePart,h,abs_of_nonneg (by omega : 0≤z)]

namespace Poly

@[fun_prop] theorem positivePart_poly : Poly StackLanguage.positivePart := by
  unfold StackLanguage.positivePart
  fun_prop
@[fun_prop] theorem negativePart_poly : Poly StackLanguage.negativePart := by
  unfold StackLanguage.negativePart
  fun_prop

@[fun_prop] theorem natCastInt : Poly (fun a : ℕ => (a : ℤ)) := by
  have h := natDifference.comp (show Poly (fun a : ℕ => (a,0)) by fun_prop)
  exact h.of_eq (by intro a;simp)
@[fun_prop] theorem intNeg : Poly (fun a : ℤ => -a) := by
  have h := natDifference.comp (show Poly (fun a : ℤ => (negativePart a,positivePart a)) by fun_prop)
  exact h.of_eq (by intro a; have hh := int_decompose a;omega)
@[fun_prop] theorem intAdd : Poly (fun a : ℤ×ℤ => a.1+a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1+positivePart a.2,negativePart a.1+negativePart a.2)) by fun_prop)
  exact h.of_eq (by intro a;push_cast; have h1 := int_decompose a.1;have h2 := int_decompose a.2;omega)
@[fun_prop] theorem intMul : Poly (fun a : ℤ×ℤ => a.1*a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1*positivePart a.2+negativePart a.1*negativePart a.2,
      positivePart a.1*negativePart a.2+negativePart a.1*positivePart a.2)) by fun_prop)
  refine h.of_eq ?_
  intro a
  push_cast
  conv_rhs => rw [← int_decompose a.1,← int_decompose a.2]
  ring

@[fun_prop] theorem natZero : Poly (fun a : ℕ => decide (a=0)) := by
  refine (show Feasible _root_.id boolCode _ from ⟨Procedure.wordEmpty⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) ?_
  intro a
  change boolCode a.bits.isEmpty = boolCode (decide (a=0))
  by_cases h : a=0
  · simp [h]
  · have hh : a.bits≠[] := by
      intro e
      have he := congrArg wordValue e
      simp only [wordValue_bits,wordValue] at he
      exact h he
    cases he : a.bits with
    | nil => exact (hh he).elim
    | cons b w => simp [show a≠0 from h]

@[fun_prop] theorem intZero : Poly (fun a : ℤ => decide (a=0)) := by
  have h := natZero.comp intAbs
  exact h.of_eq (by intro a;simp)

@[fun_prop] theorem boolNot : Poly Bool.not := by
  have h : Poly (fun a : Bool => if a then false else true) := by fun_prop
  exact h.of_eq (by intro a;cases a <;> rfl)
@[fun_prop] theorem boolAnd : Poly (fun a : Bool×Bool => a.1 && a.2) := by
  have h : Poly (fun a : Bool×Bool => if a.1 then a.2 else false) := by fun_prop
  exact h.of_eq (by intro a;cases a.1 <;> rfl)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

@[simp] lemma unary_code_length (n : Unary) : (code n).length=n.val := by
  change (unaryCode n.val).length=n.val
  simp
@[simp] lemma nat_code_length (n : ℕ) : (code n).length=n.bits.length := rfl
@[simp] lemma prod_code_length {A B : Type} [Coding A] [Coding B] (a : A×B) :
    (code a).length=2*(code a.1).length+1+(code a.2).length := pairCode_length ..

lemma succ_iterate (a n : ℕ) : Nat.succ^[n] a=a+n := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,Nat.add_assoc]

lemma bits_length_le (n : ℕ) : n.bits.length≤n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))

namespace Procedure

def unaryPred : Procedure unaryCode unaryCode Nat.pred where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .drop ()
  bound := TimeBound.variable+1
  correct a := by
    refine ⟨1,by simp,?_⟩
    have h := Eval.drop () (single () (unaryCode a))
    convert h using 1
    · funext k
      cases k
      simp [single,unaryCode,List.tail_replicate]
  size a := by simp; omega

end Procedure

namespace Poly
@[fun_prop] theorem unaryToNat : Poly (Unary.val : Unary → ℕ) := by
  have hs : Poly Nat.succ := by
    exact (natAdd.comp (show Poly (fun a : ℕ => (a,1)) by fun_prop)).of_eq (by intro a;rfl)
  have hh := hs.iterate (2*TimeBound.variable) (by
    intro n a i hi
    simp only [succ_iterate,nat_code_length,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_variable,pairCode_length,unaryCode_length]
    have h := add_bits_length a i
    have h' := bits_length_le i
    omega)
  have ht := hh.comp (show Poly (fun a : Unary => (a,(0:ℕ))) by fun_prop)
  exact ht.of_eq (by intro a;simp [succ_iterate])

@[fun_prop] theorem unaryPred : Poly (fun a : Unary => Unary.mk (a.val-1)) :=
  (show Feasible unaryCode unaryCode Nat.pred from ⟨Procedure.unaryPred⟩).recode
    _ _ _ Unary.val (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem unaryZero : Poly (fun a : Unary => decide (a.val=0)) := by
  exact natZero.comp unaryToNat

@[fun_prop] theorem unaryLt : Poly (fun a : Unary×Unary => decide (a.1.val<a.2.val)) := by
  exact natLt.comp (show Poly (fun a : Unary×Unary => (a.1.val,a.2.val)) by fun_prop)

@[fun_prop] theorem unaryLe : Poly (fun a : Unary×Unary => decide (a.1.val≤a.2.val)) := by
  have hh := boolNot.comp (unaryLt.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop))
  exact hh.of_eq (by
    intro a
    by_cases h : a.1.val≤a.2.val
    · simp [h,show ¬a.2.val<a.1.val by omega]
    · simp [h,show a.2.val<a.1.val by omega])

@[fun_prop] theorem unaryEq : Poly (fun a : Unary×Unary => decide (a.1.val=a.2.val)) := by
  have hh := boolAnd.comp (unaryLe.pair
    (unaryLe.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)))
  exact hh.of_eq (by intro a;by_cases h : a.1.val=a.2.val <;> simp_all;omega)

lemma unaryPred_iterate (a : Unary) (n : ℕ) :
    (fun a : Unary => Unary.mk (a.val-1))^[n] a=Unary.mk (a.val-n) := by
  induction n with
  | zero => cases a;rfl
  | succ n ih => simp [iterate_succ_apply',ih,Nat.sub_sub ]

@[fun_prop] theorem unarySub : Poly (fun a : Unary×Unary => Unary.mk (a.1.val-a.2.val)) := by
  have hh := unaryPred.iterate TimeBound.variable (by
    intro n a i hi
    simp only [unaryPred_iterate,unary_code_length,TimeBound.eval_variable,pairCode_length,
      unaryCode_length]
    omega)
  have ht := hh.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)
  exact ht.of_eq (by intro a;exact unaryPred_iterate _ _)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma int_add_bits_le (a b : ℤ) : (a+b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length :=
  (nat_bits_mono (Int.natAbs_add_le a b)).trans (add_bits_length a.natAbs b.natAbs)

lemma int_mul_bits_le (a b : ℤ) : (a*b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length := by
  simpa only [Int.natAbs_mul, wordValue_bits] using product_bits_length a.natAbs.bits b.natAbs.bits

@[simp] lemma int_code_length (a : ℤ) : (code a).length=a.natAbs.bits.length+3 := intCode_length a

lemma powerStep_iterate (a : ℤ×ℤ) (n : ℕ) :
    (fun a : ℤ×ℤ => (a.1,a.2*a.1))^[n] a=(a.1,a.2*a.1^n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,pow_succ,mul_assoc]

lemma int_pow_bits_le (a : ℤ) (n : ℕ) : (a^n).natAbs.bits.length≤1+n*a.natAbs.bits.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hh := int_mul_bits_le (a^n) a
    nlinarith only [ih,hh]

namespace Poly

@[fun_prop] theorem intPow : Poly (fun a : ℤ×Unary => a.1^a.2.val) := by
  have hs : Poly (fun a : ℤ×ℤ => (a.1,a.2*a.1)) := by fun_prop
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [powerStep_iterate,prod_code_length,int_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hh := int_mul_bits_le a.2 (a.1^i)
    have hp := int_pow_bits_le a.1 i
    have hin := Nat.mul_le_mul_right a.1.natAbs.bits.length hi
    nlinarith only [hh,hp,hin,Nat.zero_le (a.1.natAbs.bits.length^2),
      Nat.zero_le (a.2.natAbs.bits.length^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : ℤ×Unary => (a.2,(a.1,(1:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [powerStep_iterate])

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

def sumStep (a : List ℤ×ℤ) : List ℤ×ℤ := (a.1.tail,a.2+a.1.headD 0)

lemma sumStep_code_le (a : List ℤ×ℤ) : (code (sumStep a)).length≤(code a).length := by
  rcases a with ⟨l,z⟩
  cases l with
  | nil => simp [sumStep]
  | cons x l =>
    have hh := int_add_bits_le z x
    simp only [sumStep,List.tail_cons,List.headD_cons,prod_code_length,int_code_length]
    change 2*(listCode code l).length+1+(z+x).natAbs.bits.length+3≤
      2*(listCode code (x::l)).length+1+z.natAbs.bits.length+3
    simp only [listCode_cons,List.length_append,codeWord_length,int_code_length]
    omega

lemma sumStep_code_iterate_le (a : List ℤ×ℤ) (n : ℕ) :
    (code (sumStep^[n] a)).length≤(code a).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact (sumStep_code_le _).trans ih

lemma sumStep_iterate_length (l : List ℤ) (z : ℤ) :
    sumStep^[l.length] (l,z)=([],z+l.sum) := by
  induction l generalizing z with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp only [sumStep,List.tail_cons,List.headD_cons,ih,List.sum_cons]
    simp [add_assoc]

namespace Poly
@[fun_prop] theorem listSum : Poly (List.sum : List ℤ → ℤ) := by
  have hs : Poly sumStep := by unfold sumStep; fun_prop
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := sumStep_code_iterate_le a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have hm := (show Poly (Prod.snd : List ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : List ℤ => (Unary.mk a.length,(a,(0:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [sumStep_iterate_length])

end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI/Computability/RationalHitting/DenseDeterminant.lean
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma list_code_length_nil {A : Type} [Coding A] : (code ([] : List A)).length=0 := rfl
@[simp] lemma list_code_cons {A : Type} [Coding A] (a : A) (l : List A) :
    (code (a::l)).length=2*(code a).length+1+(code l).length := by
  change (listCode code (a::l)).length=2*(code a).length+1+(listCode code l).length
  simp

lemma code_le_of_mem {A : Type} [Coding A] {a : A} {l : List A} (h : a∈l) :
    (code a).length≤(code l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.mem_cons] at h
    simp only [list_code_cons]
    rcases h with rfl|h
    · omega
    · have hh:=ih h;omega

lemma list_code_length_le {A : Type} [Coding A] (l : List A) (B : ℕ)
    (h : ∀ a∈l,(code a).length≤B) : (code l).length≤l.length*(2*B+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (by intro b hb;exact h b (by simp [hb]))
    simp only [list_code_cons,List.length_cons]
    nlinarith only [ha,hl]

lemma drop_headD_getElem {A : Type} (l : List A) (z : A) (i : ℕ) (hi : i<l.length) :
    (l.drop i).headD z=l[i] := by
  rw [List.headD_eq_getD,List.getD_eq_getElem]
  · exact List.getElem_drop
  · simp;omega

lemma finRows_access {A : Type} (z : A) {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (((List.finRange n).map f).drop i.val).headD z=f i := by
  rw [drop_headD_getElem _ _ i.val (by simp)]
  simp

lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

lemma range_map_to_finRange {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f=(List.finRange n).map (fun i=>f i.val) := by
  rw [←finRange_map_val,List.map_map]
  rfl

structure DenseSquare where
  dim : ℕ
  val : Matrix (Fin dim) (Fin dim) ℤ

def DenseSquare.rows (a : DenseSquare) : List (List ℤ) :=
  (List.finRange a.dim).map fun i => (List.finRange a.dim).map fun j => a.val i j

instance : Coding DenseSquare := ⟨fun a => code (Unary.mk a.dim,a.rows)⟩

instance : Inhabited DenseSquare := ⟨⟨0,0⟩⟩

def DenseSquare.get (a : DenseSquare) (i j : ℕ) : ℤ :=
  if hi : i<a.dim then if hj : j<a.dim then a.val ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

@[simp] lemma DenseSquare.get_fin (a : DenseSquare) (i j : Fin a.dim) :
    a.get i.val j.val=a.val i j := by simp [DenseSquare.get]

lemma DenseSquare.rows_get (a : DenseSquare) (i j : ℕ) :
    (((a.rows.drop i).headD []).drop j).headD 0=a.get i j := by
  unfold DenseSquare.get
  by_cases hi : i<a.dim
  · rw [dite_eq_left hi]
    have he := finRows_access ([] : List ℤ) (fun i : Fin a.dim =>
      (List.finRange a.dim).map (fun j => a.val i j)) ⟨i,hi⟩
    change (List.drop j ((List.drop i a.rows).headD [])).headD 0 = _
    change (a.rows.drop i).headD [] = (List.finRange a.dim).map (fun j => a.val ⟨i,hi⟩ j) at he
    rw [he]
    by_cases hj : j<a.dim
    · rw [dite_eq_left hj]
      exact finRows_access 0 _ ⟨j,hj⟩
    · rw [dite_eq_right hj,List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hj)]
      rfl
  · rw [dite_eq_right hi]
    have he : a.rows.drop i=[] := List.drop_eq_nil_iff.mpr (by simpa [rows] using Nat.le_of_not_lt hi)
    rw [he];simp

lemma DenseSquare.dim_le_code (a : DenseSquare) : a.dim≤(code a).length := by
  change a.dim≤(code (Unary.mk a.dim,a.rows)).length
  simp only [prod_code_length,unary_code_length];omega

lemma DenseSquare.entry_bits_le_code (a : DenseSquare) (i j : Fin a.dim) :
    (a.val i j).natAbs.bits.length≤(code a).length := by
  have hi : ((List.finRange a.dim).map (fun j => a.val i j))∈a.rows := by
    exact List.mem_map.mpr ⟨i,by simp,rfl⟩
  have hj : a.val i j∈((List.finRange a.dim).map (fun j => a.val i j)) := by simp
  have h := (code_le_of_mem hj).trans (code_le_of_mem hi)
  change _≤(code (Unary.mk a.dim,a.rows)).length
  simp only [int_code_length] at h
  simp only [prod_code_length,unary_code_length]
  omega

lemma DenseSquare.get_bits_le_code (a : DenseSquare) (i j : ℕ) :
    (a.get i j).natAbs.bits.length≤(code a).length := by
  unfold DenseSquare.get
  split_ifs with hi hj
  · exact a.entry_bits_le_code ⟨i,hi⟩ ⟨j,hj⟩
  all_goals simp

lemma DenseSquare.code_length_le (a : DenseSquare) (b : ℕ)
    (h : ∀ i j,(a.val i j).natAbs.bits.length≤b) :
    (code a).length≤4*a.dim^2*b+14*a.dim^2+3*a.dim+1 := by
  have hr : ∀ l∈a.rows,(code l).length≤a.dim*(2*b+7) := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    have hh := list_code_length_le ((List.finRange a.dim).map (fun j => a.val i j)) (b+3)
      (by intro x hx;obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx;simp only [int_code_length];have := h i j;omega)
    convert hh using 1 ; simp only [List.length_map,List.length_finRange] ; ring
  have hl := list_code_length_le a.rows (a.dim*(2*b+7)) hr
  have hlen : a.rows.length=a.dim := by simp [rows]
  rw [hlen] at hl
  change (code (Unary.mk a.dim,a.rows)).length≤_
  simp only [prod_code_length,unary_code_length]
  nlinarith only [hl]

namespace Poly
@[fun_prop] theorem denseDim : Poly (fun a : DenseSquare => Unary.mk a.dim) :=
  (Feasible.fst (code : Unary→List Bool) (code : List (List ℤ)→List Bool)).recode
    _ _ _ (fun a => (Unary.mk a.dim,a.rows)) (by intro a;rfl) (by intro a;rfl)
@[fun_prop] theorem denseRows : Poly DenseSquare.rows :=
  (Feasible.snd (code : Unary→List Bool) (code : List (List ℤ)→List Bool)).recode
    _ _ _ (fun a => (Unary.mk a.dim,a.rows)) (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem denseGet : Poly (fun a : DenseSquare×(Unary×Unary) => a.1.get a.2.1.val a.2.2.val) := by
  have hr := (listGetD ([] : List ℤ)).comp
    (show Poly (fun a : DenseSquare×(Unary×Unary) => (a.2.1,a.1.rows)) by fun_prop)
  have hh := (listGetD (0 : ℤ)).comp
    ((show Poly (fun a : DenseSquare×(Unary×Unary) => a.2.2) by fun_prop).pair hr)
  exact hh.of_eq (fun a => a.1.rows_get _ _)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

namespace Poly
variable {A : Type} [Coding A]

theorem denseBuild {n : A → Unary} {f : A×(Unary×Unary) → ℤ}
    (hn : Poly n) (hf : Poly f) :
    Poly (fun a : A => (⟨(n a).val,fun i j => f (a,(⟨i.val⟩,⟨j.val⟩))⟩ : DenseSquare)) := by
  have hc : Poly (fun a : (A×Unary)×Unary => f (a.1.1,(a.1.2,a.2))) :=
    hf.comp (by fun_prop)
  have hr := hc.tabulate.comp
    ((hn.comp (show Poly (Prod.fst : A×Unary → A) from fst)).pair
      (show Poly (fun a : A×Unary => a) from id))
  have hm := hr.tabulate.comp (hn.pair (show Poly (fun a : A => a) from id))
  have hh := hn.pair hm
  refine hh.recode _ _ _ _root_.id (by intro a;rfl) ?_
  intro a
  change code (n a,(List.range (n a).val).map (fun i =>
      (List.range (n a).val).map (fun j => f (a,(⟨i⟩,⟨j⟩))))) =
    code ((n a), (List.finRange (n a).val).map (fun i =>
      (List.finRange (n a).val).map (fun j => f (a,(⟨i.val⟩,⟨j.val⟩)))))
  simp only [range_map_to_finRange]

theorem sumRange {f : A×Unary → ℤ} (hf : Poly f) :
    Poly (fun a : Unary×A => ((List.range a.1.val).map (fun i => f (a.2,⟨i⟩))).sum) :=
  listSum.comp hf.tabulate

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function
open scoped BigOperators

def DenseSquare.of {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : DenseSquare := ⟨n,A⟩

def DenseSquare.step (A F : DenseSquare) : DenseSquare :=
  ⟨A.dim, BirdDet.Spec.stepEntry A.val (fun i j => F.get i.val j.val)⟩

@[simp] lemma DenseSquare.step_dim (A F : DenseSquare) : (A.step F).dim=A.dim := rfl
@[simp] lemma DenseSquare.step_of {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ) :
    (DenseSquare.of A).step (DenseSquare.of F)=DenseSquare.of (BirdDet.Spec.stepEntry A F) := by
  simp [DenseSquare.step,DenseSquare.of,DenseSquare.get]

lemma sum_diag_range (A : DenseSquare) (F : DenseSquare) (i : Fin A.dim) :
    ((List.range A.dim).map (fun k => if i.val<k then F.get k k else 0)).sum =
      ∑ k ∈ Finset.Ioi i, F.get k.val k.val := by
  rw [range_map_to_finRange,←List.ofFn_eq_map,List.sum_ofFn]
  simp [←Finset.sum_filter,Finset.filter_lt_eq_Ioi]

lemma sum_product_range (A : DenseSquare) (F : DenseSquare) (i j : Fin A.dim) :
    ((List.range A.dim).map (fun k => if i.val<k then F.get i.val k*A.get k j.val else 0)).sum =
      ∑ k ∈ Finset.Ioi i, F.get i.val k.val*A.val k j := by
  rw [range_map_to_finRange,←List.ofFn_eq_map,List.sum_ofFn]
  simp [←Finset.sum_filter,Finset.filter_lt_eq_Ioi]

namespace Poly

@[fun_prop] theorem denseStep : Poly (fun a : DenseSquare×DenseSquare => a.1.step a.2) := by
  have hd : Poly (fun a : ((DenseSquare×DenseSquare)×(Unary×Unary))×Unary =>
      if a.1.2.1.val<a.2.val then a.1.1.2.get a.2.val a.2.val else (0:ℤ)) := by
    have ht := unaryLt.comp (show Poly (fun a : ((DenseSquare×DenseSquare)×(Unary×Unary))×Unary =>
      (a.1.2.1,a.2)) by fun_prop)
    have hg := denseGet.comp (show Poly (fun a : ((DenseSquare×DenseSquare)×(Unary×Unary))×Unary =>
      (a.1.1.2,(a.2,a.2))) by fun_prop)
    exact (ht.cond hg (const 0)).of_eq (by intro a;simp)
  have hp : Poly (fun a : ((DenseSquare×DenseSquare)×(Unary×Unary))×Unary =>
      if a.1.2.1.val<a.2.val then a.1.1.2.get a.1.2.1.val a.2.val *
        a.1.1.1.get a.2.val a.1.2.2.val else (0:ℤ)) := by
    have ht := unaryLt.comp (show Poly (fun a : ((DenseSquare×DenseSquare)×(Unary×Unary))×Unary =>
      (a.1.2.1,a.2)) by fun_prop)
    have hg1 := denseGet.comp (show Poly (fun a : ((DenseSquare×DenseSquare)×(Unary×Unary))×Unary =>
      (a.1.1.2,(a.1.2.1,a.2))) by fun_prop)
    have hg2 := denseGet.comp (show Poly (fun a : ((DenseSquare×DenseSquare)×(Unary×Unary))×Unary =>
      (a.1.1.1,(a.2,a.1.2.2))) by fun_prop)
    exact (ht.cond (intMul.comp (hg1.pair hg2)) (const 0)).of_eq (by intro a;simp)
  have hn := denseDim.comp (show Poly (fun a : (DenseSquare×DenseSquare)×(Unary×Unary) => a.1.1) by fun_prop)
  have hs1 := hd.sumRange.comp (hn.pair (show Poly (fun a : (DenseSquare×DenseSquare)×(Unary×Unary) => a) from id))
  have hs2 := hp.sumRange.comp (hn.pair (show Poly (fun a : (DenseSquare×DenseSquare)×(Unary×Unary) => a) from id))
  have hget := denseGet.comp (show Poly (fun a : (DenseSquare×DenseSquare)×(Unary×Unary) => (a.1.1,a.2)) by fun_prop)
  have he := intAdd.comp ((intMul.comp ((intNeg.comp hs1).pair hget)).pair hs2)
  have hh := denseBuild (denseDim.comp (show Poly (Prod.fst : DenseSquare×DenseSquare → DenseSquare) from fst)) he
  refine hh.of_eq ?_
  intro a
  congr 1
  funext i j
  simp only [sum_diag_range,sum_product_range,DenseSquare.get_fin]
  rfl

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma abs_le_pow_of_bits_le (z : ℤ) (b : ℕ) (h : z.natAbs.bits.length≤b) :
    |z|≤(2:ℤ)^b := by
  rw [Nat.size_eq_bits_len] at h
  have hh := (Nat.size_le.mp h).le
  rw [←Int.natCast_natAbs]
  exact_mod_cast hh

lemma bits_le_of_abs_le_pow (z : ℤ) (b : ℕ) (h : |z|≤(2:ℤ)^b) :
    z.natAbs.bits.length≤b+1 := by
  rw [←Int.natCast_natAbs] at h
  have hn : z.natAbs≤2^b := by exact_mod_cast h
  calc _ ≤ (2^b).bits.length := nat_bits_mono hn
       _ = b+1 := by rw [Nat.size_eq_bits_len,Nat.size_pow]

lemma DenseSquare.get_abs_le (A : DenseSquare) (i j : ℕ) :
    |A.get i j|≤(2:ℤ)^(code A).length :=
  abs_le_pow_of_bits_le _ _ (A.get_bits_le_code i j)

lemma DenseSquare.step_get_bound (A F : DenseSquare) (B C : ℕ)
    (hA : ∀ i j,|A.get i j|≤B) (hF : ∀ i j,|F.get i j|≤C) (i j : ℕ) :
    |(A.step F).get i j|≤(2*A.dim*B*C:ℕ) := by
  have he : ∀ u v : Fin A.dim, |A.val u v|≤(B:ℤ) := by
    intro u v
    have hh := hA u.val v.val
    rw [DenseSquare.get_fin] at hh
    exact hh
  have hh := DeterminantAlgorithm.step_bound A.val (fun u v => F.get u.val v.val) B C he
    (fun u v => hF u.val v.val)
  change |(if hi : i<A.dim then if hj : j<A.dim then
    BirdDet.Spec.stepEntry A.val (fun u v => F.get u.val v.val) ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0)|≤_
  split_ifs with hi hj
  · exact hh ⟨i,hi⟩ ⟨j,hj⟩
  all_goals simp only [abs_zero]; positivity

lemma DenseSquare.iterate_get_bound (A F : DenseSquare) (b : ℕ)
    (hA : ∀ i j,|A.get i j|≤(2:ℤ)^b) (hF : ∀ i j,|F.get i j|≤(2:ℤ)^b)
    (k i j : ℕ) : |((A.step)^[k] F).get i j|≤(2:ℤ)^(b+k*(1+A.dim+b)) := by
  induction k generalizing i j with
  | zero => simpa using hF i j
  | succ k ih =>
    rw [iterate_succ_apply']
    have hf : 2*A.dim*2^b≤2^(1+A.dim+b) := by
      calc _ ≤2*2^A.dim*2^b := Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (DeterminantAlgorithm.self_le_two_pow A.dim))
           _ = _ := by rw [pow_add,pow_add];norm_num
    have ht := A.step_get_bound ((A.step)^[k] F) (2^b) (2^(b+k*(1+A.dim+b)))
      (by simpa using hA) (by intro u v;simpa using ih u v) i j
    calc _ ≤ ((2*A.dim*2^b*2^(b+k*(1+A.dim+b)):ℕ):ℤ) := ht
         _ ≤ ((2^(1+A.dim+b)*2^(b+k*(1+A.dim+b)):ℕ):ℤ) := by
           exact_mod_cast Nat.mul_le_mul_right (2^(b+k*(1+A.dim+b))) hf
         _ = _ := by push_cast;rw [←pow_add];congr 1;ring

lemma DenseSquare.iterate_dim (A F : DenseSquare) (k : ℕ) :
    ((A.step)^[k+1] F).dim=A.dim := by rw [iterate_succ_apply'];rfl

lemma DenseSquare.iterate_code_bound (A F : DenseSquare) (b k : ℕ)
    (hA : (code A).length≤b) (hF : (code F).length≤b) :
    (code ((A.step)^[k+1] F)).length≤
      4*A.dim^2*(b+(k+1)*(1+A.dim+b)+1)+14*A.dim^2+3*A.dim+1 := by
  have hg := DenseSquare.iterate_get_bound A F b
    (fun i j => abs_le_pow_of_bits_le _ _ ((A.get_bits_le_code i j).trans hA))
    (fun i j => abs_le_pow_of_bits_le _ _ ((F.get_bits_le_code i j).trans hF)) (k+1)
  have hh := DenseSquare.code_length_le ((A.step)^[k+1] F) (b+(k+1)*(1+A.dim+b)+1)
    (by
      intro i j
      apply bits_le_of_abs_le_pow
      rw [←DenseSquare.get_fin ((A.step)^[k+1] F) i j]
      exact hg i.val j.val)
  simpa only [DenseSquare.iterate_dim] using hh

def birdState (a : DenseSquare×DenseSquare) : DenseSquare×DenseSquare := (a.1,a.1.step a.2)

lemma birdState_iterate (a : DenseSquare×DenseSquare) (k : ℕ) :
    birdState^[k] a=(a.1,(a.1.step)^[k] a.2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply',ih,birdState]

lemma birdState_iterate_size (n : ℕ) (a : DenseSquare×DenseSquare) (i : ℕ) (hi : i≤n) :
    (code (birdState^[i] a)).length≤
      (64*(TimeBound.variable+1)^4).eval ((pairCode unaryCode code (n,a)).length+1) := by
  let L := (pairCode unaryCode code (n,a)).length+1
  have hL : L=2*n+2+2*(code a.1).length+1+(code a.2).length := by
    simp [L,pairCode_length,unaryCode_length,prod_code_length];omega
  have hA : (code a.1).length≤L := by omega
  have hF : (code a.2).length≤L := by omega
  have hn : n≤L := by omega
  have hd : a.1.dim≤L := a.1.dim_le_code.trans hA
  simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,
    TimeBound.eval_variable]
  change _≤64*(L+1)^4
  rw [birdState_iterate,prod_code_length]
  cases i with
  | zero => simp;nlinarith only [hA,hF,Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4)]
  | succ k =>
    have hh := a.1.iterate_code_bound a.2 L k hA hF
    have hek : L+(k+1)*(1+a.1.dim+L)+1≤2*(L+1)^2 := by
      have hk : k+1≤L := hi.trans hn
      have hm := Nat.mul_le_mul hk (show 1+a.1.dim+L≤1+L+L by omega)
      nlinarith only [hm]
    have hm := Nat.mul_le_mul (Nat.pow_le_pow_left hd 2) hek
    have h2 := Nat.pow_le_pow_left hd 2
    nlinarith only [hh,hm,h2,hd,hA,Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4)]

namespace Poly
@[fun_prop] theorem birdState_poly : Poly birdState :=
  (show Poly (Prod.fst : DenseSquare×DenseSquare → DenseSquare) from fst).pair denseStep

@[fun_prop] theorem birdStages : Poly (fun a : Unary×DenseSquare => (a.2.step)^[a.1.val] a.2) := by
  have hh := birdState_poly.iterate (64*(TimeBound.variable+1)^4) birdState_iterate_size
  have hs := (show Poly (Prod.snd : DenseSquare×DenseSquare → DenseSquare) from snd).comp
    (hh.comp (show Poly (fun a : Unary×DenseSquare => (a.1,(a.2,a.2))) by fun_prop))
  exact hs.of_eq (by intro a;simp [birdState_iterate])
end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

def DenseSquare.detAlgorithm (A : DenseSquare) : ℤ :=
  if A.dim=0 then 1 else (-1:ℤ)^(A.dim-1)*((A.step)^[A.dim-1] A).get 0 0

lemma DenseSquare.iterate_of {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    ((DenseSquare.of A).step)^[k] (DenseSquare.of A)=
      DenseSquare.of ((BirdDet.Spec.stepEntry A)^[k] A) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',ih,DenseSquare.step_of,iterate_succ_apply']

lemma DenseSquare.detAlgorithm_eq (A : DenseSquare) : A.detAlgorithm=A.val.det := by
  obtain ⟨n,A⟩:=A
  change (DenseSquare.of A).detAlgorithm=A.det
  rw [←DeterminantAlgorithm.spec_eq_det]
  cases n with
  | zero => simp [DenseSquare.detAlgorithm,DenseSquare.of,BirdDet.Spec.birdDetSpec_zero]
  | succ k =>
    rw [BirdDet.Spec.birdDetSpec_succ]
    unfold DenseSquare.detAlgorithm
    change (if k+1=0 then (1:ℤ) else (-1:ℤ)^((k+1)-1)*
      (((DenseSquare.of A).step)^[(k+1)-1] (DenseSquare.of A)).get 0 0)=_
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,DenseSquare.iterate_of]
    simp [DenseSquare.get,DenseSquare.of]

namespace Poly
@[fun_prop] theorem denseDet : Poly (fun A : DenseSquare => A.val.det) := by
  have hn := unaryPred.comp denseDim
  have hs := birdStages.comp (hn.pair (show Poly (fun A : DenseSquare => A) from id))
  have he := denseGet.comp (hs.pair (const ((⟨0⟩:Unary),(⟨0⟩:Unary))))
  have hsign := intPow.comp ((const (-1:ℤ)).pair hn)
  have hv := intMul.comp (hsign.pair he)
  have hz := unaryZero.comp denseDim
  exact (hz.cond (const (1:ℤ)) hv).of_eq (by
    intro A
    simpa only [decide_eq_true_eq,DenseSquare.detAlgorithm] using A.detAlgorithm_eq)
end Poly
end RationalHitting.StackLanguage

end OAI

end

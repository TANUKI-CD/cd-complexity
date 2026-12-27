-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Computability.QuantumFactoring.NativeAIGModel

-- OAI/Computability/QuantumFactoring/NativeAIGProcedures.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure
abbrev refCode := prodCode Nat.bits boolCode
abbrev keyCode := prodCode refCode refCode
abbrev entryCode := prodCode keyCode Nat.bits
def declView : Decl→Unit⊕(ℕ⊕Key)
  | .zero=>.inl ()
  | .atom i=>.inr (.inl i)
  | .gate a b=>.inr (.inr (a,b))
def declCode (d : Decl) := sumCode emptyCode (sumCode Nat.bits keyCode) (declView d)
def graphCode (g : Graph) := prodCode (listCode declCode) (listCode entryCode) (g.decls,g.cache)

namespace Emission
open Procedure
noncomputable def refEq : Procedure (prodCode refCode refCode) boolCode
    (fun x=>decide (x.1=x.2)) := prodEq binaryEq (ofBool₂ boolCode fun a b=>decide (a=b))
noncomputable def keyEq : Procedure (prodCode keyCode keyCode) boolCode
    (fun x=>decide (x.1=x.2)) := prodEq refEq refEq
noncomputable def lookupP : Procedure (prodCode keyCode (listCode entryCode)) (optionCode Nat.bits)
    (fun x=>lookup x.1 x.2) :=
  (association ((0,false),(0,false)) 0 keyEq).congrFun (by
    rintro ⟨k,es⟩
    induction es with
    | nil=>rfl
    | cons e es ih=>simp only [assocLookup,lookup,ih])
noncomputable def decls : Procedure graphCode (listCode declCode) Graph.decls :=
  ((first (listCode declCode) (listCode entryCode)).precompose (fun g : Graph=>(g.decls,g.cache)))
noncomputable def cache : Procedure graphCode (listCode entryCode) Graph.cache :=
  ((second (listCode declCode) (listCode entryCode)).precompose (fun g : Graph=>(g.decls,g.cache)))
noncomputable def packGraph : Procedure (prodCode (listCode declCode) (listCode entryCode)) graphCode
    (fun x=>Graph.mk x.1 x.2) := (identity _).result (by intro x;rfl)
noncomputable def atomDecl : Procedure Nat.bits declCode Decl.atom :=
  (prepend Nat.bits [true,false]).result (by intro x;rfl)
noncomputable def gateDecl : Procedure keyCode declCode (fun x=>Decl.gate x.1 x.2) :=
  (prepend keyCode [true,true]).result (by intro x;rfl)
noncomputable def zeroDecl : Procedure declCode boolCode (fun x=>decide (x=Decl.zero)) :=
  ((casesSum (Procedure.constant emptyCode boolCode true)
    (Procedure.constant (sumCode Nat.bits keyCode) boolCode false)).precompose declView).congrFun
      (by intro x;cases x <;> rfl)
noncomputable def singleton {α : Type} (ea : α→List Bool) : Procedure ea (listCode ea) (fun a=>[a]) :=
  ((listCons ea).comp ((identity ea).pair (Procedure.constant ea (listCode ea) [])))
noncomputable def emptyP : Procedure emptyCode graphCode (fun _=>empty) :=
  Procedure.constant emptyCode graphCode empty
noncomputable def atomP : Procedure (prodCode graphCode Nat.bits) (prodCode graphCode refCode)
    (fun x=>atom x.1 x.2) := by
  let r:=first graphCode Nat.bits
  let i:=second graphCode Nat.bits
  let ds:=decls.comp r
  let cs:=cache.comp r
  let nd:=(listAppend declCode .zero).comp (ds.pair ((singleton declCode).comp (atomDecl.comp i)))
  let nr:=((listLength declCode .zero).comp ds).pair (Procedure.constant _ boolCode false)
  exact ((packGraph.comp (nd.pair cs)).pair nr).congrFun (by intro x;rfl)
noncomputable def addGateP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>addGate x.1 x.2.1 x.2.2) := by
  let r:=first graphCode keyCode
  let k:=second graphCode keyCode
  let ds:=decls.comp r
  let cs:=cache.comp r
  let sz:=(listLength declCode .zero).comp ds
  let nd:=(listAppend declCode .zero).comp (ds.pair ((singleton declCode).comp (gateDecl.comp k)))
  let nc:=(listCons entryCode).comp ((k.pair sz).pair cs)
  let nr:=sz.pair (Procedure.constant _ boolCode false)
  exact ((packGraph.comp (nd.pair nc)).pair nr).congrFun (by intro x;rfl)
noncomputable def constantP : Procedure (prodCode graphCode refCode) (optionCode boolCode)
    (fun x=>constant x.1 x.2) := by
  let r:=first graphCode refCode
  let a:=second graphCode refCode
  let idx:=(first Nat.bits boolCode).comp a
  let inv:=(second Nat.bits boolCode).comp a
  let d:=(listGet declCode .zero).comp (idx.pair (decls.comp r))
  exact (conditional (zeroDecl.comp d) ((optionSome boolCode).comp inv)
    (Procedure.constant _ (optionCode boolCode) none)).congrFun (by
      rintro ⟨g,⟨i,b⟩⟩
      simp only [Function.comp_apply,decide_eq_true_eq]
      have he : (g.decls.drop i).headD Decl.zero=g.decls[i]?.getD Decl.zero := by
        rw [List.headD_eq_head?_getD,List.head?_drop]
      rw [he]
      unfold constant
      cases g.decls[i]?.getD Decl.zero <;> simp)
end Emission
end ExactQuantumFactoring.NativeAIG

end



end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGGateProcedure.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG.Emission
open BitStackProgram BitStackProgram.Procedure
noncomputable def optionTrue : Procedure (optionCode boolCode) boolCode
    (fun x=>x=some true) :=
  (optionGet boolCode false).congrFun (by intro x;cases x with
    | none=>rfl
    | some b=>cases b <;> rfl)
noncomputable def optionFalse : Procedure (optionCode boolCode) boolCode
    (fun x=>x=some false) :=
  (optionCases (Procedure.constant emptyCode boolCode false) boolNot).congrFun
    (by intro x;cases x with
    | none=>rfl
    | some b=>cases b <;> rfl)
noncomputable def goP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>go x.1 x.2.1 x.2.2) := by
  let r:=first graphCode keyCode
  let k:=second graphCode keyCode
  let a:=(first refCode refCode).comp k
  let b:=(second refCode refCode).comp k
  let ca:=constantP.comp (r.pair a)
  let cb:=constantP.comp (r.pair b)
  let lk:=lookupP.comp (k.pair (cache.comp r))
  let z:=r.pair (Procedure.constant _ refCode (0,false))
  let ra:=r.pair a
  let rb:=r.pair b
  let cm:=(binaryEq.comp (((first Nat.bits boolCode).comp a).pair
    ((first Nat.bits boolCode).comp b)))
  let ci:=((ofBool₂ boolCode (fun a b=>decide (a=b))).comp
    (((second Nat.bits boolCode).comp a).pair ((second Nat.bits boolCode).comp b)))
  let twins:=conditional cm (conditional ci ra z) addGateP
  let rest:=conditional (boolOr.comp ((optionFalse.comp ca).pair (optionFalse.comp cb))) z
    (conditional (optionTrue.comp ca) rb (conditional (optionTrue.comp cb) ra twins))
  let hit:=r.pair (((optionGet Nat.bits 0).comp lk).pair (Procedure.constant _ boolCode false))
  exact (conditional ((optionIsSome Nat.bits).comp lk) hit rest).congrFun (by
    rintro ⟨g,⟨a,b⟩⟩
    simp only [Function.comp_apply]
    unfold go
    cases hl : lookup (a,b) g.cache with
    | some i=>simp
    | none=>
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,decide_eq_true_eq]
      cases ha : constant g a with
      | none=>
        cases hb : constant g b with
        | none=>simp
        | some bb=>cases bb <;> simp
      | some aa=>cases aa <;> cases hb : constant g b with
        | none=>simp
        | some bb=>cases bb <;> simp)
noncomputable def gateP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>gate x.1 x.2.1 x.2.2) := by
  let r:=first graphCode keyCode
  let k:=second graphCode keyCode
  let a:=(first refCode refCode).comp k
  let b:=(second refCode refCode).comp k
  let t:=binaryLt.comp (((first Nat.bits boolCode).comp a).pair ((first Nat.bits boolCode).comp b))
  exact (conditional t goP (goP.comp (r.pair (b.pair a)))).congrFun
    (by intro x;simp only [Function.comp_apply,decide_eq_true_eq,gate])
end ExactQuantumFactoring.NativeAIG.Emission

end



end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGBoolean.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open Std.Sat
def notRef (a : Ref) : Ref := (a.1,!a.2)
def orGate (r : Graph) (a b : Ref) : Graph×Ref :=
  let s:=gate r (notRef a) (notRef b)
  (s.1,notRef s.2)
def xorGate (r : Graph) (a b : Ref) : Graph×Ref :=
  let s:=gate r a b
  let t:=gate s.1 (notRef a) (notRef b)
  gate t.1 (notRef s.2) (notRef t.2)
lemma or_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g) (i : AIG.BinaryInput g) :
    EPRel (orGate r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert))
      (g.mkOrCached i) := by
  have hs:=gate_rel h (i.invert true true)
  simpa only [EPRel,orGate,AIG.mkOrCached,AIG.BinaryInput.invert,AIG.Ref.not,
    AIG.Ref.flip,Bool.true_xor,notRef] using And.intro hs.1 (congrArg notRef hs.2)
lemma xor_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g) (i : AIG.BinaryInput g) :
    EPRel (xorGate r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert))
      (g.mkXorCached i) := by
  let s:=g.mkGateCached i
  let sr:=gate r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert)
  have hs : EPRel sr s:=gate_rel h i
  let i':=i.cast (AIG.LawfulOperator.le_size (f:=AIG.mkGateCached) g i)
  let t:=s.aig.mkGateCached (i'.invert true true)
  let tr:=gate sr.1 (notRef (i.lhs.gate,i.lhs.invert)) (notRef (i.rhs.gate,i.rhs.invert))
  have ht : EPRel tr t := by
    simpa only [tr,t,i',notRef,AIG.BinaryInput.cast,AIG.BinaryInput.invert,
      AIG.Ref.cast,AIG.Ref.flip,Bool.true_xor] using gate_rel hs.1 (i'.invert true true)
  let a:=s.ref.cast (AIG.LawfulOperator.le_size (f:=AIG.mkGateCached) s.aig (i'.invert true true))
  have hh:=gate_rel ht.1 (⟨a.not,t.ref.not⟩ : AIG.BinaryInput t.aig)
  have ha : (a.not.gate,a.not.invert)=notRef sr.2 := by
    simpa only [a,AIG.Ref.cast,AIG.Ref.not,AIG.Ref.flip,Bool.true_xor,notRef]
      using congrArg notRef hs.2.symm
  have hb : (t.ref.not.gate,t.ref.not.invert)=notRef tr.2 := by
    simpa only [AIG.Ref.not,AIG.Ref.flip,Bool.true_xor,notRef]
      using congrArg notRef ht.2.symm
  change EPRel (gate tr.1 (a.not.gate,a.not.invert) (t.ref.not.gate,t.ref.not.invert)) _ at hh
  rw [ha,hb] at hh
  exact hh

namespace Emission
open BitStackProgram BitStackProgram.Procedure
noncomputable def notRefP : Procedure refCode refCode notRef :=
  ((first Nat.bits boolCode).pair (boolNot.comp (second Nat.bits boolCode)))
noncomputable def orP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>orGate x.1 x.2.1 x.2.2) := by
  let r:=first graphCode keyCode
  let k:=second graphCode keyCode
  let a:=(first refCode refCode).comp k
  let b:=(second refCode refCode).comp k
  let s:=gateP.comp (r.pair ((notRefP.comp a).pair (notRefP.comp b)))
  exact (((first graphCode refCode).comp s).pair
    (notRefP.comp ((second graphCode refCode).comp s))).congrFun (by intro x;rfl)
noncomputable def xorP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>xorGate x.1 x.2.1 x.2.2) := by
  let k:=second graphCode keyCode
  let a:=(first refCode refCode).comp k
  let b:=(second refCode refCode).comp k
  let s:=gateP
  let t:=gateP.comp (((first graphCode refCode).comp s).pair
    ((notRefP.comp a).pair (notRefP.comp b)))
  exact (gateP.comp (((first graphCode refCode).comp t).pair
    ((notRefP.comp ((second graphCode refCode).comp s)).pair
      (notRefP.comp ((second graphCode refCode).comp t))))).congrFun (by intro x;rfl)
end Emission
end ExactQuantumFactoring.NativeAIG

end



end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGFullAdder.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
abbrev Triple := Ref×Ref×Ref
def fullOut (r : Graph) (a b c : Ref) : Graph×Ref :=
  let s:=xorGate r a b
  xorGate s.1 s.2 c
def fullCarry (r : Graph) (a b c : Ref) : Graph×Ref :=
  let s:=xorGate r a b
  let t:=gate s.1 s.2 c
  let u:=gate t.1 a b
  orGate u.1 t.2 u.2
def full (r : Graph) (a b c : Ref) : Graph×(Ref×Ref) :=
  let o:=fullOut r a b c
  let k:=fullCarry o.1 a b c
  (k.1,(o.2,k.2))
lemma fullOut_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g)
    (i : FullAdderInput g) :
    EPRel (fullOut r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert) (i.cin.gate,i.cin.invert))
      (mkFullAdderOut g i) := by
  let s:=g.mkXorCached ⟨i.lhs,i.rhs⟩
  have hs:=xor_rel h (⟨i.lhs,i.rhs⟩ : AIG.BinaryInput g)
  have hh:=xor_rel hs.1 (⟨s.ref,i.cin.cast (AIG.LawfulOperator.le_size (f:=AIG.mkXorCached) ..)⟩ :
    AIG.BinaryInput s.aig)
  change EPRel (xorGate _ (s.ref.gate,s.ref.invert) (i.cin.gate,i.cin.invert)) _ at hh
  rw [←hs.2] at hh
  exact hh
lemma fullCarry_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g)
    (i : FullAdderInput g) :
    EPRel (fullCarry r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert) (i.cin.gate,i.cin.invert))
      (mkFullAdderCarry g i) := by
  let si : AIG.BinaryInput g:=⟨i.lhs,i.rhs⟩
  let s:=g.mkXorCached si
  have hs:=xor_rel h si
  let hsub:=AIG.LawfulOperator.le_size (f:=AIG.mkXorCached) g si
  let ti : AIG.BinaryInput s.aig:=⟨s.ref,i.cin.cast hsub⟩
  let t:=s.aig.mkAndCached ti
  have ht:=gate_rel hs.1 ti
  change EPRel (gate _ (s.ref.gate,s.ref.invert) (i.cin.gate,i.cin.invert)) t at ht
  rw [←hs.2] at ht
  let hlor:=AIG.LawfulOperator.le_size (f:=AIG.mkAndCached) s.aig ti
  let ui : AIG.BinaryInput t.aig:=⟨(i.lhs.cast hsub).cast hlor,(i.rhs.cast hsub).cast hlor⟩
  let u:=t.aig.mkAndCached ui
  have hu:=gate_rel ht.1 ui
  change EPRel (gate _ (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert)) u at hu
  let hror:=AIG.LawfulOperator.le_size (f:=AIG.mkAndCached) t.aig ui
  have hh:=or_rel hu.1 (⟨t.ref.cast hror,u.ref⟩ : AIG.BinaryInput u.aig)
  change EPRel (orGate _ (t.ref.gate,t.ref.invert) (u.ref.gate,u.ref.invert)) _ at hh
  rw [←ht.2,←hu.2] at hh
  exact hh
lemma full_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g)
    (i : FullAdderInput g) :
    Rel (full r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert) (i.cin.gate,i.cin.invert)).1
      (mkFullAdder g i).aig ∧
    (full r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert) (i.cin.gate,i.cin.invert)).2 =
      (((mkFullAdder g i).out.gate,(mkFullAdder g i).out.invert),
        ((mkFullAdder g i).cout.gate,(mkFullAdder g i).cout.invert)) := by
  have ho:=fullOut_rel h i
  have hk:=fullCarry_rel ho.1 (i.cast (AIG.LawfulOperator.le_size (f:=mkFullAdderOut) g i))
  exact ⟨hk.1,congrArg₂ Prod.mk ho.2 hk.2⟩

end ExactQuantumFactoring.NativeAIG
end

end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGBounds.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure

def DeclBound (B : ℕ) : Decl→Prop
  | .zero=>True
  | .atom i=>i≤B
  | .gate a b=>a.1≤B ∧ b.1≤B
structure Bounded (B : ℕ) (r : Graph) : Prop where
  decl_length : r.decls.length≤B
  cache_length : r.cache.length≤B
  decls : ∀d∈r.decls,DeclBound B d
  cache : ∀e∈r.cache,e.1.1.1≤B ∧ e.1.2.1≤B ∧ e.2≤B
lemma DeclBound.mono {A B : ℕ} (h : A≤B) {d : Decl} (hd : DeclBound A d) : DeclBound B d := by
  cases d <;> simp only [DeclBound] at * <;> omega
lemma Bounded.mono {A B : ℕ} {r : Graph} (h : A≤B) (hr : Bounded A r) : Bounded B r :=
  ⟨hr.decl_length.trans h,hr.cache_length.trans h,fun d hd=>(hr.decls d hd).mono h,
    fun e he=>by have hh:=hr.cache e he;omega⟩
lemma lookup_bound {B : ℕ} {es : List (Key×ℕ)}
    (h : ∀e∈es,e.2≤B) (k : Key) {v : ℕ} (hv : lookup k es=some v) : v≤B := by
  induction es with
  | nil=>simp [lookup] at hv
  | cons e es ih=>
    simp only [lookup] at hv
    split_ifs at hv with he
    · cases hv;exact h e (by simp)
    · exact ih (fun a ha=>h a (by simp [ha])) hv
lemma addGate_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+1) (addGate r a b).1 ∧ (addGate r a b).2.1≤B+1 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simp only [addGate,List.length_append,List.length_cons,List.length_nil];have:=h.decl_length;omega
  · simp only [addGate,List.length_cons];have:=h.cache_length;omega
  · intro d hd
    simp only [addGate,List.mem_append,List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact (h.decls d hd).mono (by omega)
    · simp only [DeclBound];omega
  · intro e he
    simp only [addGate,List.mem_cons] at he
    rcases he with rfl | he
    · dsimp only;have:=h.decl_length;omega
    · have:=h.cache e he;omega
  · exact h.decl_length.trans (by omega)
lemma go_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+1) (go r a b).1 ∧ (go r a b).2.1≤B+1 := by
  have hg:=h.mono (Nat.le_add_right B 1)
  unfold go
  cases hl : lookup (a,b) r.cache with
  | some v=>
    dsimp only
    have hv:=lookup_bound (fun e he=>(h.cache e he).2.2) (a,b) hl
    exact ⟨hg,by omega⟩
  | none=>
    dsimp only
    cases hc : constant r a with
    | some a'=>
      cases a' <;> cases hd : constant r b with
      | none=>dsimp only;exact ⟨hg,by omega⟩
      | some b'=>cases b' <;> dsimp only <;> exact ⟨hg,by omega⟩
    | none=>
      cases hd : constant r b with
      | some b'=>cases b' <;> dsimp only <;> exact ⟨hg,by omega⟩
      | none=>
        dsimp only
        split_ifs
        · exact ⟨hg,ha.trans (by omega)⟩
        · exact ⟨hg,Nat.zero_le _⟩
        · exact addGate_bound h a b ha hb
lemma gate_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+1) (gate r a b).1 ∧ (gate r a b).2.1≤B+1 := by
  unfold gate;split <;> exact go_bound h _ _ (by omega) (by omega)
lemma orGate_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+1) (orGate r a b).1 ∧ (orGate r a b).2.1≤B+1 :=
  gate_bound h (notRef a) (notRef b) ha hb
lemma xorGate_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+3) (xorGate r a b).1 ∧ (xorGate r a b).2.1≤B+3 := by
  have hs:=gate_bound h a b ha hb
  have ht:=gate_bound hs.1 (notRef a) (notRef b) (by exact ha.trans (by omega)) (by exact hb.trans (by omega))
  have hh:=gate_bound ht.1 (notRef (gate r a b).2)
    (notRef (gate (gate r a b).1 (notRef a) (notRef b)).2) (by exact hs.2.trans (by omega)) ht.2
  exact hh
lemma fullOut_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b c : Ref)
    (ha : a.1≤B) (hb : b.1≤B) (hc : c.1≤B) :
    Bounded (B+6) (fullOut r a b c).1 ∧ (fullOut r a b c).2.1≤B+6 := by
  have hs:=xorGate_bound h a b ha hb
  exact xorGate_bound hs.1 _ c hs.2 (hc.trans (by omega))
lemma fullCarry_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b c : Ref)
    (ha : a.1≤B) (hb : b.1≤B) (hc : c.1≤B) :
    Bounded (B+6) (fullCarry r a b c).1 ∧ (fullCarry r a b c).2.1≤B+6 := by
  have hs:=xorGate_bound h a b ha hb
  have ht:=gate_bound hs.1 _ c hs.2 (hc.trans (by omega))
  have hu:=gate_bound ht.1 a b (ha.trans (by omega)) (hb.trans (by omega))
  exact orGate_bound hu.1 _ _ (ht.2.trans (by omega)) hu.2
lemma full_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b c : Ref)
    (ha : a.1≤B) (hb : b.1≤B) (hc : c.1≤B) :
    Bounded (B+12) (full r a b c).1 ∧
      (full r a b c).2.1.1≤B+12 ∧ (full r a b c).2.2.1≤B+12 := by
  have ho:=fullOut_bound h a b c ha hb hc
  have hk:=fullCarry_bound ho.1 a b c (ha.trans (by omega)) (hb.trans (by omega)) (hc.trans (by omega))
  exact ⟨hk.1,ho.2.trans (by omega),hk.2⟩
lemma nat_bits_length_bound (n : ℕ) : n.bits.length≤n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self
lemma refCode_length_bound {B : ℕ} (a : Ref) (ha : a.1≤B) : (refCode a).length≤2*B+2 := by
  have hn:=nat_bits_length_bound a.1
  simp only [refCode,prodCode,pairBits_length,boolCode,List.length_singleton]
  omega
lemma keyCode_length_bound {B : ℕ} (k : Key) (ha : k.1.1≤B) (hb : k.2.1≤B) :
    (keyCode k).length≤6*B+7 := by
  have h1:=refCode_length_bound k.1 ha
  have h2:=refCode_length_bound k.2 hb
  change (pairBits (refCode k.1) (refCode k.2)).length≤_
  rw [pairBits_length]
  omega
lemma declCode_length_bound {B : ℕ} (d : Decl) (hd : DeclBound B d) :
    (declCode d).length≤6*B+9 := by
  cases d with
  | zero=>simp [declCode,declView,sumCode,emptyCode]
  | atom i=>
    have hh:=nat_bits_length_bound i
    simp only [DeclBound] at hd
    simp only [declCode,declView,sumCode,List.length_cons];omega
  | gate a b=>
    have hh:=keyCode_length_bound (a,b) hd.1 hd.2
    simp only [declCode,declView,sumCode,List.length_cons];omega
lemma entryCode_length_bound {B : ℕ} (e : Key×ℕ) (h : e.1.1.1≤B ∧ e.1.2.1≤B ∧ e.2≤B) :
    (entryCode e).length≤13*B+15 := by
  have hk:=keyCode_length_bound e.1 h.1 h.2.1
  have hn:=nat_bits_length_bound e.2
  change (pairBits (keyCode e.1) e.2.bits).length≤_
  rw [pairBits_length]
  omega
lemma listCode_length_bound {α : Type} (e : α→List Bool) (xs : List α) (B : ℕ)
    (h : ∀x∈xs,(e x).length≤B) : (listCode e xs).length≤xs.length*(2*B+2)+1 := by
  simpa only [List.map_id] using listCode_length_map_bound e id xs B h
lemma graphCode_length_bound {B : ℕ} {r : Graph} (h : Bounded B r) :
    (graphCode r).length≤100*(B+1)^2 := by
  have hd:=listCode_length_bound declCode r.decls (6*B+9)
    (fun d hd=>declCode_length_bound d (h.decls d hd))
  have hc:=listCode_length_bound entryCode r.cache (13*B+15)
    (fun e he=>entryCode_length_bound e (h.cache e he))
  have hdm:=Nat.mul_le_mul_right (2*(6*B+9)+2) h.decl_length
  have hcm:=Nat.mul_le_mul_right (2*(13*B+15)+2) h.cache_length
  change (pairBits (listCode declCode r.decls) (listCode entryCode r.cache)).length≤_
  rw [pairBits_length]
  nlinarith
end ExactQuantumFactoring.NativeAIG

end



end OAI

end

-- OAI/Computability/QuantumFactoring/Emission.lean
section

namespace OAI

section
namespace ExactQuantumFactoring.NativeAIG
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast

namespace Emission
open BitStackProgram BitStackProgram.Procedure
def tripleCode : Triple→List Bool:=prodCode refCode (prodCode refCode refCode)
noncomputable def fullOutP : Procedure (prodCode graphCode tripleCode) (prodCode graphCode refCode)
    (fun x=>fullOut x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let r:=first graphCode tripleCode
  let abc:=second graphCode tripleCode
  let a:=(first refCode keyCode).comp abc
  let bc:=(second refCode keyCode).comp abc
  let b:=(first refCode refCode).comp bc
  let c:=(second refCode refCode).comp bc
  let s:=xorP.comp (r.pair (a.pair b))
  exact (xorP.comp (((first graphCode refCode).comp s).pair
    (((second graphCode refCode).comp s).pair c))).congrFun (by intro x;rfl)
noncomputable def fullCarryP : Procedure (prodCode graphCode tripleCode) (prodCode graphCode refCode)
    (fun x=>fullCarry x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let r:=first graphCode tripleCode
  let abc:=second graphCode tripleCode
  let a:=(first refCode keyCode).comp abc
  let bc:=(second refCode keyCode).comp abc
  let b:=(first refCode refCode).comp bc
  let c:=(second refCode refCode).comp bc
  let s:=xorP.comp (r.pair (a.pair b))
  let t:=gateP.comp (((first graphCode refCode).comp s).pair
    (((second graphCode refCode).comp s).pair c))
  let u:=gateP.comp (((first graphCode refCode).comp t).pair (a.pair b))
  exact (orP.comp (((first graphCode refCode).comp u).pair
    (((second graphCode refCode).comp t).pair ((second graphCode refCode).comp u)))).congrFun (by intro x;rfl)
noncomputable def fullP : Procedure (prodCode graphCode tripleCode) (prodCode graphCode keyCode)
    (fun x=>full x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let o:=fullOutP
  let abc:=second graphCode tripleCode
  let k:=fullCarryP.comp (((first graphCode refCode).comp o).pair abc)
  exact (((first graphCode refCode).comp k).pair
    (((second graphCode refCode).comp o).pair ((second graphCode refCode).comp k))).congrFun (by intro x;rfl)
end Emission
end ExactQuantumFactoring.NativeAIG

end



end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGVector.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open Std.Sat

def eraseVec {n w : ℕ} {g : AIG (Fin n)} (v : AIG.RefVec g w) : List Ref :=
  List.ofFn (fun i : Fin w=>((v.get i.val i.isLt).gate,(v.get i.val i.isLt).invert))
@[simp] lemma eraseVec_length {n w : ℕ} {g : AIG (Fin n)} (v : AIG.RefVec g w) :
    (eraseVec v).length=w := List.length_ofFn
@[simp] lemma eraseVec_get {n w k : ℕ} {g : AIG (Fin n)} (v : AIG.RefVec g w) (h : k<w) :
    ((eraseVec v).drop k).headD (0,false)=((v.get k h).gate,(v.get k h).invert) := by
  rw [List.headD_eq_head?_getD,List.head?_drop]
  simp [eraseVec,h]
@[simp] lemma eraseVec_cast {n w : ℕ} {g g' : AIG (Fin n)} (v : AIG.RefVec g w)
    (h : g.decls.size≤g'.decls.size) : eraseVec (v.cast h)=eraseVec v := rfl
@[simp] lemma eraseVec_empty {n : ℕ} (g : AIG (Fin n)) : eraseVec (AIG.RefVec.empty (aig:=g))=[] := rfl
@[simp] lemma eraseVec_push {n w : ℕ} {g : AIG (Fin n)} (v : AIG.RefVec g w) (a : AIG.Ref g) :
    eraseVec (v.push a)=eraseVec v++[(a.gate,a.invert)] := by
  rw [eraseVec,List.ofFn_succ_last]
  congr 1
  · congr 1;funext i
    dsimp only [Fin.val_castSucc]
    rw [AIG.RefVec.get_push_ref_lt _ _ _ i.isLt]
  · simp

@[simp] lemma refVec_get_gate {n w : ℕ} {g : AIG (Fin n)} (v : AIG.RefVec g w)
    (idx : ℕ) (h : idx<w) : (v.get idx h).gate=v.refs[idx].gate := by
  cases v;rfl
@[simp] lemma refVec_get_invert {n w : ℕ} {g : AIG (Fin n)} (v : AIG.RefVec g w)
    (idx : ℕ) (h : idx<w) : (v.get idx h).invert=v.refs[idx].invert := by
  cases v;rfl

def VecRel {n w : ℕ} (r : Graph×List Ref) (v : AIG.RefVecEntry (Fin n) w) : Prop :=
  Rel r.1 v.aig ∧ r.2=eraseVec v.vec

def declIsZero : Decl→Bool
  | .zero=>true
  | _=>false
def known (r : Graph) (a : Ref) : Bool:=declIsZero (r.decls[a.1]?.getD .zero)
def countKnown (r : Graph) (as : List Ref) : ℕ := (as.filter (known r)).length
lemma known_eq {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g) (a : AIG.Ref g) :
    known r (a.gate,a.invert) = (match g.decls[a.gate]'a.hgate with | .false=>true | _=>false) := by
  unfold known
  rw [h.1]
  simp only [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem a.hgate,
    Option.map_some,Option.getD_some]
  cases g.decls[a.gate]'a.hgate <;> rfl
end ExactQuantumFactoring.NativeAIG

end



end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGAdd.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
@[simp] lemma countKnown_nil (r : Graph) : countKnown r []=0 := rfl
lemma countKnown_cons (r : Graph) (a : Ref) (as : List Ref) :
    countKnown r (a::as)=(if known r a then 1 else 0)+countKnown r as := by
  simp only [countKnown,List.filter_cons]
  split <;> simp_all [Nat.add_comm]
lemma countKnown_go_eq {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (v : AIG.RefVec g w) (idx acc : ℕ) :
    AIG.RefVec.countKnown.go g v idx acc = acc+countKnown r ((eraseVec v).drop idx) := by
  rw [AIG.RefVec.countKnown.go]
  by_cases hi : idx<w
  · rw [dite_eq_left hi]
    have hl : idx<(eraseVec v).length:=by simpa only [eraseVec_length] using hi
    rw [List.drop_eq_getElem_cons hl,countKnown_cons]
    have he : (eraseVec v)[idx]'hl=((v.get idx hi).gate,(v.get idx hi).invert) := by
      simp [eraseVec]
    rw [he,known_eq hr]
    simp only [refVec_get_gate]
    cases g.decls[v.refs[idx].gate]'(v.hrefs hi) <;>
      simp only [Bool.false_eq_true,↓reduceIte] <;>
      rw [countKnown_go_eq hr v (idx+1)] <;> omega
  · rw [dite_eq_right hi,List.drop_eq_nil_of_le (by simpa only [eraseVec_length] using Nat.le_of_not_gt hi)]
    simp only [countKnown_nil,Nat.add_zero]
termination_by w-idx
@[simp] lemma countKnown_eq {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (v : AIG.RefVec g w) : AIG.RefVec.countKnown g v=countKnown r (eraseVec v) := by
  simpa only [AIG.RefVec.countKnown,List.drop_zero,Nat.zero_add] using countKnown_go_eq hr v 0 0

def addLoop : ℕ→Graph→List Ref→List Ref→ℕ→Ref→List Ref→Graph×List Ref
  | 0,r,_,_,_,_,out=>(r,out)
  | k+1,r,lhs,rhs,curr,cin,out=>
    let s:=full r ((lhs.drop curr).headD (0,false)) ((rhs.drop curr).headD (0,false)) cin
    addLoop k s.1 lhs rhs (curr+1) s.2.2 (out++[s.2.1])
def addBlast (r : Graph) (lhs rhs : List Ref) : Graph×List Ref :=
  addLoop lhs.length r lhs rhs 0 (0,false) []
def add (r : Graph) (lhs rhs : List Ref) : Graph×List Ref :=
  if countKnown r lhs<countKnown r rhs then addBlast r lhs rhs else addBlast r rhs lhs

lemma addLoop_rel {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (lhs rhs : AIG.RefVec g w) (curr : ℕ) (hc : curr≤w) (cin : AIG.Ref g)
    (out : AIG.RefVec g curr) :
    VecRel (addLoop (w-curr) r (eraseVec lhs) (eraseVec rhs) curr (cin.gate,cin.invert) (eraseVec out))
      (blastAdd.go g lhs rhs curr hc cin out) := by
  rw [blastAdd.go]
  by_cases hi : curr<w
  · rw [dite_eq_left hi]
    have hd : w-curr=(w-(curr+1))+1:=by omega
    rw [hd,addLoop,eraseVec_get lhs hi,eraseVec_get rhs hi]
    let i : FullAdderInput g:=⟨lhs.get curr hi,rhs.get curr hi,cin⟩
    let s:=mkFullAdder g i
    have hs:=full_rel hr i
    have hh:=addLoop_rel hs.1 (lhs.cast s.hle) (rhs.cast s.hle) (curr+1) (by omega)
      s.cout ((out.cast s.hle).push s.out)
    simp only [eraseVec_cast,eraseVec_push] at hh
    rw [hs.2]
    exact hh
  · rw [dite_eq_right hi]
    have he : curr=w:=by omega
    subst curr
    rw [Nat.sub_self,addLoop]
    exact ⟨hr,rfl⟩
termination_by w-curr
lemma addBlast_rel {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (i : AIG.BinaryRefVec g w) :
    VecRel (addBlast r (eraseVec i.lhs) (eraseVec i.rhs)) (blastAdd.blast g i) := by
  cases i with
  | mk lhs rhs=>
   simpa only [blastAdd.blast,addBlast,eraseVec_length,Nat.sub_zero,AIG.mkConstCached,
     AIG.RefVec.emptyWithCapacity_eq,eraseVec_empty] using
    addLoop_rel hr lhs rhs 0 (Nat.zero_le _) (g.mkConstCached false) (.emptyWithCapacity w)
lemma add_rel {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (i : AIG.BinaryRefVec g w) :
    VecRel (add r (eraseVec i.lhs) (eraseVec i.rhs)) (blastAdd g i) := by
  cases i with
  | mk lhs rhs=>
    unfold add blastAdd
    rw [countKnown_eq hr,countKnown_eq hr]
    split
    · exact addBlast_rel hr ⟨lhs,rhs⟩
    · exact addBlast_rel hr ⟨rhs,lhs⟩
end ExactQuantumFactoring.NativeAIG

end


end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGAddBounded.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure

def RefsBound (B : ℕ) (xs : List Ref) : Prop := xs.length≤B ∧ ∀a∈xs,a.1≤B
lemma RefsBound.mono {A B : ℕ} {xs : List Ref} (h : A≤B) (hx : RefsBound A xs) : RefsBound B xs :=
  ⟨hx.1.trans h,fun a ha=>(hx.2 a ha).trans h⟩
lemma RefsBound.get {B : ℕ} {xs : List Ref} (hx : RefsBound B xs) (i : ℕ) :
    ((xs.drop i).headD (0,false)).1≤B := by
  cases he : (xs.drop i).head? with
  | none=>simp only [List.headD_eq_head?_getD,he,Option.getD_none];omega
  | some a=>
    rw [List.headD_eq_head?_getD,he,Option.getD_some]
    exact hx.2 a (List.mem_of_mem_drop (List.mem_of_head? he))
lemma RefsBound.push {B : ℕ} {xs : List Ref} (hx : RefsBound B xs) (a : Ref) (ha : a.1≤B+13) :
    RefsBound (B+13) (xs++[a]) := by
  refine ⟨?_,?_⟩
  · simp only [List.length_append,List.length_singleton];have:=hx.1;omega
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (hx.2 r hr).trans (by omega)
    · have he : r=a:=List.mem_singleton.mp hr
      simpa only [he] using ha
lemma refsCode_bound {B : ℕ} {xs : List Ref} (h : RefsBound B xs) :
    (listCode refCode xs).length≤10*(B+1)^2 := by
  have hh:=listCode_length_bound refCode xs (2*B+2) (fun a ha=>refCode_length_bound a (h.2 a ha))
  have hm : xs.length*(2*(2*B+2)+2)≤B*(2*(2*B+2)+2) := Nat.mul_le_mul_right _ h.1
  nlinarith
structure AddData where
  budget : ℕ
  graph : Graph
  lhs : List Ref
  rhs : List Ref
  curr : ℕ
  cin : Ref
  output : List Ref

def AddOK (s : AddData) : Prop :=
  Bounded s.budget s.graph ∧ RefsBound s.budget s.lhs ∧ RefsBound s.budget s.rhs ∧
  s.curr≤ s.budget ∧ s.cin.1≤ s.budget ∧ RefsBound s.budget s.output
abbrev AddState := {s : AddData // AddOK s}
def addStepData (s : AddData) : AddData :=
  let r:=full s.graph ((s.lhs.drop s.curr).headD (0,false)) ((s.rhs.drop s.curr).headD (0,false)) s.cin
  ⟨s.budget+13,r.1,s.lhs,s.rhs,s.curr+1,r.2.2,s.output++[r.2.1]⟩
lemma addStep_ok (s : AddState) : AddOK (addStepData s.val) := by
  obtain ⟨hg,hl,hr,hc,hci,ho⟩:=s.property
  have hh:=full_bound hg _ _ s.val.cin (hl.get s.val.curr) (hr.get s.val.curr) hci
  unfold AddOK
  dsimp only [addStepData]
  refine ⟨hh.1.mono (by omega),hl.mono (by omega),hr.mono (by omega),by omega,
    hh.2.2.trans (by omega),?_⟩
  exact ho.push _ (hh.2.1.trans (by omega))
def addStep (s : AddState) : AddState := ⟨addStepData s.val,addStep_ok s⟩
def addDataView (s : AddData) := (s.budget,(s.graph,(s.lhs,(s.rhs,(s.curr,(s.cin,s.output))))))
def addDataCode (s : AddData) : List Bool :=
  prodCode unaryCode (prodCode graphCode (prodCode (listCode refCode)
    (prodCode (listCode refCode) (prodCode Nat.bits (prodCode refCode (listCode refCode)))))) (addDataView s)
def addStateCode (s : AddState) : List Bool := addDataCode s.val
lemma addStateCode_bound (s : AddState) : (addStateCode s).length≤300*(s.val.budget+1)^2 := by
  obtain ⟨hg,hl,hr,hc,hci,ho⟩:=s.property
  have h1:=graphCode_length_bound hg
  have h2:=refsCode_bound hl
  have h3:=refsCode_bound hr
  have h4:=(nat_bits_length_bound s.val.curr).trans hc
  have h5:=refCode_length_bound s.val.cin hci
  have h6:=refsCode_bound ho
  simp only [refCode,prodCode,pairBits_length] at h5
  simp only [addStateCode,addDataCode,addDataView,prodCode,pairBits_length,unaryCode,List.length_replicate]
  nlinarith
lemma budget_le_code (s : AddState) : s.val.budget≤(addStateCode s).length := by
  simp only [addStateCode,addDataCode,addDataView,prodCode,pairBits_length,unaryCode,List.length_replicate]
  omega
lemma addStep_budget (s : AddState) : (addStep s).val.budget=s.val.budget+13 := rfl
lemma addStep_iterate_budget (s : AddState) (k : ℕ) :
    ((addStep^[k]) s).val.budget=s.val.budget+13*k := by
  induction k generalizing s with
  | zero=>simp
  | succ k ih=>rw [Function.iterate_succ_apply,ih,addStep_budget];omega
lemma addStep_iterate_loop (s : AddState) (k : ℕ) :
    (((addStep^[k]) s).val.graph,((addStep^[k]) s).val.output)=
      addLoop k s.val.graph s.val.lhs s.val.rhs s.val.curr s.val.cin s.val.output := by
  induction k generalizing s with
  | zero=>rfl
  | succ k ih=>
    rw [Function.iterate_succ_apply,ih]
    rfl
end ExactQuantumFactoring.NativeAIG

end



end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGAddProcedure.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure
namespace Emission
abbrev addTail5 := prodCode refCode (listCode refCode)
abbrev addTail4 := prodCode Nat.bits addTail5
abbrev addTail3 := prodCode (listCode refCode) addTail4
abbrev addTail2 := prodCode (listCode refCode) addTail3
abbrev addTail1 := prodCode graphCode addTail2
abbrev addPayload := prodCode unaryCode addTail1
noncomputable def addViewP : Procedure addDataCode addPayload addDataView :=
  ((identity addPayload).precompose addDataView)
noncomputable def packAddP : Procedure addPayload addDataCode
    (fun x=>AddData.mk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) :=
  (identity addPayload).result (by intro x;rfl)
noncomputable def addGraphP : Procedure addDataCode graphCode AddData.graph :=
  (first graphCode addTail2).comp ((second unaryCode addTail1).comp addViewP)
noncomputable def addLhsP : Procedure addDataCode (listCode refCode) AddData.lhs :=
  (first (listCode refCode) addTail3).comp ((second graphCode addTail2).comp
    ((second unaryCode addTail1).comp addViewP))
noncomputable def addRhsP : Procedure addDataCode (listCode refCode) AddData.rhs :=
  (first (listCode refCode) addTail4).comp ((second (listCode refCode) addTail3).comp
    ((second graphCode addTail2).comp ((second unaryCode addTail1).comp addViewP)))
noncomputable def addCurrP : Procedure addDataCode Nat.bits AddData.curr :=
  (first Nat.bits addTail5).comp ((second (listCode refCode) addTail4).comp
    ((second (listCode refCode) addTail3).comp ((second graphCode addTail2).comp
      ((second unaryCode addTail1).comp addViewP))))
noncomputable def addCinP : Procedure addDataCode refCode AddData.cin :=
  (first refCode (listCode refCode)).comp ((second Nat.bits addTail5).comp
    ((second (listCode refCode) addTail4).comp ((second (listCode refCode) addTail3).comp
      ((second graphCode addTail2).comp ((second unaryCode addTail1).comp addViewP)))))
noncomputable def addOutputP : Procedure addDataCode (listCode refCode) AddData.output :=
  (second refCode (listCode refCode)).comp ((second Nat.bits addTail5).comp
    ((second (listCode refCode) addTail4).comp ((second (listCode refCode) addTail3).comp
      ((second graphCode addTail2).comp ((second unaryCode addTail1).comp addViewP)))))
noncomputable def addStepDataP : Procedure addDataCode addDataCode addStepData := by
  let budget:=(first unaryCode addTail1).comp addViewP
  let newBudget:=unaryAdd.comp (budget.pair (Procedure.constant _ unaryCode 13))
  let lhsBit:=(listGet refCode (0,false)).comp (addCurrP.pair addLhsP)
  let rhsBit:=(listGet refCode (0,false)).comp (addCurrP.pair addRhsP)
  let s:=fullP.comp (addGraphP.pair (lhsBit.pair (rhsBit.pair addCinP)))
  let g:=(first graphCode keyCode).comp s
  let refs:=(second graphCode keyCode).comp s
  let outBit:=(first refCode refCode).comp refs
  let cin:=(second refCode refCode).comp refs
  let out:=(listAppend refCode (0,false)).comp (addOutputP.pair ((singleton refCode).comp outBit))
  exact (packAddP.comp (newBudget.pair (g.pair (addLhsP.pair (addRhsP.pair
    ((successor.comp addCurrP).pair (cin.pair out))))))).congrFun (by intro s;rfl)
noncomputable def addStepP : Procedure addStateCode addStateCode addStep :=
  (addStepDataP.precompose Subtype.val).result (by intro s;rfl)
noncomputable def addIterationP : Procedure (prodCode unaryCode addStateCode) addStateCode
    (fun x=>(addStep^[x.1]) x.2) :=
  addStepP.iterate (Polynomial.C 50700*(Polynomial.X+1)^2) (by
    intro n s i hi
    have hh:=addStateCode_bound ((addStep^[i]) s)
    rw [addStep_iterate_budget] at hh
    have hb:=budget_le_code s
    have hb' : s.val.budget+13*i+1≤13*(n+(addStateCode s).length+1):=by omega
    have hs:=Nat.pow_le_pow_left hb' 2
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    nlinarith)
noncomputable def addLoopP : Procedure (prodCode unaryCode addStateCode)
    (prodCode graphCode (listCode refCode))
    (fun x=>addLoop x.1 x.2.val.graph x.2.val.lhs x.2.val.rhs x.2.val.curr x.2.val.cin x.2.val.output) :=
  (((addGraphP.pair addOutputP).precompose Subtype.val).comp addIterationP).congrFun
    (fun x=>addStep_iterate_loop x.2 x.1)
end Emission
end ExactQuantumFactoring.NativeAIG

end


end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGKnownProcedure.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure
namespace Emission
noncomputable def knownP : Procedure (prodCode graphCode refCode) boolCode
    (fun x=>known x.1 x.2) := by
  let r:=first graphCode refCode
  let a:=second graphCode refCode
  let idx:=(first Nat.bits boolCode).comp a
  let d:=(listGet declCode .zero).comp (idx.pair (decls.comp r))
  exact (zeroDecl.comp d).congrFun (by
    rintro ⟨g,⟨i,b⟩⟩
    simp only [Function.comp_apply]
    have he : (g.decls.drop i).headD Decl.zero=g.decls[i]?.getD Decl.zero := by
      rw [List.headD_eq_head?_getD,List.head?_drop]
    simp only [he]
    unfold known
    cases g.decls[i]?.getD Decl.zero <;> rfl)
def knownStep (x : Ref×(Graph×ℕ)) : Graph×ℕ :=
  (x.2.1,x.2.2+(if known x.2.1 x.1 then 1 else 0))
lemma knownStep_fold (xs : List Ref) (g : Graph) (acc : ℕ) :
    xs.foldl (fun s a=>knownStep (a,s)) (g,acc)=(g,acc+countKnown g xs) := by
  induction xs generalizing acc with
  | nil=>simp
  | cons a as ih=>
    rw [List.foldl_cons]
    change as.foldl (fun s a=>knownStep (a,s)) (g,acc+(if known g a then 1 else 0))=_
    rw [ih,countKnown_cons,Nat.add_assoc]
noncomputable def knownStepP : Procedure (prodCode refCode (prodCode graphCode unaryCode))
    (prodCode graphCode unaryCode) knownStep := by
  let a:=first refCode (prodCode graphCode unaryCode)
  let rest:=second refCode (prodCode graphCode unaryCode)
  let g:=(first graphCode unaryCode).comp rest
  let acc:=(second graphCode unaryCode).comp rest
  let test:=knownP.comp (g.pair a)
  exact (conditional test (g.pair (unarySuccessor.comp acc)) rest).congrFun (by
    intro x
    unfold knownStep
    split <;> simp_all)
noncomputable def countKnownUnaryP : Procedure (prodCode graphCode (listCode refCode)) unaryCode
    (fun x=>countKnown x.1 x.2) := by
  let fold:=foldList (0,false) knownStepP (Polynomial.C 2*Polynomial.X) (by
    rintro xs ⟨g,acc⟩ i
    rw [knownStep_fold]
    have hh : countKnown g (xs.take i)≤xs.length :=
      (List.length_filter_le _ _).trans (by simp only [List.length_take];omega)
    have hc:=list_length_le_code refCode xs
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega)
  let g:=first graphCode (listCode refCode)
  let xs:=second graphCode (listCode refCode)
  exact ((second graphCode unaryCode).comp (fold.comp (xs.pair
    (g.pair (Procedure.constant _ unaryCode 0))))).congrFun (by
      intro x
      change (x.2.foldl (fun s a=>knownStep (a,s)) (x.1,0)).2=countKnown x.1 x.2
      rw [knownStep_fold,Nat.zero_add])
noncomputable def countKnownP : Procedure (prodCode graphCode (listCode refCode)) Nat.bits
    (fun x=>countKnown x.1 x.2) := unaryToBits.comp countKnownUnaryP
end Emission
end ExactQuantumFactoring.NativeAIG

end



end OAI

end

-- OAI/Computability/QuantumFactoring/NativeAIGAddWrapper.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure

def initializeAddData (s : AddData) : AddData:=⟨s.budget,s.graph,s.lhs,s.rhs,0,(0,false),[]⟩
lemma initializeAdd_ok (s : AddState) : AddOK (initializeAddData s.val) := by
  exact ⟨s.property.1,s.property.2.1,s.property.2.2.1,Nat.zero_le _,Nat.zero_le _,
    ⟨Nat.zero_le _,by intro a ha;cases ha⟩⟩
def initializeAdd (s : AddState) : AddState:=⟨initializeAddData s.val,initializeAdd_ok s⟩
def swapAddData (s : AddData) : AddData:=⟨s.budget,s.graph,s.rhs,s.lhs,s.curr,s.cin,s.output⟩
def swapAdd (s : AddState) : AddState:=⟨swapAddData s.val,
  ⟨s.property.1,s.property.2.2.1,s.property.2.1,s.property.2.2.2⟩⟩
def addBlastState (s : AddState) : AddState:=(addStep^[s.val.lhs.length]) (initializeAdd s)
def addState (s : AddState) : AddState:=
  if countKnown s.val.graph s.val.lhs<countKnown s.val.graph s.val.rhs then
    addBlastState s else addBlastState (swapAdd s)
lemma addBlastState_value (s : AddState) :
    ((addBlastState s).val.graph,(addBlastState s).val.output)=addBlast s.val.graph s.val.lhs s.val.rhs :=
  addStep_iterate_loop (initializeAdd s) s.val.lhs.length
lemma addState_value (s : AddState) :
    ((addState s).val.graph,(addState s).val.output)=add s.val.graph s.val.lhs s.val.rhs := by
  unfold addState add
  split <;> exact addBlastState_value _
lemma addBlastState_budget (s : AddState) :
    (addBlastState s).val.budget=s.val.budget+13*s.val.lhs.length :=
  addStep_iterate_budget (initializeAdd s) s.val.lhs.length
lemma addState_budget (s : AddState) : (addState s).val.budget≤14*s.val.budget := by
  unfold addState
  split
  · rw [addBlastState_budget];have:=s.property.2.1.1;omega
  · rw [addBlastState_budget];change s.val.budget+13*s.val.rhs.length≤_
    have:=s.property.2.2.1.1;omega

namespace Emission
noncomputable def listUnaryLength {α : Type} (ea : α→List Bool) (d : α) :
    Procedure (listCode ea) unaryCode List.length := by
  let step:=unarySuccessor.comp (second ea unaryCode)
  let rep:=foldList d step Polynomial.X (by
    intro xs n i
    change (unaryCode ((xs.take i).foldl (fun n _=>n+1) n)).length≤_
    rw [fold_count]
    simp only [unaryCode,List.length_replicate,Polynomial.eval_X,List.length_take]
    have hh:=list_length_le_code ea xs
    omega)
  let start:=(identity (listCode ea)).pair (Procedure.constant (listCode ea) unaryCode 0)
  exact (rep.comp start).congrFun (by
    intro xs;simpa only [Function.comp_apply,id_eq,Nat.zero_add] using fold_count xs 0)
noncomputable def initializeAddDataP : Procedure addDataCode addDataCode initializeAddData := by
  let b:=(first unaryCode addTail1).comp addViewP
  exact (packAddP.comp (b.pair (addGraphP.pair (addLhsP.pair (addRhsP.pair
    ((Procedure.constant _ Nat.bits 0).pair ((Procedure.constant _ refCode (0,false)).pair
      (Procedure.constant _ (listCode refCode) [])))))))).congrFun (by intro x;rfl)
noncomputable def initializeAddP : Procedure addStateCode addStateCode initializeAdd :=
  (initializeAddDataP.precompose (fun s:AddState=>s.val)).result (by intro s;rfl)
noncomputable def swapAddDataP : Procedure addDataCode addDataCode swapAddData := by
  let b:=(first unaryCode addTail1).comp addViewP
  exact (packAddP.comp (b.pair (addGraphP.pair (addRhsP.pair
    (addLhsP.pair (addCurrP.pair (addCinP.pair addOutputP))))))).congrFun (by intro x;rfl)
noncomputable def swapAddP : Procedure addStateCode addStateCode swapAdd :=
  (swapAddDataP.precompose (fun s:AddState=>s.val)).result (by intro s;rfl)
noncomputable def addBlastStateP : Procedure addStateCode addStateCode addBlastState :=
  addIterationP.comp (((listUnaryLength refCode (0,false)).comp
    (addLhsP.precompose (fun s:AddState=>s.val))).pair initializeAddP)
noncomputable def addStateP : Procedure addStateCode addStateCode addState := by
  let g:=addGraphP.precompose (fun s:AddState=>s.val)
  let lhs:=addLhsP.precompose (fun s:AddState=>s.val)
  let rhs:=addRhsP.precompose (fun s:AddState=>s.val)
  let lk:=countKnownP.comp (g.pair lhs)
  let rk:=countKnownP.comp (g.pair rhs)
  let test:=binaryLt.comp (lk.pair rk)
  exact (conditional test addBlastStateP (addBlastStateP.comp swapAddP)).congrFun (by
    intro s;unfold addState
    split <;> simp_all)
noncomputable def addP : Procedure addStateCode (prodCode graphCode (listCode refCode))
    (fun s=>add s.val.graph s.val.lhs s.val.rhs) :=
  (((addGraphP.pair addOutputP).precompose (fun s:AddState=>s.val)).comp addStateP).congrFun addState_value
end Emission
end ExactQuantumFactoring.NativeAIG

end


end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackListMapIdx.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β γ : Type}
lemma map_range_getD_index (xs : List β) (d : β) (f : ℕ→β→γ) :
    (List.range xs.length).map (fun i=>f i ((xs.drop i).headD d))=xs.mapIdx f:=by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i<xs.length:=by simpa using h1
    simp only [List.getElem_map,List.getElem_range,List.getElem_mapIdx]
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool} {f : α→ℕ→β→γ}
noncomputable def listMapIdxWith (d : β) (e : γ)
    (p : Procedure (prodCode ea (prodCode Nat.bits eb)) ec (fun x=>f x.1 x.2.1 x.2.2)) :
    Procedure (prodCode ea (listCode eb)) (listCode ec) (fun x=>x.2.mapIdx (f x.1)):=by
  let i:=unaryToBits.comp (first unaryCode (prodCode ea (listCode eb)))
  let env:=second unaryCode (prodCode ea (listCode eb))
  let a:=(first ea (listCode eb)).comp env
  let xs:=(second ea (listCode eb)).comp env
  let get:=(listGet eb d).comp (i.pair xs)
  let step:=p.comp (a.pair (i.pair get))
  let len:=(NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))
  exact ((tabulate (f:=fun (env : α×List β) i=>f env.1 i ((env.2.drop i).headD d)) e step).comp
    (len.pair (identity (prodCode ea (listCode eb))))).congrFun (by
      intro x;exact map_range_getD_index x.2 d (f x.1))
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI

end

-- OAI/Computability/QuantumFactoring/BitStackListMapWith.lean
section

namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β γ : Type}
lemma map_range_getD (xs : List β) (d : β) (f : β→γ) :
    (List.range xs.length).map (fun i=>f ((xs.drop i).headD d))=xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_range]
    have hi : i<xs.length:=by simpa using h1
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool} {f : α→β→γ}
noncomputable def listMapWith (d : β) (e : γ)
    (p : Procedure (prodCode ea eb) ec (fun x=>f x.1 x.2)) :
    Procedure (prodCode ea (listCode eb)) (listCode ec) (fun x=>x.2.map (f x.1)) := by
  let i:=unaryToBits.comp (first unaryCode (prodCode ea (listCode eb)))
  let env:=second unaryCode (prodCode ea (listCode eb))
  let a:=(first ea (listCode eb)).comp env
  let xs:=(second ea (listCode eb)).comp env
  let get:=(listGet eb d).comp (i.pair xs)
  let step:=p.comp (a.pair get)
  let len:=(NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))
  exact ((tabulate (f:=fun (env : α×List β) i=>f env.1 ((env.2.drop i).headD d)) e step).comp (len.pair (identity (prodCode ea (listCode eb))))).congrFun (by
    intro x;exact map_range_getD x.2 d (f x.1))
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellGeneratorDepth
import OAI.Computability.RationalHitting.UnaryArithmetic
import Mathlib.Data.Nat.Bitwise
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.CellLiteralLoops

-- OAI/Computability/BorderVNP/CellBitFeasible.lean
section

/-! # Reading an indexed bit from a binary word in polynomial time

The index itself is binary. The bounded scan runs at most once per digit of the word,
including when the numerical index lies far beyond the end.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage Function

private def tailProcedure : Procedure BitWord.val BitWord.val (fun w => ⟨w.val.tail⟩) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .drop ()
  bound := TimeBound.variable
  correct w := by
    refine ⟨1, by simp, ?_⟩
    simpa [single] using Eval.drop () (single () w.val)
  size w := by simp; omega

private def headProcedure : Procedure BitWord.val boolCode (fun w => w.val.headD false) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (.push () false) (.seq (clear ()) (.push () false))
    (.seq (clear ()) (.push () true))
  bound := 2*TimeBound.variable + 4
  correct w := by
    rcases w with ⟨_ | ⟨b,l⟩⟩
    · refine ⟨2, by simp, ?_⟩
      have h : Eval (.push () false) (single () []) (single () [false]) 1 := by
        simpa [single] using Eval.push () false (single () [])
      exact Eval.branchNone (by simp) h
    · have h := Eval.seq (eval_clear_single () (b::l)) (Eval.push () b (fun _ : Unit => []))
      have e : Eval (.seq (clear ()) (.push () b)) (single () (b::l)) (single () [b])
          (2*(b::l).length + 3) := by convert h using 1 <;> simp [single]; omega
      refine ⟨1 + (2*(b::l).length + 3), by simp; omega, ?_⟩
      cases b
      · exact Eval.branchFalse (ls := l) (by simp) e
      · exact Eval.branchTrue (ls := l) (by simp) e
  size w := by simp

private abbrev BitState := BitWord × ℕ

private def step (s : BitState) : BitState :=
  if s.2 = 0 then s else (⟨s.1.val.tail⟩,s.2-1)

open Address
open private nat_sub from OAI.Computability.BorderVNP.CellGeneratorDepth

private theorem step_poly : Poly step := by
  have hp : Poly (fun s : BitState => s.2-1) := nat_sub.comp (show Poly (fun s : BitState => (s.2,1)) by fun_prop)
  have ht : Poly (fun s : BitState => BitWord.mk s.1.val.tail) :=
    (show Poly (fun w : BitWord => BitWord.mk w.val.tail) from ⟨tailProcedure⟩).comp Poly.fst
  exact (Poly.cond (Poly.natZero.comp Poly.snd) Poly.id (ht.pair hp)).of_eq (by simp [step])

private theorem step_size (s : BitState) : (Coding.code (step s)).length ≤ (Coding.code s).length := by
  by_cases h : s.2 = 0
  · simp [step, h]
  · change (pairCode BitWord.val Nat.bits (step s)).length ≤ (pairCode BitWord.val Nat.bits s).length
    simp only [step, h, ↓reduceIte]
    simp only [pairCode_length, Nat.size_eq_bits_len, List.length_tail]
    have := Nat.size_le_size (Nat.sub_le s.2 1)
    omega

private theorem iterate_size (s : BitState) (k : ℕ) :
    (Coding.code (step^[k] s)).length ≤ (Coding.code s).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [iterate_succ_apply']; exact (step_size _).trans ih

private theorem scan_correct (l : List Bool) (i : ℕ) :
    ((step^[l.length] (⟨l⟩,i)).1.val.headD false) = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero =>
      have fixed : step (⟨b::l⟩,0) = (⟨b::l⟩,0) := rfl
      rw [iterate_fixed fixed]; rfl
    | succ i =>
      rw [List.length_cons, iterate_succ_apply]
      exact ih i

/-- A concrete binary stack procedure for arbitrary bit positions. Its clock is polynomial
in the binary input length even when the requested bit is beyond the word. -/
theorem testBit_poly : Poly (fun a : ℕ × ℕ => a.1.testBit a.2) := by
  have hi := step_poly.iterate TimeBound.variable (by
    intro n s i _
    have h := iterate_size s i
    simp only [TimeBound.eval_variable, pairCode_length]
    omega)
  have hw : Poly (fun n : ℕ => BitWord.mk n.bits) :=
    (Feasible.id Nat.bits).recode _ _ _ id (by intro n; rfl) (by intro n; rfl)
  have hs : Poly (fun a : ℕ × ℕ => (Unary.mk a.1.bits.length, (BitWord.mk a.1.bits,a.2))) :=
    (Poly.natBitLength.comp Poly.fst).pair ((hw.comp Poly.fst).pair Poly.snd)
  have hh : Poly (fun w : BitWord => w.val.headD false) := ⟨headProcedure⟩
  apply (hh.comp (Poly.fst.comp (hi.comp hs))).of_eq
  intro a
  rw [scan_correct, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLeafBit.lean
section

/-! # Evaluating a parameter bit during private bytecode generation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage CellSparse

private abbrev BitInput (d : ℕ) := (Address.Layout d × Address.Layout d) × List ℕ

private def literalWord (d : ℕ) (s : BitInput d) : BitWord :=
  ⟨(Op.literal ((Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)))).bits⟩

private theorem literalWord_poly (d : ℕ) : Poly (literalWord d) := by
  have hv : Poly (fun s : BitInput d => Address.eval d (s.1.1,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.1,s.2)) by fun_prop)
  have hi : Poly (fun s : BitInput d => Address.eval d (s.1.2,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.2,s.2)) by fun_prop)
  apply (Poly.cond (testBit_poly.comp (hv.pair hi))
    (StackLanguage.Poly.const (BitWord.mk (Op.literal true).bits)) (StackLanguage.Poly.const (BitWord.mk (Op.literal false).bits))).of_eq
  intro s
  dsimp [literalWord]
  cases (Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)) <;> rfl

private noncomputable def bitProcedure (d : ℕ) :
    Procedure (pairCode Coding.code Coding.code) BitWord.val (literalWord d) :=
  (literalWord_poly d).some

/-- Evaluate both expressions, select the requested binary digit, and emit its literal instruction. -/
noncomputable def bitLeaf (d : ℕ) : Fragment IO :=
  (pairCall (bitProcedure d)).seq fixedLeaf

/-- A polynomial in the combined binary syntax and lexical environment bounds the entire
instruction emission, regardless of the magnitude of its evaluated bit index. -/
noncomputable def bitClock (d : ℕ) : TimeBound := pairClock (bitProcedure d) + 10

/-- The selected bit is written to the output as reversed bytecode. Both expressions see
the same lexical indices and the caller's earlier output is preserved as a suffix. -/
theorem bitLeaf_run (d : ℕ) (v i : NatExpr) (env : List ℕ) (out : List Bool)
    (hv : Address.depth v ≤ d) (hi : Address.depth i ≤ d) :
    ∃ t ≤ (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1),
      (bitLeaf d).Runs t (io (Coding.code (Address.pack d v,Address.pack d i)) (Coding.code env) out)
        (io [] (Coding.code env) ((Op.literal ((v.eval env).testBit (i.eval env))).bits.reverse ++ out)) := by
  obtain ⟨t,ht,hr⟩ := pairCall_run (bitProcedure d) (Address.pack d v,Address.pack d i) env out
  dsimp only [literalWord] at hr
  rw [Address.eval_pack v env hv, Address.eval_pack i env hi] at hr
  obtain ⟨u,hu,hs⟩ := fixedLeaf_run (Op.literal ((v.eval env).testBit (i.eval env))).bits (Coding.code env) out
  refine ⟨t+u, ?_, Fragment.runs_seq _ _ hr hs⟩
  simp only [bitClock, TimeBound.eval_add, TimeBound.eval_numeral]
  change u ≤ 4*2+2 at hu
  exact Nat.add_le_add ht hu

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellGeneratorMachine.lean
section

/-! # The private sparse command generator on finite named stacks

Its finite control depends on the permitted address and block nesting depths. Input fields,
copy counts, site metadata and profile descriptors stay on the tapes. Only a selected
conditional child runs. Repetition calls its stored body in ascending occurrence order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape CellSparse RationalHitting.StackLanguage

/-- Actual binary arithmetic clocks of the installed address and bit procedures. -/
noncomputable def clocks (d : ℕ) : Clocks where
  expr a env := (evalClock d).eval ((Coding.code (Address.pack d a,env)).length+1)
  bit v i env := (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1)

private def reject : Fragment IO := .plain (.ofRoutine (.halt false))

private noncomputable def leaves (d : ℕ) : Fragment IO :=
  Fragment.select .row (Fragment.select .row fixedLeaf (readLeaf (eval d))) (bitLeaf d)

/-- Finite command dispatcher. The two nested constructs can call only the next smaller
nesting depth, while a sequence has no effect on that depth. -/
noncomputable def handler (d : ℕ) : ℕ → Fragment IO
  | 0 => Fragment.select .row (leaves d) reject
  | h+1 => let child := scan (handler d h)
           Fragment.select .row (leaves d) (Fragment.select .row
             (Loop.dispatch (eval d) child) (Branch.dispatch (eval d) child))

/-- Executable fixed private generator on compact framed input. -/
noncomputable def generate (d h : ℕ) : Fragment IO := scan (handler d h)

private theorem set_input (r e o z : List Bool) :
    Function.update (io r e o) .row z = io z e o := by funext i; cases i <;> simp [io]

private theorem zeroTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : lo.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_false (s := io (false::r) env out) rfl
  rwa [set_input]

private theorem oneTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : hi.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (true::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_true (s := io (true::r) env out) rfl
  rwa [set_input]

private theorem low {d h t : ℕ} {r env out emitted : List Bool}
    (hr : (leaves d).Runs t (io r env out) (io [] env emitted)) :
    (handler d h).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  cases h <;> exact zeroTag hr

private def checked (d h : ℕ) (env : List ℕ) (j : Job) : Prop :=
  ∀ acc, ∃ t ≤ j.ticks, (handler d h).Runs t (io j.input (Coding.code env) acc)
    (io [] (Coding.code env) (j.output.reverse ++ acc))

private theorem scan_checked {d h : ℕ} {s : Stmt} {env : List ℕ} (acc : List Bool)
    (ok : ∀ j ∈ jobs (clocks d) d s env, checked d h env j) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env),
      (generate d h).Runs t (io (serialized d s) (Coding.code env) acc)
        (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ acc)) := by
  obtain ⟨t, ht, hr⟩ := scan_run (handler d h) Job.input Job.output Job.ticks (Coding.code env)
    (jobs (clocks d) d s env) acc ok
  rw [job_inputs, job_outputs] at hr
  exact ⟨t,ht,hr⟩

private theorem fixed_ok (d h : ℕ) (env : List ℕ) (o : Op) :
    checked d h env ⟨[false,false,false] ++ o.bits,o.bits,3+4*o.bits.length+2⟩ := by
  intro out
  obtain ⟨t,ht,hr⟩ := fixedLeaf_run o.bits (Coding.code env) out
  exact ⟨t+1+1+1, show t+1+1+1 ≤ 3+4*o.bits.length+2 by omega, low (zeroTag (zeroTag hr))⟩

private theorem read_ok (d h : ℕ) (a : NatExpr) (env : List ℕ) (ha : Address.depth a ≤ d) :
    ∀ j ∈ jobs (clocks d) d (.read a) env, checked d h env j := by
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  intro out
  obtain ⟨e,he,run⟩ := eval_run d a env out ha
  obtain ⟨t,ht,hr⟩ := readLeaf_run (eval d) (exprBits d a) (Coding.code env) out (a.eval env) run
  refine ⟨t+1+1+1, ?_, low (zeroTag (oneTag hr))⟩
  change t+1+1+1 ≤ 3+_+(7*(a.eval env)+8)*(a.eval env).bits.length+4*(a.eval env)+9
  change e ≤ (clocks d).expr a env at he
  omega

private theorem all_checked (d h : ℕ) (s : Stmt) (env : List ℕ) (hs : s.FitsDepth d h) :
    ∀ j ∈ jobs (clocks d) d s env, checked d h env j := by
  induction s generalizing h env with
  | nil => simp [jobs]
  | fixed o =>
    cases o with
    | read k => exact read_ok d h (.lit k) env (Nat.zero_le _)
    | literal b | guess | nand | guard | sign =>
      intro j hj; obtain rfl := List.mem_singleton.mp hj; exact fixed_ok d h env _
  | read a => exact read_ok d h a env hs
  | bit v i =>
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨t,ht,hr⟩ := bitLeaf_run d v i env acc hs.1 hs.2
    refine ⟨t+1+1, ?_, low (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).bit v i env
    change t ≤ (clocks d).bit v i env at ht
    omega
  | seq a b iha ihb =>
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact iha _ env hs.1 j h
    · exact ihb _ env hs.2 j h
  | loop a b ih =>
    obtain ⟨hh, ha, hb⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨e,he,evalRun⟩ := eval_run d a env acc ha
    let emit (i : ℕ) := stream (b.expand (i::env))
    let cost (i : ℕ) := scanCost (jobs (clocks d) d b (i::env))
    have child (i : ℕ) (_hi : i < a.eval env) (out : List Bool) :
        ∃ t ≤ cost i, (generate d h).Runs t (io (serialized d b) (codeWord i.bits ++ Coding.code env) out)
          (io [] (codeWord i.bits ++ Coding.code env) ((emit i).reverse ++ out)) :=
      scan_checked out (ih h (i::env) hb)
    obtain ⟨t,ht,hr⟩ := Loop.dispatch_run (eval d) (generate d h) (exprBits d a) (serialized d b)
      (Coding.code env) acc (a.eval env) emit cost evalRun child
    have hemit : (List.range (a.eval env)).flatMap emit = stream ((Stmt.loop a b).expand env) := by
      simp [Stmt.expand,emit,stream,List.flatMap_assoc]
    rw [hemit] at hr
    refine ⟨t+1+1, ?_, oneTag (zeroTag hr)⟩
    change t+1+1 ≤ 2+Loop.overheadDispatch (exprBits d a) (serialized d b) (a.eval env)+
      (clocks d).expr a env+Loop.sweepCost (serialized d b) (Coding.code env) cost 0 (a.eval env)
    change e ≤ (clocks d).expr a env at he
    omega
  | ifEq a b y n ihy ihn =>
    obtain ⟨hh, hd, hy, hn⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    let branch := Stmt.ifEq a b y n
    let answer := (stream (branch.expand env)).reverse ++ acc
    let c := if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env)
      else scanCost (jobs (clocks d) d n env)
    have choice : ∃ t ≤ c, (generate d h).Runs t
        (io (if a.eval env = b.eval env then serialized d y else serialized d n) (Coding.code env) acc)
        (io [] (Coding.code env) answer) := by
      by_cases eq : a.eval env = b.eval env
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_true] using
          scan_checked acc (ihy h env hy)
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_false] using
          scan_checked acc (ihn h env hn)
    obtain ⟨tc,htc,hc⟩ := choice
    obtain ⟨t,ht,hr⟩ := Branch.eval_dispatch d (generate d h) a b env (serialized d y)
      (serialized d n) acc answer hd hc
    refine ⟨t+1+1, ?_, oneTag (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).expr (difference a b) env+c+Branch.overhead _ _ _ _
    change t ≤ (clocks d).expr (difference a b) env+tc+Branch.overhead _ _ _ _ at ht
    dsimp only [exprBits]
    omega

/-- The actual fixed finite private generator expands every compact input satisfying its
declared syntax depths into exactly the required chronological instruction stream, within
the sum of the individual field, iteration, and command scan bounds. -/
theorem generate_run (d h : ℕ) (s : Stmt) (env : List ℕ) (out : List Bool) (hs : s.FitsDepth d h) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env), (generate d h).Runs t
      (io (serialized d s) (Coding.code env) out)
      (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ out)) :=
  scan_checked out (all_checked d h s env hs)

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellVisitClock.lean
section

/-! # Uniform binary cost of arithmetic during private command expansion

All occurrences use the same expression and bit procedures at fixed arithmetic depth.
A bounded lexical environment contributes only its framed binary digits to their input.
A single polynomial clock bounds both procedures, their argument lengths, and the digits
of every intermediate address returned to the branch or loop dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting RationalHitting.StackLanguage

/-- Binary width available to one visit. Lexical variable indices use unary fields. -/
def visitWidth (M U J : ℕ) := 1+M.size+U.size+J

/-- Size multiplier for a two-expression record and its lexical environment. -/
def visitScale (d h : ℕ) := 6*64^(d+1)+3*h+4

/-- A common time polynomial in the binary width, fixed before any actual command is read. -/
noncomputable def visitClock (d h : ℕ) : TimeBound :=
  (.variable + evalClock d + bitClock d).comp (.const (visitScale d h) * .variable)

/-- Every lexical word is framed separately, including a zero loop counter. -/
theorem env_length (env : List ℕ) (h U : ℕ) (he : env.length ≤ h) (hu : ∀ i ∈ env, i ≤ U) :
    (Coding.code env).length ≤ h*(2*U.size+1) := by
  apply (listCode_length_le Nat.bits env U.size ?_).trans (Nat.mul_le_mul_right _ he)
  intro i hi
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hu i hi)

private theorem argument_bounds {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (a b : NatExpr) (ha : a.field ≤ M) (hb : b.field ≤ M)
    (ja : a.lexical ≤ J) (jb : b.lexical ≤ J) :
    (Coding.code (Address.pack d a,env)).length+1 ≤ visitScale d h * visitWidth M U J ∧
      (Coding.code ((Address.pack d a,Address.pack d b),env)).length+1 ≤ visitScale d h * visitWidth M U J := by
  let W := visitWidth M U J
  have aB (e : NatExpr) (hf : e.field ≤ M) (hj : e.lexical ≤ J) :
      (Coding.code (Address.pack d e)).length ≤ 64^(d+1)*W :=
    (Address.pack_length d e).trans (Nat.mul_le_mul_left _ (by
      have := Nat.size_le_size hf; dsimp [W,visitWidth]; omega))
  have h₁ := aB a ha ja
  have h₂ := aB b hb jb
  have hs := (env_length env h U he hu).trans (Nat.mul_le_mul_left h (show 2*U.size+1 ≤ 3*W by
    dsimp [W,visitWidth]; omega))
  have Wpos : 1 ≤ W := by dsimp [W,visitWidth]; omega
  rw [← Nat.mul_assoc, Nat.mul_comm h 3, Nat.mul_assoc] at hs
  change _ ≤ (6*64^(d+1)+3*h+4)*W ∧ _ ≤ (6*64^(d+1)+3*h+4)*W
  simp only [prod_code_length,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem expr_value_le (d : ℕ) (e : NatExpr) (env : List ℕ) (hd : Address.depth e ≤ d) :
    (e.eval env).bits.length ≤ (clocks d).expr e env := by
  let p := (Address.machine d).choose
  have bound := p.size (Address.pack d e,env)
  rw [Address.eval_pack e env hd] at bound
  apply bound.trans
  change p.bound.eval _ ≤ (pairClock p).eval _
  simp only [pairClock,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_variable,TimeBound.eval_numeral]
  omega

/-- One visited expression has bounded input length, bounded clock, and a bounded binary result. -/
theorem expression_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (e : NatExpr) (hd : Address.depth e ≤ d) (hf : e.field ≤ M)
    (hj : e.lexical ≤ J) :
    (Coding.code (Address.pack d e,env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).expr e env ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (e.eval env).bits.length ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu e e hf hf hj hj).1
  have cost := (evalClock d).monotone input
  have value := expr_value_le d e env hd
  change _ ≤ (evalClock d).eval _ at value
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

/-- Extracting a bit pays for the packed pair of addresses and the shared lexical environment. -/
theorem bit_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (v i : NatExpr) (hv : v.field ≤ M) (hi : i.field ≤ M)
    (jv : v.lexical ≤ J) (ji : i.lexical ≤ J) :
    (Coding.code ((Address.pack d v,Address.pack d i),env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).bit v i env ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu v i hv hi jv ji).2
  have cost := (bitClock d).monotone input
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellVisitWidth.lean
section

/-! # Binary width of polynomially bounded private loop and address fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting

/-- Bounding a natural by a fixed polynomial costs only linearly many digits in the
binary width of its argument, with the actual leading coefficient and exponent accounted for. -/
theorem size_of_polynomial_field {x n C k : ℕ} (hx : x ≤ C*(n+2)^k) :
    x.size ≤ C.size + k*(n.size+1) := by
  have hb : n+2 ≤ 2^(n.size+1) := by
    have h := Nat.lt_size_self n
    have hp : 0 < 2^n.size := pow_pos (by decide) _
    rw [pow_succ]
    omega
  rw [Nat.size_le,pow_add,Nat.mul_comm k (n.size+1),pow_mul]
  exact hx.trans_lt ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb k)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self C) (pow_pos (pow_pos (by decide) _) _)))

/-- One polynomial in the base parameter's binary width suffices for all lexical and
arithmetic visits when the largest literal and largest actual counter have polynomial bounds. -/
theorem visitClock_polynomial_fields (d h J C₁ k₁ C₂ k₂ : ℕ) :
    ∃ A k : ℕ, 0 < A ∧ 0 < k ∧ ∀ n M U : ℕ,
      M ≤ C₁*(n+2)^k₁ → U ≤ C₂*(n+2)^k₂ →
      (visitClock d h).eval (visitWidth M U J) ≤ A*(n.size+1)^k := by
  let B := 1+J+C₁.size+C₂.size+k₁+k₂
  obtain ⟨A,k,hA,hk,growth⟩ := (visitClock d h).growth
  refine ⟨A*B^k,k,Nat.mul_pos hA (pow_pos (show 0 < B by dsimp [B]; omega) _),hk,?_⟩
  intro n M U hM hU
  have bm := size_of_polynomial_field hM
  have bu := size_of_polynomial_field hU
  have w : visitWidth M U J ≤ B*(n.size+1) := by
    dsimp [B,visitWidth]
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at *
    omega
  have h := growth (visitWidth M U J) (by dsimp [visitWidth]; omega)
  apply h.trans
  calc A*(visitWidth M U J)^k ≤ A*(B*(n.size+1))^k :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
       _ = _ := by rw [mul_pow,Nat.mul_assoc]

/-- Every input dimension fits in the physical logarithmic width, for every positive batch
count, including the zero-dimensional input. -/
theorem size_le_logWidth (n r : ℕ) (hr : 1 ≤ r) : n.size ≤ TeamScales.logWidth r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have rone : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have x : 0 < 2*(n : ℝ)*r := by positivity
  have ceil : Real.logb 2 (2*(n : ℝ)*r) ≤ (TeamScales.logWidth r n : ℝ) := Nat.le_ceil _
  have bound := (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) x).mp ceil
  rw [Real.rpow_natCast] at bound
  have strict : (n : ℝ) < 2*(n : ℝ)*r := by nlinarith only [npos, mul_nonneg npos.le (sub_nonneg.mpr rone)]
  rw [Nat.size_le]
  exact_mod_cast strict.trans_le bound

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellScanCost.lean
section

/-! # Cost of traversing the compact cell descriptor

A command visit scans at most the stored input and the current lexical environment. A read
additionally emits one unary symbol per offset. These symbols are charged to the actual output
stream. Empty loop bodies and the terminal scans still receive a charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage
open private fixedJob readJob from OAI.Computability.BorderVNP.ShortenPublicRelative

/-- One local visit has space for the entire compact descriptor, the binary expression
procedures, and the lexical environment. -/
noncomputable def visitSize (d H M J S : ℕ) :=
  S + (visitClock d H).eval (visitWidth M M J) + H*(2*M.size+1) + M.size + 1

private theorem scan_single (j : Job) : scanCost [j] = 14*j.input.length+j.ticks+22 := by
  simp [scanCost]; omega

private theorem record_single (row : List Bool) : (records [row]).length = 2*row.length+2 := by
  simp [records,codeWord_length]

private theorem scan_append (xs ys : List Job) : scanCost (xs++ys) ≤ scanCost xs + scanCost ys := by
  simp [scanCost]; omega

private theorem loop_sweep_le (body env : List Bool) (cost weight : ℕ → ℕ) (B cap i n : ℕ)
    (hover : ∀ j, i ≤ j → j < i+n → 1 + Loop.overhead body env j ≤ B)
    (hchild : ∀ j, i ≤ j → j < i+n → cost j ≤ B*(cap+weight j)) :
    Loop.sweepCost body env cost i n ≤ 1+B*(n*(1+cap)+((List.range' i n).map weight).sum) := by
  induction n generalizing i with
  | zero => simp [Loop.sweepCost]
  | succ n ih =>
    have ho := hover i le_rfl (by omega)
    have hc := hchild i le_rfl (by omega)
    have hh := ih (i+1) (fun j hj hk => hover j (by omega) (by omega))
      (fun j hj hk => hchild j (by omega) (by omega))
    simp only [Loop.sweepCost, List.range'_succ, List.map_cons, List.sum_cons, Nat.succ_mul]
    simp only [Nat.mul_add,Nat.mul_one] at hc hh ⊢
    omega

private theorem read_cost (d : ℕ) (e : NatExpr) (env : List ℕ) (X : ℕ)
    (h₁ : ([false,false,true] ++ exprBits d e).length ≤ X)
    (h₂ : (clocks d).expr e env ≤ X) (h₃ : (e.eval env).bits.length ≤ X) (hX : 1 ≤ X) :
    scanCost (jobs (clocks d) d (.read e) env) ≤ 1000*X*(1+work (.read e) env) := by
  let n := e.eval env
  have hc := Nat.mul_le_mul_left (7*n+8) h₃
  have hx := Nat.mul_le_mul_left n hX
  change scanCost [readJob _ _ _ _] ≤ _
  rw [scan_single]
  change 14*([false,false,true] ++ exprBits d e).length +
    (3+(clocks d).expr e env+(7*n+8)*n.bits.length+4*n+9)+22 ≤ _
  have hw : work (.read e) env = n+4 := by simp [work,stream,Stmt.expand,Op.bits,n]
  rw [hw]
  nlinarith only [h₁,h₂,hc,hx,hX]

private theorem fixed_cost (o : Op) (X : ℕ) (hX : 1 ≤ X)
    (hrow : ([false,false,false] ++ o.bits).length ≤ X) :
    scanCost [fixedJob o] ≤ 1000*X := by
  rw [scan_single]
  change 14*([false,false,false] ++ o.bits).length+(3+4*o.bits.length+2)+22 ≤ _
  simp only [List.length_append,List.length_cons,List.length_nil] at *
  omega

private theorem loop_charge {expr body : List Bool} {k X costExpr : ℕ}
    (hin : ([true,false] ++ Loop.payload expr body).length ≤ X) (he : expr.length ≤ X)
    (hb : body.length ≤ X) (hk : k.bits.length ≤ X) (hc : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,false] ++ Loop.payload expr body).length +
      (2+Loop.overheadDispatch expr body k+costExpr)+22+1 ≤ 1000*X*(k+1) := by
  have hh := Nat.mul_le_mul_left (7*k+8) hk
  unfold Loop.overheadDispatch
  nlinarith only [hin,he,hb,hk,hc,hX,hh]

private theorem branch_charge {cond yes no : List Bool} {X vlen costExpr : ℕ}
    (hin : ([true,true] ++ branchPayload cond yes no).length ≤ X) (hc : cond.length ≤ X)
    (hy : yes.length ≤ X) (hn : no.length ≤ X) (hv : vlen ≤ X) (hcost : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,true] ++ branchPayload cond yes no).length + 2+costExpr+
      20*(cond.length+yes.length+no.length+vlen+3)+22 ≤ 1000*X := by omega

private theorem scan_bound {d H M J S : ℕ} (s : Stmt) (h : ℕ) (env : List ℕ)
    (fit : s.FitsDepth d h) (lit : s.LiteralLoops) (depthEnv : env.length+h ≤ H)
    (vals : ∀ i ∈ env, i ≤ M) (fields : s.field ≤ M) (lex : s.lexical ≤ J)
    (serial : (serialized d s).length ≤ S) :
    scanCost (jobs (clocks d) d s env) ≤
      1000*visitSize d H M J S * ((M+2)^h*s.mass + work s env) := by
  let X := visitSize d H M J S
  let B := 1000*X
  have hX : 1 ≤ X := by dsimp [X,visitSize]; omega
  have hS : S ≤ X := by dsimp [X,visitSize]; omega
  have hV : (visitClock d H).eval (visitWidth M M J) ≤ X := by dsimp [X,visitSize]; omega
  have hB : 1 ≤ B := by dsimp [B]; omega
  change scanCost _ ≤ B*((M+2)^h*s.mass+work s env)
  induction s generalizing h env with
  | nil =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    change 1 ≤ B*((M+2)^h*1+0)
    simp only [Nat.mul_one,Nat.add_zero]
    exact one_le_mul_of_one_le_of_one_le hB hpow
  | fixed o =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    cases o with
    | read k =>
      have hrow : ([false,false,true] ++ exprBits d (.lit k)).length ≤ X := by
        simp only [serialized,wire,record_single] at serial; omega
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) fields (Nat.zero_le _)
      have hh := read_cost d (.lit k) env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
      change scanCost (jobs _ d (.read (.lit k)) env) ≤ _
      exact hh.trans (Nat.mul_le_mul_left _ (by change 1+work (.read (.lit k)) env ≤ (M+2)^h*1+work (.read (.lit k)) env; omega))
    | literal b | guess | nand | sign | guard =>
      apply (fixed_cost _ X hX ?_).trans
      · exact Nat.le_mul_of_pos_right B (by change 0 < (M+2)^h*1+_; omega)
      · simp only [serialized,wire,record_single] at serial; omega
  | read e =>
    have hrow : ([false,false,true] ++ exprBits d e).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    have hv := expression_visit (d := d) (h := H) (by omega) vals e fit fields lex
    have hh := read_cost d e env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_; omega)) _))
  | bit v i =>
    have hb := bit_visit (d := d) (h := H) (by omega) vals v i (max_le_iff.mp fields).1
      (max_le_iff.mp fields).2 (max_le_iff.mp lex).1 (max_le_iff.mp lex).2
    have hcost := hb.2.trans hV
    change scanCost [_] ≤ _
    rw [scan_single]
    have hrow : ([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    change 14*([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length+
      (2+(clocks d).bit v i env)+22 ≤ _
    have hbase : 1 ≤ (M+2)^h*(Stmt.bit v i).mass+work (.bit v i) env :=
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_+_; omega)).trans (Nat.le_add_right ..)
    apply le_trans _ (Nat.mul_le_mul_left B hbase)
    change _ ≤ 1000*X*1; rw [Nat.mul_one]; omega
  | seq a b ha hb =>
    have hs : (serialized d a).length+(serialized d b).length ≤ S := by
      simpa only [serialized,wire,records_append,List.length_append] using serial
    have h₁ := ha h env fit.1 lit.1 depthEnv vals (max_le_iff.mp fields).1 (max_le_iff.mp lex).1 (by omega)
    have h₂ := hb h env fit.2 lit.2 depthEnv vals (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 (by omega)
    apply (scan_append ..).trans ((Nat.add_le_add h₁ h₂).trans ?_)
    simp only [Stmt.mass,work_seq,Nat.mul_add,Nat.mul_one]
    omega
  | loop e s ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      obtain ⟨⟨k,rfl⟩,hchild⟩ := lit
      let expr := exprBits d (.lit k)
      let body := serialized d s
      have hs : (records [[true,false] ++ Loop.payload expr body]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,false] ++ Loop.payload expr body).length ≤ X := by omega
      simp only [Loop.payload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hsBody : body.length ≤ S := by omega
      have he : expr.length ≤ X := by omega
      have hk : k ≤ M := (max_le_iff.mp fields).1
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) hk (Nat.zero_le _)
      have hkbits : k.bits.length ≤ X := hv.2.2.trans hV
      have base := loop_charge hin he (hsBody.trans hS) hkbits (hv.2.1.trans hV) hX
      have hEnv : (Coding.code env).length ≤ X := (env_length env H M (by omega) vals).trans (by dsimp [X,visitSize]; omega)
      let cap := (M+2)^h*s.mass
      let weights := fun i => work s (i::env)
      have hsweep := loop_sweep_le body (Coding.code env)
        (fun i => scanCost (jobs (clocks d) d s (i::env))) weights B cap 0 k
        (fun j _ hj => by
          have hj' := Nat.size_le_size (show j ≤ k by omega)
          rw [← Nat.size_eq_bits_len j, ← Nat.size_eq_bits_len k] at hj'
          dsimp [Loop.overhead,B]; omega)
        (fun j _ hj => ih h (j::env) fit.2.2 hchild (by simp; omega)
          (by intro i hi; rcases List.mem_cons.mp hi with rfl|hh; omega; exact vals _ hh)
          (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 hsBody)
      rw [← List.range_eq_range'] at hsweep
      change scanCost [_] ≤ _
      rw [scan_single,work_loop]
      change 14*([true,false] ++ Loop.payload expr body).length+
        (2+Loop.overheadDispatch expr body k+(clocks d).expr (.lit k) env+
        Loop.sweepCost body (Coding.code env) _ 0 k)+22 ≤
        B*((M+2)^(h+1)*(1+1+s.mass)+((List.range k).map weights).sum)
      have room : k+1+k*(1+cap) ≤ (M+2)^(h+1)*(1+1+s.mass) := by
        have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hcap := Nat.mul_le_mul_right cap hk
        have hmul := Nat.mul_le_mul_left (M+2) hpow
        rw [pow_succ']; dsimp [cap] at hcap ⊢
        nlinarith only [hcap,hmul,hk]
      have htotal := Nat.mul_le_mul_left B (Nat.add_le_add_right room ((List.range k).map weights).sum)
      dsimp only [B] at base hsweep htotal ⊢
      simp only [Nat.mul_add,Nat.mul_one] at base hsweep htotal ⊢
      omega
  | ifEq a b y n iy ino =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      let e := difference a b
      let cond := exprBits d e
      let yes := serialized d y
      let no := serialized d n
      have hs : (records [[true,true] ++ branchPayload cond yes no]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,true] ++ branchPayload cond yes no).length ≤ X := by omega
      simp only [branchPayload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals e
        (by rw [show e = difference a b from rfl,depth_difference]; exact fit.2.1)
        (by rw [show e = difference a b from rfl,difference_field]; exact (max_le_iff.mp fields).1)
        (by rw [show e = difference a b from rfl,difference_lexical]; exact (max_le_iff.mp lex).1)
      have base := branch_charge hin (by omega) (by omega) (by omega) (hv.2.2.trans hV) (hv.2.1.trans hV) hX
      have h₁ := iy h env fit.2.2.1 lit.1 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).1
        (max_le_iff.mp (max_le_iff.mp lex).2).1 (show yes.length ≤ S by omega)
      have h₂ := ino h env fit.2.2.2 lit.2 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).2
        (max_le_iff.mp (max_le_iff.mp lex).2).2 (show no.length ≤ S by omega)
      have room (m : ℕ) (hm : m ≤ (Stmt.ifEq a b y n).mass-1) :
          1+(M+2)^h*m ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass := by
        have hp := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hmass : m+1 ≤ (Stmt.ifEq a b y n).mass := by simp only [Stmt.mass] at *; omega
        have hmul := Nat.mul_le_mul_left ((M+2)^h) hmass
        have hstep := Nat.mul_le_mul_right (Stmt.ifEq a b y n).mass
          (Nat.pow_le_pow_right (show 0 < M+2 by omega) (Nat.le_succ h))
        change (M+2)^h*(Stmt.ifEq a b y n).mass ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass at hstep
        simp only [Nat.mul_add,Nat.mul_one] at hmul
        omega
      change scanCost [_] ≤ _
      rw [scan_single]
      change 14*([true,true] ++ branchPayload cond yes no).length + (2+(clocks d).expr e env+
        (if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env) else scanCost (jobs (clocks d) d n env))+
        20*(cond.length+yes.length+no.length+(e.eval env).bits.length+3))+22 ≤ _
      by_cases hab : a.eval env = b.eval env
      · rw [ite_eq_left hab,show work (.ifEq a b y n) env = work y env by simp [work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room y.mass (by simp [Stmt.mass]; omega)) (work y env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₁ ⊢; omega
      · rw [ite_eq_right hab,show work (.ifEq a b y n) env = work n env by simp [work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room n.mass (by simp [Stmt.mass]; omega)) (work n env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₂ ⊢; omega

/-- The generator clock for a bounded-depth program with literal loop bounds. The descriptor
mass pays for repeated empty scans. The emitted stream pays for all unary read offsets. -/
theorem scanCost_le (s : Stmt) (d H : ℕ) (fit : s.FitsDepth d H) (lit : s.LiteralLoops) :
    scanCost (jobs (clocks d) d s []) ≤
      1000*visitSize d H s.field s.lexical (serialized d s).length *
        ((s.field+2)^H*s.mass + work s []) :=
  scan_bound s H [] fit lit (by simp) (by simp) le_rfl le_rfl le_rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

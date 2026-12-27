-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CellLiteralLoops
import OAI.Computability.RationalHitting.BinaryMultiply
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.RationalHitting.DenseDeterminant
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import Mathlib.Data.Nat.Bits
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import OAI.Computability.BorderVNP.CrossingCellBox

-- OAI/Computability/BorderVNP/CellStructured.lean
section

/-! # Lowering binary stack procedures to the signed cell machine

The descriptor reader can use the project's structured list and binary arithmetic programs.
This translation implements their nondestructive tests with a pop followed by a push and
preserves ordinary successful returns. Its constant overhead is independent of the syntax.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Structured

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

private def push (k : K) (b : Bool) : FiniteRoutine K := .ofRoutine (.push k b)
private def pop (k : K) : FiniteRoutine K := .ofRoutine (Q := Unit) ⟨(), fun _ => .pop k fun _ => none⟩

private def test (k : K) (empty low high : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popCase k empty.body ((push k false).followedBy low).body
    ((push k true).followedBy high).body)

private def loop (k : K) (body : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popLoop k (fun _ => true)
    ((push k false).followedBy body).body ((push k true).followedBy body).body)

/-- Compile any structured deterministic stack procedure into finite named controls. -/
def lower : Program K → FiniteRoutine K
  | .skip => .ret
  | .push k b => push k b
  | .drop k => pop k
  | .transfer a b => .ofRoutine (Routine.popCase a .ret (.push b false) (.push b true))
  | .seq p q => (lower p).followedBy (lower q)
  | .branch k p q r => test k (lower p) (lower q) (lower r)
  | .loop k p => loop k (lower p)

private theorem restore_head (s : Stacks K) (k : K) (b : Bool) (l : List Bool)
    (hs : s k = b :: l) :
    (push k b).Runs 1 (Function.update s k l) s := by
  have h := Routine.runs_push k b (Function.update s k l)
  simpa only [push, FiniteRoutine.ofRoutine, Function.update_self, Function.update_idem, ← hs, Function.update_eq_self] using h

private theorem test_empty {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    (hs : s k = []) (h : p.Runs t s v) : (test k p q r).Runs (t+1) s v :=
  Routine.runs_popCase_empty _ _ _ _ hs h

private theorem test_false {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    {l : List Bool} (hs : s k = false :: l) (h : q.Runs t s v) : (test k p q r).Runs (1+t+1) s v :=
  Routine.runs_popCase_false _ _ _ _ hs ((restore_head _ _ _ _ hs).followedBy h)

private theorem test_true {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    {l : List Bool} (hs : s k = true :: l) (h : r.Runs t s v) : (test k p q r).Runs (1+t+1) s v :=
  Routine.runs_popCase_true _ _ _ _ hs ((restore_head _ _ _ _ hs).followedBy h)

private theorem loop_empty (k : K) (p : FiniteRoutine K) (s : Stacks K) (hs : s k = []) :
    (loop k p).Runs 1 s s := by
  refine StackRuns.cons (.pop rfl) ?_
  have hu : Function.update s k [] = s := by rw [← hs, Function.update_eq_self]
  simp only [hs, List.head?_nil, List.tail_nil, hu]
  exact .nil ..

private theorem loop_cons (k : K) (p : FiniteRoutine K) {s u v : Stacks K} {a d : ℕ}
    {b : Bool} {xs : List Bool} (hs : s k = b :: xs)
    (hp : p.Runs a s u) (hl : (loop k p).Runs d u v) :
    (loop k p).Runs ((1+a)+d+1) s v := by
  let r := (loop k p).body
  have h := (restore_head _ _ _ _ hs).followedBy hp
  cases b with
  | false =>
    have entered := h.link r (Sum.inr ∘ Sum.inl) (some r.entry) (fun _ => rfl)
    refine .cons (.pop rfl) ?_
    simp only [hs, List.head?_cons, List.tail_cons]
    exact entered.trans hl
  | true =>
    have entered := h.link r (Sum.inr ∘ Sum.inr) (some r.entry) (fun _ => rfl)
    refine .cons (.pop rfl) ?_
    simp only [hs, List.head?_cons, List.tail_cons]
    exact entered.trans hl

/-- Every checked structured program evaluation executes as actual elementary stack steps,
with at most two elementary instructions per structured step. -/
theorem run {p : Program K} {s v : Stacks K} {t : ℕ} (h : Eval p s v t) :
    ∃ d ≤ 2*t, (lower p).Runs d s v := by
  induction h with
  | skip => exact ⟨1, by decide, Routine.runs_ret _⟩
  | push => exact ⟨1, by decide, Routine.runs_push ..⟩
  | drop => exact ⟨1, by decide, .cons (.pop rfl) (.nil ..)⟩
  | transfer a b s =>
    cases hs : s a with
    | nil =>
      exact ⟨2, le_rfl, Routine.runs_popCase_empty _ _ _ _ hs
        (by simpa [transfer, hs] using Routine.runs_ret s)⟩
    | cons x xs =>
      cases x
      · exact ⟨2, le_rfl, Routine.runs_popCase_false _ _ _ _ hs
          (by simpa [transfer, hs] using Routine.runs_push b false (Function.update s a xs))⟩
      · exact ⟨2, le_rfl, Routine.runs_popCase_true _ _ _ _ hs
          (by simpa [transfer, hs] using Routine.runs_push b true (Function.update s a xs))⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hr⟩ := ih₁
    obtain ⟨b, hb, hs⟩ := ih₂
    exact ⟨a+b, by omega, hr.followedBy hs⟩
  | branchNone hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨d+1, by omega, test_empty hs hr⟩
  | branchFalse hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨1+d+1, by omega, test_false hs hr⟩
  | branchTrue hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨1+d+1, by omega, test_true hs hr⟩
  | whileNil hs => exact ⟨1, by decide, loop_empty _ _ _ hs⟩
  | whileCons hs _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hr⟩ := ih₁
    obtain ⟨b, hb, ht⟩ := ih₂
    obtain ⟨bit, xs, he⟩ := List.exists_cons_of_ne_nil hs
    exact ⟨(1+a)+b+1, by omega, loop_cons _ _ he hr ht⟩

end CellMacro.Structured

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellAddressEvaluator.lean
section

/-! # A fixed private machine for arithmetic addresses of bounded syntactic depth

A bounded expression is serialized as a binary tree of fixed depth, with ordinary binary
literals and lexical loop indices. All leaves and operators are data. One program handles
every expression of that depth, including data-dependent literals and nested-loop values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage

/-- First three bits distinguish literal, index, sum, product and difference. -/
abbrev Header := Bool × Bool × Bool × ℕ × Unary

/-- Fixed-depth layout. The literal field is binary; the lexical variable index is unary. -/
def Layout : ℕ → Type
  | 0 => Header
  | d+1 => Header × (Layout d × Layout d)

instance layoutCoding (d : ℕ) : Coding (Layout d) := by
  induction d with
  | zero => exact inferInstanceAs (Coding Header)
  | succ d ih => exact inferInstanceAs (Coding (Header × (Layout d × Layout d)))

/-- Actual syntactic depth needed for an expression. -/
def depth : NatExpr → ℕ
  | .lit _ | .index _ => 0
  | .add a b | .mul a b | .sub a b => max (depth a) (depth b) + 1

private def fields : NatExpr → Header
  | .lit n => (false, false, false, n, ⟨0⟩)
  | .index k => (false, true, false, 0, ⟨k⟩)
  | .add .. => (true, false, false, 0, ⟨0⟩)
  | .mul .. => (true, true, false, 0, ⟨0⟩)
  | .sub .. => (true, true, true, 0, ⟨0⟩)

private def children : NatExpr → NatExpr × NatExpr
  | .add a b | .mul a b | .sub a b => (a,b)
  | _ => (.lit 0,.lit 0)

/-- Serialization uses padding only at the fixed syntactic depth of the arithmetic template. -/
def pack : (d : ℕ) → NatExpr → Layout d
  | 0, e => fields e
  | d+1, e => (fields e, pack d (children e).1, pack d (children e).2)

/-- Inputs from a sparse cell fragment and its current loop counters. -/
abbrev Input (d : ℕ) := Layout d × List ℕ

private def leaf (h : Header) (env : List ℕ) : ℕ :=
  if h.2.1 then (env.drop h.2.2.2.2.val).headD 0 else h.2.2.2.1

/-- Numeric value read from a padded descriptor and its current lexical counter bank. -/
def eval : (d : ℕ) → Input d → ℕ
  | 0, (h, env) => leaf h env
  | d+1, ((h,l,r), env) =>
    if h.1 then
      let x := eval d (l, env)
      let y := eval d (r, env)
      if h.2.1 then if h.2.2.1 then x-y else x*y else x+y
    else leaf h env

/-- The expression evaluator reads the actual literals and lexical counters at every node. -/
theorem eval_pack {d : ℕ} (e : NatExpr) (env : List ℕ) (hd : depth e ≤ d) :
    eval d (pack d e, env) = e.eval env := by
  induction d generalizing e with
  | zero =>
    cases e <;> simp_all [depth, eval, pack, fields, leaf, NatExpr.eval]
  | succ d ih =>
    cases e <;> simp_all [depth, eval, pack, fields, children, leaf, NatExpr.eval]

private theorem nat_sub : Poly (fun a : ℕ × ℕ => a.1-a.2) := by
  apply (Poly.positivePart_poly.comp Poly.natDifference).of_eq
  intro ⟨a,b⟩
  by_cases hab : a < b
  · simp [positivePart, show (a:ℤ)-b < 0 by omega, Nat.sub_eq_zero_of_le hab.le]
  · simp [positivePart, show ¬(a:ℤ)-b < 0 by omega]
    omega

private theorem leaf_poly : Poly (fun x : Header × List ℕ => leaf x.1 x.2) := by
  unfold leaf
  apply Poly.cond (by fun_prop) _ (by fun_prop)
  exact (Poly.listGetD (0:ℕ)).comp (show Poly (fun x : Header × List ℕ => (x.1.2.2.2.2,x.2)) by fun_prop)

/-- Concrete stack procedures built from the checked binary arithmetic, list and conditional
programs. The syntactic depth fixes the procedure before the private input is supplied. -/
theorem feasible (d : ℕ) : Poly (eval d) := by
  induction d with
  | zero => exact leaf_poly
  | succ d ih =>
    change Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ =>
      if x.1.1.1 then
        if x.1.1.2.1 then
          if x.1.1.2.2.1 then eval d (x.1.2.1,x.2)-eval d (x.1.2.2,x.2)
          else eval d (x.1.2.1,x.2)*eval d (x.1.2.2,x.2)
        else eval d (x.1.2.1,x.2)+eval d (x.1.2.2,x.2)
      else leaf x.1.1 x.2)
    have hl : Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => eval d (x.1.2.1,x.2)) :=
      ih.comp (by fun_prop)
    have hr : Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => eval d (x.1.2.2,x.2)) :=
      ih.comp (by fun_prop)
    exact Poly.cond (by fun_prop)
      (Poly.cond (by fun_prop) (Poly.cond (by fun_prop) (nat_sub.comp (hl.pair hr))
        (Poly.natMul.comp (hl.pair hr))) (Poly.natAdd.comp (hl.pair hr)))
      (leaf_poly.comp (show Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => (x.1.1,x.2)) by fun_prop))

/-- The same finite private program runs on all sparse expression/loop environments at this
depth. Its input and output registers are clean, and its cost is polynomial in the binary
description length. -/
theorem machine (d : ℕ) :
    ∃ (p : Procedure (Coding.code : Input d → List Bool) Nat.bits (eval d)),
    ∀ (e : NatExpr) (env : List ℕ), depth e ≤ d →
      ∃ t ≤ 2*p.bound.eval ((Coding.code (pack d e,env)).length+1),
        (Structured.lower p.program).Runs t (single p.input (Coding.code (pack d e,env)))
          (single p.output (e.eval env).bits) := by
  obtain ⟨p⟩ := feasible d
  refine ⟨p, fun e env hd => ?_⟩
  obtain ⟨t, ht, h⟩ := p.correct (pack d e, env)
  obtain ⟨k, hk, hr⟩ := Structured.run h
  rw [eval_pack e env hd] at hr
  exact ⟨k, hk.trans (Nat.mul_le_mul_left _ ht), hr⟩

end CellMacro.Address

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellFragments.lean
section

/-! # Private scratch banks for the sparse generator's returning routines -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape

/-- Caller-visible input, enclosing loop environment and reversed output bitstream. -/
inductive IO where
  | row | env | out
  deriving DecidableEq

instance : Fintype IO := derive_fintype% _

/-- Values at the three public call-boundary ports. -/
def io (row env out : List Bool) : Stacks IO
  | .row => row
  | .env => env
  | .out => out

/-- A returning finite routine with private work registers beyond its call-boundary ports. -/
structure Fragment (K : Type) where
  /-- Scratch names local to this routine, fixed independently of the input. -/
  Scratch : Type
  /-- Only finitely many work stacks are allocated. -/
  [finite : Fintype Scratch]
  /-- Work stack names can be compared. -/
  [decEq : DecidableEq Scratch]
  /-- Actual elementary instruction table of the routine. -/
  body : FiniteRoutine (K ⊕ Scratch)

attribute [instance] Fragment.finite Fragment.decEq

namespace Fragment

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- At entry and normal return every private scratch stack is empty. -/
abbrev bank (r : Fragment K) (s : Stacks K) : Stacks (K ⊕ r.Scratch) := Sum.elim s (fun _ => [])

/-- Actual deterministic instruction sequence of one call, preserving scratch cleanliness. -/
abbrev Runs (r : Fragment K) (n : ℕ) (s u : Stacks K) := r.body.Runs n (r.bank s) (r.bank u)

/-- Expose an ordinary returning routine on all its existing ports. -/
def plain (f : FiniteRoutine K) : Fragment K where
  Scratch := Empty
  body := f.onPorts Sum.inl

/-- Exposing all ports incurs no instructions. -/
theorem runs_plain {f : FiniteRoutine K} {t : ℕ} {s u : Stacks K} (h : f.Runs t s u) :
    (plain f).Runs t s u := by
  apply f.runs_onPorts_framed Sum.inl_injective h (fun _ => rfl) (fun _ => rfl)
  intro p hp
  cases p with
  | inl k => exact (hp k rfl).elim
  | inr e => exact e.elim

/-- Rename public ports to selected registers of a larger caller. -/
def mount (r : Fragment K) (ports : K → L) : Fragment L where
  Scratch := r.Scratch
  body := r.body.onPorts (Sum.map ports id)

/-- Running a mounted fragment leaves every caller port outside its image unchanged. -/
theorem runs_mount (r : Fragment K) {ports : K → L} (hp : Function.Injective ports)
    {t : ℕ} {s u : Stacks K} {a b : Stacks L} (h : r.Runs t s u)
    (hin : ∀ k, a (ports k) = s k) (hout : ∀ k, b (ports k) = u k)
    (hother : ∀ l, (∀ k, ports k ≠ l) → b l = a l) : (r.mount ports).Runs t a b := by
  apply r.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨hp, Function.injective_id⟩) h
  · intro p; cases p with | inl k => exact hin k | inr j => rfl
  · intro p; cases p with | inl k => exact hout k | inr j => rfl
  · intro p hn
    cases p with
    | inl l => exact hother l (fun k hk => hn (.inl k) (congrArg Sum.inl hk))
    | inr j => rfl

/-- Sequence two fragments with disjoint scratch spaces and common call-boundary ports. -/
def seq (a b : Fragment K) : Fragment K where
  Scratch := a.Scratch ⊕ b.Scratch
  body := (a.body.onPorts (Sum.map id Sum.inl)).followedBy (b.body.onPorts (Sum.map id Sum.inr))

/-- Calls can be linked without moving or copying their common registers. -/
theorem runs_seq (a b : Fragment K) {s u v : Stacks K} {t₁ t₂ : ℕ}
    (ha : a.Runs t₁ s u) (hb : b.Runs t₂ u v) : (seq a b).Runs (t₁+t₂) s v := by
  apply FiniteRoutine.Runs.followedBy (t := (seq a b).bank u)
  · apply a.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) ha
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl
  · apply b.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) hb
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl

end Fragment

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellFragmentControl.lean
section

/-! # Branching, private allocation, and record loops for sparse generator programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape

variable {K T : Type} [DecidableEq K] [DecidableEq T] [Fintype T]

/-- Hide a set of named work registers at a fragment boundary. -/
def hide (r : Fragment (K ⊕ T)) : Fragment K where
  Scratch := T ⊕ r.Scratch
  body := r.body.onPorts (Equiv.sumAssoc ..)

/-- Clean auxiliary registers on both ends of a call permit hiding them from its caller. -/
theorem runs_hide {r : Fragment (K ⊕ T)} {t : ℕ} {s u : Stacks K}
    (h : r.Runs t (Sum.elim s (fun _ => [])) (Sum.elim u (fun _ => []))) :
    r.hide.Runs t s u := by
  apply r.body.runs_onPorts_framed (Equiv.sumAssoc ..).injective h
  · rintro ((k|j)|z) <;> rfl
  · rintro ((k|j)|z) <;> rfl
  · intro p hp; exact (hp ((Equiv.sumAssoc ..).symm p) ((Equiv.sumAssoc ..).apply_symm_apply p)).elim

/-- Pop a row tag and dispatch to the selected fragment. Missing tags reject. -/
def select (k : K) (lo hi : Fragment K) : Fragment K where
  Scratch := lo.Scratch ⊕ hi.Scratch
  body := .ofRoutine (Routine.popCase (.inl k) (Routine.halt false)
    (lo.body.onPorts (Sum.map id Sum.inl)).body (hi.body.onPorts (Sum.map id Sum.inr)).body)

private theorem bank_pop (r : Fragment K) (s : Stacks K) (k : K) (v : List Bool) :
    Function.update (r.bank s) (.inl k) v = r.bank (Function.update s k v) := by
  funext i
  rcases i with l | z
  · by_cases h : l = k <;> simp [bank, h]
  · simp [bank]

/-- A zero tag selects only the low branch, preserving the caller's other registers. -/
theorem runs_select_false {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = false :: v) (h : lo.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_false (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply lo.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- A one tag selects only the high branch. -/
theorem runs_select_true {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = true :: v) (h : hi.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_true (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply hi.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- Consume a one marker before each body invocation, ending on an empty stream. -/
def each (k : K) (r : Fragment K) : Fragment K where
  Scratch := r.Scratch
  body := .ofRoutine (Routine.popLoop (.inl k) (fun _ => true) (.halt false) r.body.body)

/-- An exhausted input has one terminating pop. -/
theorem each_empty (k : K) (r : Fragment K) (s : Stacks K) (hs : s k = []) :
    (each k r).Runs 1 s s :=
  Routine.Runs.popLoop_empty (s := r.bank s) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = _ from hs)

/-- The next marked iteration costs exactly one additional pop. -/
theorem each_cons {k : K} {r : Fragment K} {s u v : Stacks K} {rest : List Bool} {t d : ℕ}
    (hs : s k = true :: rest) (hr : r.Runs t (Function.update s k rest) u)
    (hnext : (each k r).Runs d u v) : (each k r).Runs (1+t+d) s v := by
  apply Routine.Runs.popLoop_true_continue (s := r.bank s) (mid := r.bank u) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = true :: rest from hs) rfl _ hnext
  erw [bank_pop r s k rest]
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellFragmentWords.lean
section

/-! # Word records inside the sparse generator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

private theorem bank_set (r : Fragment K) (s : Stacks K) (k : K) (xs : List Bool) :
    Function.update (r.bank s) (.inl k) xs = r.bank (Function.update s k xs) := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr j => simp [bank]

private theorem bank_temp (r : Fragment K) (s : Stacks K) (k : r.Scratch) :
    Function.update (r.bank s) (.inr k) [] = r.bank s := Function.update_eq_self (.inr k) (r.bank s)

/-- Copy a stack verbatim, overwriting the destination. -/
def copyWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (copy (.inl src) (.inl dst) (.inr ()))

/-- A copy reads the source once and clears any preceding destination value. -/
theorem copyWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(7*(s src).length+2*(s dst).length+7),
      (copyWord src dst).Runs t s (Function.update s dst (s src)) := by
  let r := copyWord src dst
  have h := eval_copy (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s)
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s dst (s src), bank_temp r _ ()] at hr
  exact ⟨t, ht, hr⟩

/-- Add a framed copy of the source to the front of the destination, consuming the source. -/
def prepend (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (prependRecord (.inl src) (.inl dst) (.inr ()))

/-- Framing one input field uses six source scans plus fixed control overhead. -/
theorem prepend_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(6*(s src).length+5), (prepend src dst).Runs t s
      (Function.update (Function.update s src []) dst (codeWord (s src) ++ s dst)) := by
  let r := prepend src dst
  have h := eval_prependRecord (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s) rfl
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s src [], bank_set r _ dst (codeWord (s src) ++ s dst)] at hr
  exact ⟨t,ht,hr⟩

private def splitPorts (src dst : K) : Fin 3 → K ⊕ Unit := threeRegs (.inl src) (.inl dst) (.inr ())

/-- Remove one self-delimiting word from the source, putting its digits in order on the
empty destination and retaining the unconsumed suffix on the source. -/
def split (src dst : K) : Fragment K where
  Scratch := Unit
  body := (Structured.lower (splitPair (K := Fin 3) 1 0 2)).onPorts (splitPorts src dst)

/-- Extraction costs depend on the extracted word; subsequent records are never scanned. -/
theorem split_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (x rest : List Bool)
    (hs : s src = codeWord x ++ rest) (he : s dst = []) :
    ∃ t ≤ 2*(7*x.length+10), (split src dst).Runs t s
      (Function.update (Function.update s src rest) dst x) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_splitPair (K := Fin 3) (a := 1) (b := 0) (tmp := 2)
    (by decide) (by decide) (by decide) x rest)
  refine ⟨t, ht, ?_⟩
  apply (Structured.lower (splitPair (K := Fin 3) 1 0 2)).runs_onPorts_framed (ports := splitPorts src dst) (threeRegs_inj (a := (Sum.inl src : K ⊕ Unit)) (b := .inl dst) (c := .inr ()) (by simpa : Sum.inl src ≠ (Sum.inl dst : K ⊕ Unit))
    (by simp) (by simp)) hr
  · intro i
    fin_cases i
    · change s src = single (0 : Fin 3) (codeWord x ++ rest) 0
      simpa using hs
    · change s dst = single (0 : Fin 3) (codeWord x ++ rest) 1
      simpa [single] using he
    · change [] = single (0 : Fin 3) (codeWord x ++ rest) 2
      simp [single]
  · intro i
    fin_cases i
    · change Function.update (Function.update s src rest) dst x src = both (1 : Fin 3) 0 x rest 0
      simp [both, hd]
    · change Function.update (Function.update s src rest) dst x dst = both (1 : Fin 3) 0 x rest 1
      simp [both, single]
    · change [] = both (1 : Fin 3) 0 x rest 2
      simp [both, single]
  · intro j hn
    cases j with
    | inr j => rfl
    | inl j =>
      have h₁ : src ≠ j := by intro h; exact hn 0 (by simp [splitPorts, threeRegs, h])
      have h₂ : dst ≠ j := by intro h; exact hn 1 (by simp [splitPorts, threeRegs, h])
      change Function.update (Function.update s src rest) dst x j = s j
      rw [Function.update_of_ne h₂.symm, Function.update_of_ne h₁.symm]

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellRecordScan.lean
section

/-! # Reading sparse generator records once, in order

The reader extracts only the current command into private scratch. Its extent is recorded in
the bit framing. A nested body can be replayed by retaining its framed description locally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

/-- Record stream with an iteration marker in front of each self-delimiting command. -/
def records : List (List Bool) → List Bool
  | [] => []
  | row :: rest => true :: (codeWord row ++ records rest)

private def rowPorts : IO → IO ⊕ Unit
  | .row => .inr ()
  | .env => .inl .env
  | .out => .inl .out

private theorem rowPorts_inj : Function.Injective rowPorts := by
  intro a b h; cases a <;> cases b <;> simp_all [rowPorts]

private def iteration (handler : Fragment IO) : Fragment (IO ⊕ Unit) :=
  (Fragment.split (.inl .row) (.inr ())).seq (handler.mount rowPorts)

/-- A finite driver for every sparse command list handled by the given fixed dispatcher. -/
def scan (handler : Fragment IO) : Fragment IO :=
  (Fragment.each (.inl .row) (iteration handler)).hide

private def work (rest env out row : List Bool) : Stacks (IO ⊕ Unit) :=
  Sum.elim (io rest env out) fun _ => row

private theorem setDir (a e o r v : List Bool) :
    Function.update (work a e o r) (.inl .row) v = work v e o r := by
  funext i; cases i with
  | inl k => cases k <;> simp [work,io]
  | inr u => simp [work]

private theorem setRow (a e o r v : List Bool) :
    Function.update (work a e o r) (.inr ()) v = work a e o v := by
  funext i
  cases i with
  | inl k => simp [work]
  | inr u => cases u; simp [work]

private theorem iteration_run (handler : Fragment IO) (row rest env out emitted : List Bool)
    {t : ℕ} (h : handler.Runs t (io row env out) (io [] env (emitted.reverse ++ out))) :
    ∃ u ≤ 2*(7*row.length+10)+t, (iteration handler).Runs u
      (work (codeWord row ++ rest) env out []) (work rest env (emitted.reverse ++ out) []) := by
  obtain ⟨u, hu, split⟩ := Fragment.split_run (src := (Sum.inl IO.row : IO ⊕ Unit))
    (dst := Sum.inr ()) (by simp) (work (codeWord row ++ rest) env out []) row rest rfl rfl
  rw [setDir, setRow] at split
  refine ⟨u+t, by omega, Fragment.runs_seq _ _ split ?_⟩
  apply handler.runs_mount rowPorts_inj h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro k hk
    rcases k with (k|u)
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · cases u; exact (hk .row rfl).elim

private theorem scan_steps {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (Fragment.each (.inl .row) (iteration handler)).Runs d
        (work (records (rows.map payload)) env out [])
        (work [] env ((rows.flatMap emitted).reverse ++ out) []) := by
  induction rows generalizing out with
  | nil =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | cons a rows ih =>
    obtain ⟨t, ht, hr⟩ := h a List.mem_cons_self out
    obtain ⟨u, hu, run⟩ := iteration_run handler (payload a) (records (rows.map payload))
      env out (emitted a) hr
    obtain ⟨d, hd, next⟩ := ih ((emitted a).reverse ++ out) (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨1+u+d, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, records, List.flatMap_cons, List.reverse_append, List.append_assoc]
      apply Fragment.each_cons (u := work (records (rows.map payload)) env ((emitted a).reverse ++ out) [])
        (s := work (true :: (codeWord (payload a) ++ records (rows.map payload))) env out []) rfl _ next
      rwa [setDir]

/-- All sparse commands are passed to the dispatcher exactly once. The stream-processing
overhead is linear in the total encoded length, including for empty command lists. -/
theorem scan_run {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (scan handler).Runs d (io (records (rows.map payload)) env out)
        (io [] env ((rows.flatMap emitted).reverse ++ out)) := by
  obtain ⟨d, hd, run⟩ := scan_steps handler payload emitted cost env rows out h
  exact ⟨d,hd,Fragment.runs_hide run⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellDirectoryWire.lean
section

/-! # Typed sparse packets at the team-to-private boundary

Lists are prefixed by their numbers of entries. All natural fields are binary
records. Box contents occur once in the directory, independent of the number
of times or copies in which a box is visited. External wire values occupy a
separate private input stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- Length followed by the concatenation of the elements' word sequences. -/
def fieldList {α : Type} (enc : α → List ℕ) (xs : List α) : List ℕ :=
  xs.length :: xs.flatMap enc

/-- Three word fields for a possibly strided assignment-bank port. -/
def port (p : Port) : List ℕ := [p.base,p.copyStride,p.laneStride]

/-- One profile route uses two scalar fields and two ports. -/
def route (r : Route) : List ℕ := [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- One length-prefixed vector of scalar words. -/
def vector (xs : List ℕ) : List ℕ := xs.length :: xs

/-- Tagged representation of one private factor, including its one-copy table. -/
def factor : Factor → List ℕ
  | .truth ws rs => [0] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .sign ws rs => [1] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .gadget ws rs => [2] ++ vector ws ++ vector rs
  | .unary i p => [3,i] ++ port p

/-- Tagged representation of a public sparse record. -/
def record : Record → List ℕ
  | .zero c l p => [0,c,l] ++ port p
  | .equal c l p q => [1,c,l] ++ port p ++ port q
  | .box id base c stride => [2,id,base,c,stride]
  | .profile c p w hist rs => [3,c] ++ port p ++ [w] ++ vector hist ++ fieldList route rs

/-- Complete compact word input to the private evaluator. -/
def words (D : Directory) (privateWires : ℕ) : List ℕ :=
  [privateWires] ++ fieldList (fieldList factor) D.boxes ++ fieldList record D.records ++
    fieldList vector D.reportedCounts

/-- Actual bit framing consumed by the private stack machine. -/
def bits (D : Directory) (privateWires : ℕ) : List Bool :=
  CellMacro.Generator.records ((words D privateWires).map Nat.bits)

/-- The single packed burst delimits the typed packet and leaves external
assignment bits in their physical stack order. -/
def input (D : Directory) (privateWires : ℕ) (external : List Bool) : List Bool :=
  RationalHitting.StackLanguage.codeWord (bits D privateWires) ++ external

/-- A word parser may consume a prefix and return the untouched suffix. -/
abbrev Parser (α : Type) := List ℕ → Option (α × List ℕ)

/-- Read a scalar from the stream. -/
def scalar : Parser ℕ
  | [] => none
  | x::xs => some (x,xs)

/-- Run an element parser exactly the indicated number of times. -/
def many {α : Type} (p : Parser α) : ℕ → Parser (List α)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (a,xs) ← p xs
    let (as,xs) ← many p n xs
    return (a::as,xs)

/-- Parse a length-prefixed list without consuming following fields. -/
def list {α : Type} (p : Parser α) : Parser (List α) := fun xs => do
  let (n,xs) ← scalar xs
  many p n xs

private theorem many_append {α : Type} (enc : α → List ℕ) (p : Parser α)
    (h : ∀ a rest, p (enc a ++ rest) = some (a,rest)) (as : List α) (rest : List ℕ) :
    many p as.length (as.flatMap enc ++ rest) = some (as,rest) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [many, List.append_assoc, h, ih]

/-- Exact prefix/suffix behavior of a framed list parser. -/
theorem list_append {α : Type} (enc : α → List ℕ) (p : Parser α)
    (h : ∀ a rest, p (enc a ++ rest) = some (a,rest)) (as : List α) (rest : List ℕ) :
    list p (fieldList enc as ++ rest) = some (as,rest) := by
  simpa [list,fieldList,scalar] using many_append enc p h as rest

private theorem vector_append (xs rest : List ℕ) :
    list scalar (vector xs ++ rest) = some (xs,rest) := by
  simpa [fieldList,vector] using list_append (fun a : ℕ => [a]) scalar (fun _ _ => rfl) xs rest

/-- Decode a three-word port. -/
def readPort : Parser Port
  | a::b::c::xs => some (⟨a,b,c⟩,xs)
  | _ => none

private theorem port_append (p : Port) (rest : List ℕ) : readPort (port p ++ rest) = some (p,rest) := rfl

/-- Decode both ports and scalar fields of a route. -/
def readRoute : Parser Route
  | t::l::xs => do
    let (p,xs) ← readPort xs
    let (q,xs) ← readPort xs
    return (⟨t,l,p,q⟩,xs)
  | _ => none

private theorem route_append (r : Route) (rest : List ℕ) : readRoute (route r ++ rest) = some (r,rest) := by
  simp [readRoute, route, List.append_assoc, port_append]

private def booleans (xs : List ℕ) : Option (List Bool) :=
  xs.mapM fun x => if x = 0 then some false else if x = 1 then some true else none

private theorem booleans_map (xs : List Bool) : booleans (xs.map Bool.toNat) = some xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [booleans] at ih ⊢ <;> rw [ih] <;> rfl

/-- Reject unknown factor tags and Boolean rows with non-Boolean scalar words. -/
def readFactor : Parser Factor
  | 0::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.truth ws (← booleans rs),xs)
  | 1::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.sign ws (← booleans rs),xs)
  | 2::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.gadget ws rs,xs)
  | 3::i::xs => do
    let (p,xs) ← readPort xs
    return (.unary i p,xs)
  | _ => none

private theorem factor_append (f : Factor) (rest : List ℕ) : readFactor (factor f ++ rest) = some (f,rest) := by
  cases f <;> simp [readFactor,factor,List.append_assoc,vector_append,booleans_map,port_append]

/-- Decode a sparse record and retain all following words. -/
def readRecord : Parser Record
  | 0::c::l::xs => do
    let (p,xs) ← readPort xs
    return (.zero c l p,xs)
  | 1::c::l::xs => do
    let (p,xs) ← readPort xs
    let (q,xs) ← readPort xs
    return (.equal c l p q,xs)
  | 2::id::base::c::stride::xs => some (.box id base c stride,xs)
  | 3::c::xs => do
    let (p,xs) ← readPort xs
    let (w,xs) ← scalar xs
    let (hist,xs) ← list scalar xs
    let (rs,xs) ← list readRoute xs
    return (.profile c p w hist rs,xs)
  | _ => none

private theorem record_append (r : Record) (rest : List ℕ) : readRecord (record r ++ rest) = some (r,rest) := by
  cases r <;> simp [readRecord,record,List.append_assoc,port_append,scalar,vector_append,list_append route _ route_append]

/-- Decode the public row stream, private one-copy descriptions, and reported
subtotal addresses. A well-formed packet has no trailing words. -/
def parse : List ℕ → Option (ℕ × Directory) := fun xs => do
  let (priv,xs) ← scalar xs
  let (boxes,xs) ← list (list readFactor) xs
  let (rs,xs) ← list readRecord xs
  let (reports,xs) ← list (list scalar) xs
  if xs.isEmpty then return (priv,⟨boxes,rs,reports⟩) else none

/-- The parser recovers the complete original directory, with all offsets and multiplicities. -/
theorem parse_words (D : Directory) (priv : ℕ) : parse (words D priv) = some (priv,D) := by
  have hbox := list_append factor readFactor factor_append
  have h1 := list_append (fieldList factor) (list readFactor) hbox D.boxes
  have h2 := list_append record readRecord record_append D.records
  have h3 := list_append vector (list scalar) vector_append D.reportedCounts []
  simp [parse,words,List.append_assoc,scalar,h1,h2] at *
  exact h3 ▸ rfl

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridBoxFactors.lean
section

/-! # Private one-copy factors for the initial cells

Boolean rows and selected unary uses are read directly from the fine site's wire lanes.
Each lane points into the concatenation of the cell's private guessed wires and its
supplied boundary/port bits. Copy visits reuse one stored factor at the advertised stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The private guessed slab followed by the cell's supplied arguments. -/
noncomputable def stride := guessedSize N cell c + suppliedSize N cell c

/-- An individual fine input has one actual relative address within this cell copy. -/
noncomputable def lane (v : {v : N.Site // cell v = c}) :
    CellBox.Lane N v.val → Fin (stride N cell c)
  | .inl ⟨e,k⟩ => finSumFinEquiv (wire N cell c edgeID portID v e k)
  | .inr ⟨p,k⟩ => finSumFinEquiv (.inr (port N cell c edgeID portID v p k))

/-- The bank of a cell copy is obtained by concatenation, so that a shared internal
wire always reads the same bit at its two endpoints. -/
noncomputable def copyBits (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (i : Fin (stride N cell c)) : Bool :=
  (finSumFinEquiv.symm i).elim g x

/-- A Boolean check is a local table. A unary factor tests its actual selected wire
against the use bit supplied for this copy in the external report. -/
inductive Rule (N : Network D P bits) (v : N.Site) where
  | truth (table : (CellBox.Lane N v → Bool) → Bool)
  | unary (selected : CellBox.Lane N v) (report : Port)

/-- Truth-table rows in little-endian lane order, with the empty-input row included. -/
noncomputable def boolRows {L : Type} {d : ℕ} (order : L ≃ Fin d) (f : (L → Bool) → Bool) : List Bool :=
  List.ofFn fun k : Fin (2^d) => f (fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l)))

/-- Actual private factor passed to the sparse cell reader. The source order and
relative addresses are fixed independently of the copy count. -/
noncomputable def ruleFactor (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val))) :
    Rule N v.val → Factor
  | .truth f => .truth (List.ofFn fun i => (lane N cell c edgeID portID v (order.symm i)).val)
      (boolRows order f)
  | .unary l report => .unary (lane N cell c edgeID portID v l).val report

/-- Truth of the private factor on an actual assignment at the given offset and copy. -/
noncomputable def accepts (v : {v : N.Site // cell v = c}) (bank : ℕ → Bool) (off copy : ℕ) :
    Rule N v.val → Bool
  | .truth f => f (fun l => bank (off+(lane N cell c edgeID portID v l).val))
  | .unary l report => bank (off+(lane N cell c edgeID portID v l).val) == bank (report.atBit copy 0)

/-- The local sparse reader passes exactly the specified Boolean table or unary use
check at the physical addresses. Such initial factors have neither a sign nor a gadget ID. -/
theorem observe_rule (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (a : Rule N v.val) (bank : ℕ → Bool) (off copy : ℕ) :
    (ruleFactor N cell c edgeID portID v order a).observe bank off copy =
      if accepts N cell c edgeID portID v bank off copy a then some (false,none) else none := by
  cases a with
  | unary l report => simp [ruleFactor,Factor.observe,accepts]
  | truth f =>
    let addr (i) := (lane N cell c edgeID portID v (order.symm i)).val
    let bs (i) := finTwoEquiv.symm (bank (off+addr i))
    let row := finFunctionFinEquiv bs
    have hw : word bank ((List.ofFn addr).map (off + ·)) = row.val := by
      rw [List.map_ofFn]
      exact CellSparse.word_ofFn _ _
    have hf : (boolRows order f)[row.val]? = some (f fun l => bank (off+(lane N cell c edgeID portID v l).val)) := by
      rw [List.getElem?_eq_getElem (by simpa only [boolRows,List.length_ofFn] using row.isLt)]
      simp only [boolRows,List.getElem_ofFn,Fin.eta,row,bs,addr,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    change (if (boolRows order f)[word bank ((List.ofFn addr).map (off + ·))]? = some true
      then some (false,none) else none) = _
    rw [hw,hf]
    cases hb : f (fun l => bank (off+(lane N cell c edgeID portID v l).val)) <;> simp [accepts,hb]

/-- The serialized one-copy factor uses at most fourteen scalar words at degree three.
Unary uses need one relative wire address and the three fields of the report port. -/
theorem factor_words_le (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) (a : Rule N v.val) :
    (Packet.factor (ruleFactor N cell c edgeID portID v order a)).length ≤ 14 := by
  cases a with
  | unary => simp [Packet.factor,Packet.port,ruleFactor]
  | truth =>
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) degree
    simp only [Packet.factor,Packet.vector,ruleFactor,boolRows,List.length_append,List.length_cons,
      List.length_nil,List.length_map,List.length_ofFn]
    omega

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLoopCounter.lean
section

/-! # Binary loop index for repeated sparse private blocks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Release a port's contents before returning to the caller. -/
def erase (k : K) : Fragment K := plain (Structured.lower (clear k))

/-- Erasing costs at most twice the checked time of the binary stack clear program. -/
theorem erase_run (k : K) (s : Stacks K) :
    ∃ t ≤ 2*(2*(s k).length+1), (erase k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_clear k s)
  exact ⟨t,ht,runs_plain hr⟩

/-- Increment and normalize the canonical little-endian counter held on a caller port. -/
def advance (k : K) : Fragment K where
  Scratch := Bool
  body := Structured.lower <| .seq (increment (.inl k) (.inr false) (.inr true))
    (normalize (.inl k) (.inr false) (.inr true))

private theorem stepEval (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 14*a.bits.length+42, Eval
      (.seq (increment (.inl k) (.inr false) (.inr true))
        (normalize (.inl k) (.inr false) (.inr true)))
      (Sum.elim s (fun _ : Bool => []))
      (Sum.elim (Function.update s k (a+1).bits) (fun _ : Bool => [])) t := by
  let v : Stacks (K ⊕ Bool) := Sum.elim s (fun _ => [])
  let mid := Function.update v (.inl k) (incrementWord a.bits)
  have clean {u : Stacks (K ⊕ Bool)} (h0 : u (.inr false) = []) (h1 : u (.inr true) = []) :
      Function.update (Function.update u (.inr false) []) (.inr true) [] = u := by
    have hc : Function.update u (.inr false) [] = u := Function.update_eq_self_iff.mpr h0.symm
    rw [hc]
    exact Function.update_eq_self_iff.mpr h1.symm
  obtain ⟨t,ht,hr⟩ := eval_increment (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) v
  have hu : v (.inl k) = a.bits := hs
  rw [hu, clean (by rfl) (by rfl)] at hr
  obtain ⟨d,hd,hn⟩ := eval_normalize (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) mid
  have hm : mid (.inl k) = incrementWord a.bits := Function.update_self ..
  rw [hm, clean (by rfl) (by rfl)] at hn
  have hnrm : normalizeWord (incrementWord a.bits) = (a+1).bits := by
    rw [normalizeWord_eq_bits, incrementWord_value, wordValue_bits]
  rw [hnrm] at hn
  have he : Function.update mid (.inl k) (a+1).bits = Sum.elim (Function.update s k (a+1).bits) (fun _ => []) := by
    dsimp only [mid]
    rw [Function.update_idem]
    funext i
    rcases i with (j|b)
    · change Function.update v (.inl k) (a+1).bits (.inl j) = Function.update s k (a+1).bits j
      by_cases h : j = k
      · subst j; simp
      · rw [Function.update_of_ne (fun he => h (Sum.inl.inj he)), Function.update_of_ne h]
        rfl
    · change Function.update v (.inl k) (a+1).bits (.inr b) = []
      rw [Function.update_of_ne (by simp)]
      rfl
  rw [he] at hn
  refine ⟨1+t+d, ?_, Eval.seq hr hn⟩
  rw [hu] at ht
  rw [hm] at hd
  have hg := incrementWord_length a.bits
  change t ≤ 7*a.bits.length+2*0+2*0+18 at ht
  change d ≤ 7*(incrementWord a.bits).length+2*0+2*0+16 at hd
  omega

/-- Increment works through arbitrarily many carry bits and canonicalizes the result. -/
theorem advance_run (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 2*(14*a.bits.length+42), (advance k).Runs t s (Function.update s k (a+1).bits) := by
  obtain ⟨t,ht,hr⟩ := stepEval k s a hs
  obtain ⟨d,hd,h⟩ := Structured.run hr
  exact ⟨d,hd.trans (Nat.mul_le_mul_left _ ht),h⟩

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellBranchPrimitives.lean
section

/-! # Nondestructive empty-stack dispatch for cell fragments

A caller can clear a port or select a returning fragment by testing its
emptiness. On a nonempty port the test restores the popped bit before
the selected fragment starts, preserving all the caller's input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment
open VPVNP.RAMTape
open Structured
open OAI.Computability.BorderVNP.CellMacro.Structured (test test_empty test_false test_true)

variable {K : Type} [DecidableEq K]

/-- Discard the entire bit word in a caller stack. -/
abbrev clearStack (k : K) : Fragment K := erase k

/-- The checked clearing loop costs at most four instructions per bit and two at termination. -/
theorem clearStack_run (k : K) (s : Stacks K) :
    ∃ t ≤ 4*(s k).length+2, (clearStack k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, run⟩ := erase_run k s
  exact ⟨t, by omega, run⟩

/-- Test emptiness of a public stack and enter one of two fragments with disjoint scratch registers. -/
def ifEmpty (k : K) (zero nonzero : Fragment K) : Fragment K where
  Scratch := zero.Scratch ⊕ nonzero.Scratch
  body := test (.inl k) (zero.body.onPorts (Sum.map id Sum.inl))
    (nonzero.body.onPorts (Sum.map id Sum.inr)) (nonzero.body.onPorts (Sum.map id Sum.inr))

/-- The empty branch begins with the original bank, costing only the test instruction. -/
theorem ifEmpty_empty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k = []) (h : zero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+1) s u := by
  apply test_empty (s := (ifEmpty k zero nonzero).bank s) (v := (ifEmpty k zero nonzero).bank u)
    (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = [] from hs)
  apply zero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- Testing a nonempty stack costs the pop and its restoring push; the called
fragment sees exactly the original state regardless of the leading bit. -/
theorem ifEmpty_nonempty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k ≠ []) (h : nonzero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+2) s u := by
  obtain ⟨bit, rest, hb⟩ := List.exists_cons_of_ne_nil hs
  have branch : (nonzero.body.onPorts (Sum.map id Sum.inr)).Runs t
      ((ifEmpty k zero nonzero).bank s) ((ifEmpty k zero nonzero).bank u) := by
    apply nonzero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl
  rw [show t+2 = 1+t+1 by omega]
  cases bit with
  | false => exact test_false (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = false :: rest from hb) branch
  | true => exact test_true (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = true :: rest from hb) branch

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellMoveWord.lean
section

/-! # Order-preserving transfer of a generator word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Updating one public register does not affect the private bank. -/
theorem update_left {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (k : K) (w : List Bool) :
    Function.update (Sum.elim s z) (.inl k) w = Sum.elim (Function.update s k w) z := by
  funext i
  cases i with
  | inl i => by_cases hi : i = k <;> simp [hi]
  | inr i => simp

/-- Updating one private register does not affect the public bank. -/
theorem update_right {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (j : J) (w : List Bool) :
    Function.update (Sum.elim s z) (.inr j) w = Sum.elim s (Function.update z j w) := by
  funext i
  cases i with
  | inl i => simp
  | inr i => by_cases hi : i = j <;> simp [hi]

/-- Move a word to an empty destination, using two reversals through a private register. -/
def moveWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (move (.inl src) (.inl dst) (.inr ()))

/-- Both the source and the temporary register are empty on return. -/
theorem moveWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (hdst : s dst = []) :
    ∃ t ≤ 2*(4*(s src).length+3), (moveWord src dst).Runs t s
      (Function.update (Function.update s src []) dst (s src)) := by
  let r := moveWord src dst
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_move (a := Sum.inl src) (b := Sum.inl dst)
    (tmp := Sum.inr ()) (by simpa) (by simp) (by simp) (r.bank s) hdst rfl)
  refine ⟨t, ht, ?_⟩
  erw [update_left, update_left] at hr
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellExpressionCall.lean
section

/-! # Calling binary address procedures with an enclosing loop environment

The caller frames the row, copies the environment, and runs a fixed procedure in its own
register bank. Returning its binary result to the row preserves the environment and every
previously emitted bit. This also applies when the procedure uses the same register for its
input and output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage VPVNP.RAMTape

variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A × B → C}

/-- Call a clean pair-input procedure on the row and environment and place its result on the row. -/
def pairCall (p : Procedure (pairCode ca cb) cc f) : Fragment IO :=
  let copyEnv := Fragment.copyWord (.inl IO.env) (.inr p.input)
  let packRow := Fragment.prepend (.inl IO.row) (.inr p.input)
  let call := (Fragment.plain (Structured.lower p.program)).mount (Sum.inr (α := IO))
  let ret := Fragment.moveWord (.inr p.output) (.inl IO.row)
  (copyEnv.seq (packRow.seq (call.seq ret))).hide

/-- A polynomial in the framed input length bounds the call, including register transfers. -/
def pairClock (p : Procedure (pairCode ca cb) cc f) : TimeBound :=
  32 * .variable + 32 + 10 * p.bound

private theorem io_set_row (row env out newRow : List Bool) :
    Function.update (io row env out) IO.row newRow = io newRow env out := by
  funext k; cases k <;> rfl

private theorem single_set {K : Type} [DecidableEq K] (k : K) (xs ys : List Bool) :
    Function.update (single k xs) k ys = single k ys := Function.update_idem ..

/-- Actual elementary steps, with empty private registers on both ends of the call. -/
theorem pairCall_run (p : Procedure (pairCode ca cb) cc f) (a : A) (b : B) (out : List Bool) :
    ∃ t ≤ (pairClock p).eval ((pairCode ca cb (a,b)).length+1),
      (pairCall p).Runs t (io (ca a) (cb b) out) (io (cc (f (a,b))) (cb b) out) := by
  let s₀ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (fun _ => [])
  let s₁ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (single p.input (cb b))
  let s₂ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.input (pairCode ca cb (a,b)))
  let s₃ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.output (cc (f (a,b))))
  let s₄ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (cc (f (a,b))) (cb b) out) (fun _ => [])
  obtain ⟨t₁, ht₁, h₁⟩ := Fragment.copyWord_run (src := Sum.inl IO.env) (dst := Sum.inr p.input)
    (by simp) s₀
  have e₁ : Function.update s₀ (.inr p.input) (s₀ (.inl .env)) = s₁ := Fragment.update_right ..
  rw [e₁] at h₁
  obtain ⟨t₂, ht₂, h₂⟩ := Fragment.prepend_run (src := Sum.inl IO.row) (dst := Sum.inr p.input)
    (by simp) s₁
  have e₂ : Function.update (Function.update s₁ (.inl .row) []) (.inr p.input)
      (codeWord (s₁ (.inl .row)) ++ s₁ (.inr p.input)) = s₂ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (codeWord (ca a) ++ single p.input (cb b) p.input) = _
    rw [Fragment.update_left, io_set_row, Fragment.update_right, single_self, single_set]
    rfl
  rw [e₂] at h₂
  obtain ⟨v, hv, h⟩ := p.correct (a,b)
  obtain ⟨t₃, ht₃, h₃⟩ := Structured.run h
  let call := Fragment.plain (Structured.lower p.program)
  have hcall : (call.mount Sum.inr).Runs t₃ s₂ s₃ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain h₃)
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₄, ht₄, h₄⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl IO.row)
    (by simp) s₃ rfl
  have e₄ : Function.update (Function.update s₃ (.inr p.output) []) (.inl .row) (s₃ (.inr p.output)) = s₄ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (single p.output (cc (f (a,b))) p.output) = _
    rw [Fragment.update_right, single_set, single_nil, Fragment.update_left, single_self, io_set_row]
  rw [e₄] at h₄
  refine ⟨t₁+(t₂+(t₃+t₄)), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁
    (Fragment.runs_seq _ _ h₂ (Fragment.runs_seq _ _ hcall h₄)))⟩
  change t₁ ≤ 2*(7*(cb b).length+2*0+7) at ht₁
  change t₂ ≤ 2*(6*(ca a).length+5) at ht₂
  change t₄ ≤ 2*(4*(single p.output (cc (f (a,b))) p.output).length+3) at ht₄
  rw [single_self] at ht₄
  have hsize := p.size (a,b)
  simp only [pairClock, TimeBound.eval_add, TimeBound.eval_mul, TimeBound.eval_variable,
    TimeBound.eval_numeral, pairCode_length] at *
  omega

/-- Fixed-depth private expression evaluator, with binary result on the row register. -/
noncomputable def eval (d : ℕ) : Fragment IO := pairCall (Address.machine d).choose

/-- The time bound depends only on the fixed expression depth and the encoded input length. -/
noncomputable def evalClock (d : ℕ) : TimeBound := pairClock (Address.machine d).choose

/-- Evaluate the packed syntax tree in its original lexical environment. -/
theorem eval_run (d : ℕ) (e : CellSparse.NatExpr) (env : List ℕ) (out : List Bool)
    (hd : Address.depth e ≤ d) :
    ∃ t ≤ (evalClock d).eval ((Coding.code (Address.pack d e,env)).length+1),
      (eval d).Runs t (io (Coding.code (Address.pack d e)) (Coding.code env) out)
        (io (e.eval env).bits (Coding.code env) out) := by
  have h := pairCall_run (Address.machine d).choose (Address.pack d e) env out
  rw [Address.eval_pack e env hd] at h
  exact h

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellGeneratorDepth.lean
section

/-! # Fixed address and control depths for private sparse generators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- Actual limits for the finite generator dispatcher. Sequences do not consume
control depth. A comparison costs two extra arithmetic levels for its compiled
difference `(a-b)+(b-a)`. -/
def Stmt.FitsDepth (d h : ℕ) : Stmt → Prop
  | .nil | .fixed _ => True
  | .read a => depth a ≤ d
  | .bit a b => depth a ≤ d ∧ depth b ≤ d
  | .seq a b => a.FitsDepth d h ∧ b.FitsDepth d h
  | .loop a s => 0 < h ∧ depth a ≤ d ∧ s.FitsDepth d (h-1)
  | .ifEq a b s t => 0 < h ∧ max (depth a) (depth b) + 2 ≤ d ∧ s.FitsDepth d (h-1) ∧ t.FitsDepth d (h-1)

/-- Boolean tests include an addition of the temporary-stack depth at each read. -/
def Term.FitsAddr (d : ℕ) : Term → Prop
  | .lit _ => True
  | .wire a => depth a + 1 ≤ d
  | .paramBit a b => depth a ≤ d ∧ depth b ≤ d
  | .not a => a.FitsAddr d
  | .and a b | .or a b => a.FitsAddr d ∧ b.FitsAddr d

/-- Arbitrarily long sequences of individually fitting records require the same
lexical-control bound. -/
theorem sequence_fitsDepth (l : List Stmt) {d h : ℕ} (hl : ∀ x ∈ l, x.FitsDepth d h) :
    (sequence l).FitsDepth d h := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨hl _ List.mem_cons_self, ih (fun i hi => hl _ (.tail _ hi))⟩

/-- Compiling a local Boolean expression adds no loop or conditional nesting. -/
theorem Term.emit_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h temp : ℕ) :
    (a.emit temp).FitsDepth d h := by
  induction a generalizing temp with
  | lit _ => trivial
  | wire v => simpa only [emit,Stmt.FitsDepth,FitsAddr,depth,zero_max] using ha
  | paramBit _ _ => exact ha
  | not a ih => exact ⟨ih ha temp,trivial,trivial⟩
  | and a b iha ihb | or a b iha ihb =>
    obtain ⟨h₁,h₂⟩ := ha
    simp only [emit,sequence,List.foldr_cons,List.foldr_nil,Stmt.FitsDepth,flip]
    simp [iha h₁, ihb h₂]

/-- Emitting a Boolean guard preserves its address bound and uses no lexical branching. -/
theorem Term.guard_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h : ℕ) :
    a.guard.FitsDepth d h := ⟨a.emit_fitsDepth ha h 0,trivial⟩

@[simp] theorem depth_weaken (a : NatExpr) : depth a.weaken = depth a := by
  induction a <;> simp [NatExpr.weaken,depth, *]

@[simp] theorem Term.weaken_fitsAddr (a : Term) (d : ℕ) : a.weaken.FitsAddr d ↔ a.FitsAddr d := by
  induction a <;> simp [weaken,FitsAddr, *]

@[simp] theorem Term.equal_fitsAddr (a b : Term) (d : ℕ) :
    (a.equal b).FitsAddr d ↔ a.FitsAddr d ∧ b.FitsAddr d := by simp [equal,FitsAddr]

/-- A static list of matches is compiled at the same bounded address depth. -/
theorem Term.any_fitsAddr (l : List Term) (d : ℕ) (h : ∀ a ∈ l, a.FitsAddr d) : (Term.any l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h _ List.mem_cons_self,ih (fun x hx => h _ (.tail _ hx))⟩

namespace Prefix

/-- Prefix initialization uses one loop and one index comparison. -/
theorem initGen_fitsDepth (base cap d h : ℕ) (hd : 5 ≤ d) (hh : 2 ≤ h) : (initGen base cap).FitsDepth d h := by
  dsimp only [initGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [flagTerm,Term.FitsAddr,depth] <;> omega

/-- The per-row generator adds only a constant to the caller's symbolic address
depth, even when the row index comes from an enclosing box-copy loop. -/
theorem stepGen_fitsDepth (base cap : ℕ) (i : NatExpr) (m : Term) {d h : ℕ}
    (hi : depth i + 5 ≤ d) (hm : m.FitsAddr d) (hh : 2 ≤ h) : (stepGen base cap i m).FitsDepth d h := by
  dsimp only [stepGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [rowTest,Term.FitsAddr,flagTerm,depth,hm] <;> omega

/-- Three levels of lexical control suffice for a complete prefix table. -/
theorem generator_fitsDepth (base copies cap : ℕ) (m : NatExpr → Term) {d h : ℕ}
    (hd : 5 ≤ d) (hm : (m (.index 0)).FitsAddr d) (hh : 3 ≤ h) :
    (generator base copies cap m).FitsDepth d h :=
  ⟨initGen_fitsDepth _ _ _ _ hd (by omega),by omega,by simp [depth],
    stepGen_fitsDepth _ _ _ _ (by simpa [depth] using hd) hm (by omega)⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

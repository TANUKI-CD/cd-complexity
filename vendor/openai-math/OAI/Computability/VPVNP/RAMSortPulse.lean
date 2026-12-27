-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Basic

-- OAI/Computability/VPVNP/LeafBijection.lean
section

/-!
# Matching terminal occurrences to query slots

The terminal word and the query have a label-preserving bijection of positions
exactly when they represent the same multiset. For a query with distinct labels
the bijection is unique.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- An assignment of every terminal occurrence to a distinct query slot with its label. -/
abbrev LeafBijection {V : Type*} {m : ℕ} (l : List V) (q : Fin m → V) :=
  { e : Fin l.length ≃ Fin m // ∀ i, l.get i = q (e i) }

namespace LeafBijection

private theorem exists_equiv_of_perm {V : Type*} {l r : List V} (h : l.Perm r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l.get i = r.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons a l r _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨((finSuccEquiv l.length).trans (Equiv.optionCongr e)).trans
      (finSuccEquiv r.length).symm, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using he j
  | swap a b l =>
    let z : Fin (l.length + 2) := 0
    let o : Fin (l.length + 2) := (0 : Fin (l.length + 1)).succ
    refine ⟨Equiv.swap z o, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [show (0 : Fin (l.length + 2)) = z from rfl, Equiv.swap_apply_left]
      rfl
    · rw [show (0 : Fin (l.length + 1)).succ = o from rfl, Equiv.swap_apply_right]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [z]) (fun h => Fin.succ_ne_zero k (Fin.succ_inj.mp h))]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e, he⟩ := ih₁
    obtain ⟨f, hf⟩ := ih₂
    exact ⟨e.trans f, fun i => (he i).trans (hf (e i))⟩

/-- Assignments exist exactly for the multiset of terminals selected by the query. -/
theorem nonempty_iff {V : Type*} {m : ℕ} (l : List V) (q : Fin m → V) :
    Nonempty (LeafBijection l q) ↔
      (l : Multiset V) = (List.ofFn q : Multiset V) := by
  rw [Multiset.coe_eq_coe]
  constructor
  · rintro ⟨⟨e, he⟩⟩
    have hlen : l.length = m := by simpa using Fintype.card_congr e
    subst m
    have h : l.get = q ∘ e := funext he
    have hw : l = List.ofFn (q ∘ e) := (List.ofFn_get l).symm.trans (congrArg List.ofFn h)
    exact (congrArg (fun w => w.Perm (List.ofFn q)) hw).mpr (Equiv.Perm.ofFn_comp_perm e q)
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_of_perm h
    refine ⟨⟨e.trans (finCongr List.length_ofFn), fun i => ?_⟩⟩
    exact (he i).trans (List.get_ofFn q (e i))

/-- Distinct query labels determine the assignment at every terminal occurrence. -/
theorem subsingleton_of_injective {V : Type*} {m : ℕ} (l : List V)
    {q : Fin m → V} (hq : Function.Injective q) : Subsingleton (LeafBijection l q) :=
  ⟨fun a b => Subtype.ext <| Equiv.ext fun i => hq ((a.2 i).symm.trans (b.2 i))⟩

end LeafBijection
end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseQuery.lean
section

/-!
# Querying a grammar coefficient by leaf assignments

In equation (8.1) of *VP and VNP differ over every field*, the queried monomial
contains one distinct variable for each bit position. Its coefficient is the sum of
the parse weights, counting each bijective assignment of terminal occurrences to
matching query positions once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial
variable {V R H : Type*} {n m : ℕ} [CommSemiring R]

/-- A list of terminals contributes one copy of each listed variable. -/
theorem list_prod_X_eq_monomial (l : List V) :
    (l.map (X (R := R))).prod =
      monomial ((l.map (fun v ↦ Finsupp.single v 1)).sum) 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, X, monomial_mul_monomial, one_mul]

private theorem terminalExponents_eq_multiset [DecidableEq V] (l : List V) :
    (l.map (fun v ↦ Finsupp.single v (1 : ℕ))).sum = (l : Multiset V).toFinsupp := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← Multiset.toFinsupp_singleton, ← map_add]
    rfl

/-- The terminal exponent vector matches the queried monomial exactly when the two
words have the same multiset of variables. -/
theorem terminalExponents_eq_query_iff (l : List V) (q : Fin m → V) :
    (l.map (fun v ↦ Finsupp.single v (1 : ℕ))).sum = ∑ i, Finsupp.single (q i) 1 ↔
      (l : Multiset V) = (List.ofFn q : Multiset V) := by
  classical
  have he : ∑ i, Finsupp.single (q i) 1 =
      ((List.ofFn q).map (fun v ↦ Finsupp.single v (1 : ℕ))).sum := by
    simp [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [he]
  rw [terminalExponents_eq_multiset, terminalExponents_eq_multiset]
  exact Multiset.toFinsupp.injective.eq_iff

variable [Fintype V] [Fintype H]
open scoped Classical

/-- Extract the coefficient by comparing multisets of terminal variables. -/
theorem coeff_eval_query_multiset (G : ParseGrammar R V H n) (d : Fin n) (h : H)
    (q : Fin m → V) :
    (G.eval d h).coeff (∑ i, Finsupp.single (q i) 1) =
      ∑ p : OrderedParse V H d.val,
        if (p.leaves : Multiset V) = (List.ofFn q : Multiset V) then G.weight d h p else 0 := by
  rw [G.eval_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [list_prod_X_eq_monomial, C_mul_monomial, coeff_monomial]
  simp [terminalExponents_eq_query_iff]

/-- For an injective query this coefficient counts one weight for each parse and each
bijective, label-preserving assignment of its leaves to the queried positions. -/
theorem coeff_eval_query_bijections (G : ParseGrammar R V H n) (d : Fin n) (h : H)
    (q : Fin m → V) (hq : Function.Injective q) :
    (G.eval d h).coeff (∑ i, Finsupp.single (q i) 1) =
      ∑ p : OrderedParse V H d.val, ∑ _ : LeafBijection p.leaves q, G.weight d h p := by
  rw [G.coeff_eval_query_multiset]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let := LeafBijection.subsingleton_of_injective p.leaves hq
  by_cases hmatch : (p.leaves : Multiset V) = (List.ofFn q : Multiset V)
  · obtain ⟨e⟩ := (LeafBijection.nonempty_iff _ _).mpr hmatch
    let : Unique (LeafBijection p.leaves q) := ⟨⟨e⟩, fun _ ↦ Subsingleton.elim _ _⟩
    simp [hmatch]
  · have : IsEmpty (LeafBijection p.leaves q) :=
      not_nonempty_iff.mp (fun he ↦ hmatch ((LeafBijection.nonempty_iff _ _).mp he))
    simp [hmatch]

/-- The query of (8.1) pairs the position index with the requested bit.
Distinct first coordinates make the query injective over every coefficient semiring. -/
theorem coeff_eval_paired_bijections (G : ParseGrammar R (Fin m × Bool) H n)
    (d : Fin n) (h : H) (x : Fin m → Bool) :
    (G.eval d h).coeff (pairedExponent x) =
      ∑ p : OrderedParse (Fin m × Bool) H d.val,
        ∑ _ : LeafBijection p.leaves (fun i ↦ (i, x i)), G.weight d h p := by
  refine (G.coeff_eval_query_bijections d h (fun i ↦ (i, x i)) fun _ _ e ↦
    congrArg Prod.fst e).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext
  simp

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseHistogram.lean
section

/-!
# Production histograms for ordered grammar parses

In §§8.1 and 9.3 of *VP and VNP differ over every field*, each occurrence of a production
adds one to its label's exponent. The paired-word coefficient counts an ordered tree
together with a bijection from its leaves to the positions of the queried word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial

variable {V H : Type*} {n m : ℕ}

/-- The exponent of each terminal or binary production label in a given ordered parse. -/
noncomputable def histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    GrammarLabel V H n →₀ ℕ :=
  match d, p with
  | ⟨0, _⟩, .leaf v => Finsupp.single (.inl (h, v)) 1
  | ⟨k + 1, hk⟩, .node b i j left right =>
    Finsupp.single (.inr ⟨⟨k + 1, hk⟩, h, b, i, j⟩) 1 +
      histogram (leftDegree ⟨k + 1, hk⟩ b) i left +
      histogram (rightDegree ⟨k + 1, hk⟩ b) j right
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- Every occurrence contributes its own label, and multiplication adds the occurrences. -/
theorem universalGrammar_weight_eq_histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (universalGrammar V H n).weight d h p = monomial (histogram d h p) (1 : ℤ) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [histogram, weight_leaf]
        rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [histogram, weight_node,
          ih (leftDegree d b) (leftDegree_lt d b) i l,
          ih (rightDegree d b) (rightDegree_lt d b) j r]
        simp [universalGrammar, X, d]

/-- A parse with `d.val + 1` leaves uses `d.val` internal labels and one terminal label per leaf. -/
theorem histogram_degree (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (histogram d h p).degree = 2 * d.val + 1 := by
  classical
  have hom := universalGrammar_weight_isHomogeneous d h p
  rw [universalGrammar_weight_eq_histogram] at hom
  apply (hom.degree_eq_sum_deg_support (s := histogram d h p) ?_).symm
  simp

theorem histogram_sum [Fintype V] [Fintype H] (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ∑ label, histogram d h p label = 2 * d.val + 1 := by
  rw [← Finsupp.degree_eq_sum, histogram_degree]

/-- One of the choices counted in the coefficient query, retaining the ordered tree
and its bijective assignment to the paired bit positions. -/
abbrev ParseChoice (H : Type*) (d : Fin n) (x : Fin m → Bool) :=
  Σ p : OrderedParse (Fin m × Bool) H d.val, LeafBijection p.leaves (fun i => (i, x i))

/-- The query polynomial `Bₓ` is the integer sum of the histogram monomials of its parses. -/
theorem labelQuery_eq_sum_histogram [Fintype H] (d : Fin n) (h : H) (x : Fin m → Bool) :
    labelQuery d h x = ∑ a : ParseChoice H d x, monomial (histogram d h a.1) 1 := by
  rw [labelQuery, coeff_eval_paired_bijections, Fintype.sum_sigma]
  simp_rw [universalGrammar_weight_eq_histogram]

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedCounterPreorder.lean
section

/-!
# Preorder choices for the coefficient counter

A terminal choice names its input position. The terminal bit comes from that
position in the assembled word. A binary choice gives the ordered child states
and their split. Its legal range depends on the pending subtree's degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open ParseGrammar

variable {n m : ℕ} {H : Type*}

/-- Branch data at one pending node. The stack determines the required constructor. -/
inductive Token (m : ℕ) (H : Type*) where
  | terminal (position : Fin m)
  | binary (split : ℕ) (leftState rightState : H)
  deriving DecidableEq

/-- Serialize an ordered parse by visiting the parent before either child. -/
def preorder {d : ℕ} : OrderedParse (Fin m × Bool) H d → List (Token m H)
  | .leaf v => [.terminal v.1]
  | .node b i j left right => .binary b.val i j :: (preorder left ++ preorder right)

@[simp] theorem length_preorder {d : ℕ} (p : OrderedParse (Fin m × Bool) H d) :
    (preorder p).length = 2 * d + 1 := by
  induction p with
  | leaf => rfl
  | node b _ _ _ _ hl hr =>
    simp [preorder, hl, hr]
    have := b.isLt
    omega

/-- Every terminal of the parse reads the bit in its specified position. -/
def Agrees (x : Fin m → Bool) {d : ℕ} (p : OrderedParse (Fin m × Bool) H d) : Prop :=
  ∀ v ∈ p.leaves, v.2 = x v.1

@[simp] theorem agrees_leaf (x : Fin m → Bool) (v : Fin m × Bool) :
    Agrees x (OrderedParse.leaf (H := H) v) ↔ v.2 = x v.1 := by
  simp [Agrees, OrderedParse.leaves]

@[simp] theorem agrees_node (x : Fin m → Bool) {d : ℕ} (b : Fin (d + 1)) (i j : H)
    (left : OrderedParse (Fin m × Bool) H b.val) (right : OrderedParse (Fin m × Bool) H (d - b.val)) :
    Agrees x (.node b i j left right) ↔ Agrees x left ∧ Agrees x right := by
  simp [Agrees, OrderedParse.leaves, or_imp, forall_and]

/-- Decode one tree and return the unconsumed choices. -/
def readTree (x : Fin m → Bool) : (d : ℕ) → List (Token m H) →
    Option (OrderedParse (Fin m × Bool) H d × List (Token m H))
  | 0, .terminal j :: more => some (.leaf (j, x j), more)
  | k + 1, .binary b i j :: more => do
    if hb : b < k + 1 then
      let (left, rest) ← readTree x b more
      let (right, tail) ← readTree x (k - b) rest
      return (.node ⟨b, hb⟩ i j left right, tail)
    else none
  | _, _ => none
termination_by d _ => d
decreasing_by all_goals omega

theorem readTree_preorder (x : Fin m → Bool) {d : ℕ} (p : OrderedParse (Fin m × Bool) H d)
    (hp : Agrees x p) (tail : List (Token m H)) :
    readTree x d (preorder p ++ tail) = some (p, tail) := by
  induction p generalizing tail with
  | leaf v =>
    rw [agrees_leaf] at hp
    obtain ⟨j, v⟩ := v
    change v = x j at hp
    subst v
    simp [preorder, readTree]
  | node b i j left right hl hr =>
    obtain ⟨hl', hr'⟩ := (agrees_node ..).mp hp
    simp [preorder, List.append_assoc, readTree, b.isLt, hl hl', hr hr']

theorem readTree_sound (x : Fin m → Bool) (d : ℕ) (ts : List (Token m H))
    (p : OrderedParse (Fin m × Bool) H d) (tail : List (Token m H))
    (hr : readTree x d ts = some (p, tail)) :
    Agrees x p ∧ ts = preorder p ++ tail := by
  induction d using Nat.strong_induction_on generalizing ts tail with
  | h d ih =>
    cases d with
    | zero =>
      cases ts with
      | nil => simp [readTree] at hr
      | cons t more =>
        cases t with
        | binary => simp [readTree] at hr
        | terminal j =>
          simp [readTree] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp [preorder]
    | succ k =>
      cases ts with
      | nil => simp [readTree] at hr
      | cons t more =>
        cases t with
        | terminal => simp [readTree] at hr
        | binary b i j =>
          by_cases hb : b < k + 1
          · cases hl : readTree x b more with
            | none => simp [readTree, hb, hl] at hr
            | some l =>
              obtain ⟨left, rest⟩ := l
              cases hright : readTree x (k - b) rest with
              | none => simp [readTree, hb, hl, hright] at hr
              | some r =>
                obtain ⟨right, endBits⟩ := r
                simp [readTree, hb, hl, hright] at hr
                obtain ⟨rfl, rfl⟩ := hr
                obtain ⟨h₁, e₁⟩ := ih b hb more left rest hl
                obtain ⟨h₂, e₂⟩ := ih (k - b) (by omega) rest right endBits hright
                simp [h₁, h₂, preorder, e₁, e₂, List.append_assoc]
          · simp [readTree, hb] at hr

/-- Leaf locations encountered by the mark array, in visitation order. -/
def positions (ts : List (Token m H)) : List (Fin m) :=
  ts.filterMap fun
    | .terminal j => some j
    | .binary .. => none

@[simp] theorem positions_preorder {d : ℕ} (p : OrderedParse (Fin m × Bool) H d) :
    positions (preorder p) = p.leaves.map Prod.fst := by
  induction p with
  | leaf => rfl
  | node b i j l r hl hr =>
    simpa [positions, preorder, OrderedParse.leaves, List.filterMap_append] using
      congrArg₂ List.append hl hr

private theorem agrees_of_bijection (x : Fin m → Bool) {d : ℕ} (p : OrderedParse (Fin m × Bool) H d)
    (e : LeafBijection p.leaves (fun j => (j, x j))) : Agrees x p := by
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  rw [e.property i]

private theorem marks_of_bijection {d : ℕ} (p : OrderedParse (Fin m × Bool) H d)
    (x : Fin m → Bool) (e : LeafBijection p.leaves (fun j => (j, x j))) :
    (positions (preorder p)).Nodup := by
  rw [positions_preorder, List.nodup_iff_injective_getElem]
  intro i j he
  let i' : Fin p.leaves.length := ⟨i.val, by simpa using i.isLt⟩
  let j' : Fin p.leaves.length := ⟨j.val, by simpa using j.isLt⟩
  have he' : e.val i' = e.val j' := by
    have hx := congrArg Prod.fst (e.property i')
    have hy := congrArg Prod.fst (e.property j')
    refine hx.symm.trans ((Eq.trans ?_ hy))
    simpa [i', j', List.get_eq_getElem] using he
  exact Fin.ext (congrArg (fun a : Fin p.leaves.length => a.val) (e.val.injective he'))

private noncomputable def bijectionOfMarks {d : ℕ} (hsize : d + 1 = m)
    (p : OrderedParse (Fin m × Bool) H d) (x : Fin m → Bool) (ha : Agrees x p)
    (hn : (positions (preorder p)).Nodup) : LeafBijection p.leaves (fun j => (j, x j)) := by
  let loc (i : Fin p.leaves.length) := (p.leaves.get i).1
  have hb : Function.Bijective loc := by
    apply (Fintype.bijective_iff_injective_and_card loc).2
    refine ⟨?_, by simp [hsize]⟩
    rw [positions_preorder, List.nodup_iff_injective_getElem] at hn
    intro i j hij
    apply Fin.ext
    let i' : Fin (p.leaves.map Prod.fst).length := ⟨i.val, by simpa using i.isLt⟩
    let j' : Fin (p.leaves.map Prod.fst).length := ⟨j.val, by simpa using j.isLt⟩
    exact congrArg (fun a : Fin (p.leaves.map Prod.fst).length => a.val) (@hn i' j' (by simpa [loc, i', j', List.get_eq_getElem] using hij))
  refine ⟨Equiv.ofBijective loc hb, fun i => Prod.ext rfl ?_⟩
  exact ha _ (List.get_mem ..)

/-- Complete decoder with the distinct-position check used by the counter.
The computation returns the unique decoded parse and rejects trailing tokens. -/
def checkedTree (x : Fin m → Bool) (d : ℕ) (ts : List (Token m H)) :
    Option (OrderedParse (Fin m × Bool) H d) := do
  let (p, tail) ← readTree x d ts
  if tail.isEmpty && decide (positions ts).Nodup then return p else none

theorem checkedTree_eq_some_iff (x : Fin m → Bool) {d : ℕ} (ts : List (Token m H))
    (p : OrderedParse (Fin m × Bool) H d) :
    checkedTree x d ts = some p ↔
      Agrees x p ∧ ts = preorder p ∧ (positions ts).Nodup := by
  constructor
  · intro h
    cases hr : readTree x d ts with
    | none => simp [checkedTree, hr] at h
    | some v =>
      obtain ⟨q, tail⟩ := v
      simp [checkedTree, hr] at h
      obtain ⟨⟨rfl, hn⟩, rfl⟩ := h
      obtain ⟨ha, he⟩ := readTree_sound x d ts q [] hr
      exact ⟨ha, by simpa using he, hn⟩
  · rintro ⟨ha, rfl, hn⟩
    have hr := readTree_preorder x p ha []
    rw [List.append_nil] at hr
    simp [positions_preorder] at hn
    simp [checkedTree, hr, hn]

/-- Accepting token lists retain every ordered parse and its unique matching
leaf bijection. The two domain sizes agree since the parse has exactly one
leaf per bit of the input. -/
noncomputable def choiceEquiv (d : Fin n) (hsize : d.val + 1 = m) (x : Fin m → Bool) :
    {ts : List (Token m H) // (checkedTree x d.val ts).isSome} ≃ ParseChoice H d x where
  toFun t := by
    let p := (checkedTree x d.val t.val).get t.property
    have he : checkedTree x d.val t.val = some p := (Option.some_get _).symm
    have hs := (checkedTree_eq_some_iff ..).1 he
    exact ⟨p, bijectionOfMarks hsize p x hs.1 (hs.2.1 ▸ hs.2.2)⟩
  invFun a := ⟨preorder a.1, by
    rw [(checkedTree_eq_some_iff x _ a.1).2
      ⟨agrees_of_bijection x a.1 a.2, rfl, marks_of_bijection a.1 x a.2⟩]
    rfl⟩
  left_inv t := by
    apply Subtype.ext
    exact ((checkedTree_eq_some_iff ..).1 (Option.some_get t.property).symm).2.1.symm
  right_inv a := by
    have hs := (checkedTree_eq_some_iff x _ a.1).2
      ⟨agrees_of_bijection x a.1 a.2, rfl, marks_of_bijection a.1 x a.2⟩
    have he : (checkedTree x d.val (preorder a.1)).get (by simp [hs]) = a.1 :=
      Option.some.inj ((Option.some_get _).trans hs)
    apply Sigma.ext he
    have := LeafBijection.subsingleton_of_injective a.1.leaves
      (q := fun j : Fin m => (j, x j)) (fun _ _ h => congrArg Prod.fst h)
    exact heq_of_eqRec_eq (congrArg (fun t => LeafBijection t.leaves (fun j => (j, x j))) he)
      (Subsingleton.elim _ _)

end PrimedCounter

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedCounterStack.lean
section

/-!
# Stack execution of the primed parser

At each visit the machine pops the pending frame, produces one histogram label,
and pushes zero or two frames. The left child is visited first. The executable
scan below agrees with recursive tree decoding for every continuation stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open ParseGrammar

variable {n m : ℕ} {H : Type*}

/-- One pending grammar node represented by its bounded degree index and nonterminal state. -/
abbrev Frame (n : ℕ) (H : Type*) := Fin n × H
/-- A production histogram key for either a terminal position and bit or a binary split with
its parent and child states. -/
abbrev Label (n m : ℕ) (H : Type*) := GrammarLabel (Fin m × Bool) H n

/-- Pop one frame. The emitted label identifies the counter to increment, and
the replacement frames are prepended to the remaining stack. -/
def step (x : Fin m → Bool) : Frame n H → Token m H → Option (Label n m H × List (Frame n H))
  | (⟨0, _⟩, h), .terminal j => some (.inl (h, j, x j), [])
  | (⟨k + 1, hk⟩, h), .binary b i j =>
    if hb : b < k + 1 then
      let d : Fin n := ⟨k + 1, hk⟩
      let split : Fin d.val := ⟨b, hb⟩
      some (.inr ⟨d, h, split, i, j⟩, [(leftDegree d split, i), (rightDegree d split, j)])
    else none
  | _, _ => none

/-- Execute the flat stream of node choices. Completion requires exhausting
both the input stream and the pending stack at the same visit. -/
def scan (x : Fin m → Bool) : List (Frame n H) → List (Token m H) → Option (List (Label n m H))
  | [], [] => some []
  | [], _ :: _ | _ :: _, [] => none
  | f :: stack, t :: ts => do
    let (a, children) ← step x f t
    let rest ← scan x (children ++ stack) ts
    return a :: rest

/-- The production labels of a tree in visit order. -/
def labels (d : Fin n) (h : H) (p : OrderedParse (Fin m × Bool) H d.val) : List (Label n m H) :=
  match d, p with
  | ⟨0, _⟩, .leaf v => [.inl (h, v)]
  | ⟨k + 1, hk⟩, .node b i j l r =>
    let deg : Fin n := ⟨k + 1, hk⟩
    .inr ⟨deg, h, b, i, j⟩ :: (labels (leftDegree deg b) i l ++ labels (rightDegree deg b) j r)
termination_by d.val
decreasing_by all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- The integer counter vector formed by adding one for each visit. -/
noncomputable def tally (as : List (Label n m H)) : Label n m H →₀ ℕ :=
  (as.map (fun a => Finsupp.single a 1)).sum

@[simp] theorem tally_append (as bs : List (Label n m H)) : tally (as ++ bs) = tally as + tally bs := by
  simp [tally]

theorem tally_labels (d : Fin n) (h : H) (p : OrderedParse (Fin m × Bool) H d.val) :
    tally (labels d h p) = histogram d h p := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p
      simp [labels, histogram, tally]
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [labels, histogram]
        change Finsupp.single (.inr ⟨d, h, b, i, j⟩) 1 +
          tally (labels (leftDegree d b) i l ++ labels (rightDegree d b) j r) = _
        rw [tally_append, ih _ (leftDegree_lt d b) i l, ih _ (rightDegree_lt d b) j r]
        exact (add_assoc ..).symm

/-- Unrolling one root in a continuation stack consumes exactly one encoded
tree. This also handles malformed or truncated inputs and unused trailing choices. -/
theorem scan_cons (x : Fin m → Bool) (d : Fin n) (h : H) (stack : List (Frame n H))
    (ts : List (Token m H)) :
    scan x ((d, h) :: stack) ts =
      ((readTree x d.val ts).bind fun (p, tail) =>
        (scan x stack tail).map (fun rest => labels d h p ++ rest)) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h stack ts with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases ts with
    | nil => cases k <;> simp [scan, readTree]
    | cons t more =>
      cases k with
      | zero =>
        cases t with
        | binary => simp [scan, step, readTree]
        | terminal j =>
          cases hh : scan x stack more <;> simp [scan, step, readTree, labels, hh]
      | succ k =>
        cases t with
        | terminal => simp [scan, step, readTree]
        | binary b i j =>
          by_cases hb : b < k + 1
          · let d : Fin n := ⟨k + 1, hk⟩
            let b' : Fin d.val := ⟨b, hb⟩
            have hl := ih (leftDegree d b') (leftDegree_lt d b') i
              ((rightDegree d b', j) :: stack) more
            have hr := ih (rightDegree d b') (rightDegree_lt d b') j stack
            cases hh₁ : readTree x b more with
            | none =>
              simp [leftDegree, hh₁, d, b'] at hl
              simp [scan, step, readTree, hb, hh₁, hl, leftDegree]
            | some v =>
              obtain ⟨l, rest⟩ := v
              cases hh₂ : readTree x (k - b) rest with
              | none =>
                specialize hr rest
                simp [rightDegree, d, b', hh₂] at hr
                simp [leftDegree, d, b', hh₁, hr, rightDegree] at hl
                simp [scan, step, readTree, hb, hh₁, hh₂, hl, leftDegree, rightDegree]
              | some v =>
                obtain ⟨r, tail⟩ := v
                specialize hr rest
                simp [rightDegree, d, b', hh₂] at hr
                simp [leftDegree, d, b', hh₁, hr, rightDegree] at hl
                cases ht : scan x stack tail <;>
                  simp_all [scan, step, readTree, labels, leftDegree, rightDegree, List.append_assoc]
          · simp [scan, step, readTree, hb]

/-- An empty continuation stack cannot accept trailing choices. -/
theorem scan_nil (x : Fin m → Bool) (ts : List (Token m H)) :
    scan (n := n) x [] ts = if ts = [] then some [] else none := by cases ts <;> rfl

/-- Complete traversal from the prescribed root emits exactly the labels of
the unique parse recovered from this list of choices. -/
theorem scan_root (x : Fin m → Bool) (d : Fin n) (h : H) (ts : List (Token m H)) :
    scan x [(d,h)] ts = ((readTree x d.val ts).bind fun (p, tail) =>
      if tail.isEmpty then some (labels d h p) else none) := by
  rw [scan_cons]
  cases hr : readTree x d.val ts with
  | none => rfl
  | some v =>
    obtain ⟨p, tail⟩ := v
    cases tail <;> simp [scan]

/-- Linear mark checks and the stack traversal have the same acceptance
predicate as the recursive reader; every accepted tree supplies its histogram. -/
theorem scan_marked (x : Fin m → Bool) (d : Fin n) (h : H) (ts : List (Token m H)) :
    (if (positions ts).Nodup then (scan x [(d,h)] ts).map tally else none) =
      (checkedTree x d.val ts).map (histogram d h) := by
  rw [scan_root]
  cases hr : readTree x d.val ts with
  | none => simp [checkedTree, hr]
  | some v =>
    obtain ⟨p, tail⟩ := v
    cases tail <;> by_cases hn : (positions ts).Nodup <;> simp [checkedTree, hr, hn, tally_labels]

end PrimedCounter

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortRouting.lean
section

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- The comparator partner of an array index in a layer with stride `2^j`. -/
def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

theorem partner_ne (j x : ℕ) : partner j x ≠ x := by
  intro heq
  have h := congrArg (fun y ↦ x ^^^ y) heq
  simp [partner] at h

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

private theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]

/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

/-- A high bit changes the site and leaves every within-site offset unchanged. -/
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]

/-- The partner of a lower-half index lies at the same offset in the upper half. -/
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))

/-- The reverse comparison sends the upper-half index back to its lower-half mate. -/
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]

/-- Stride exponents in phase `a` are `a-1, …, 0`. The ones requiring a whole-block
exchange are exactly those at least `h`. -/
def crossStrides (h a : ℕ) : Finset ℕ := (Finset.range a).filter (h ≤ ·)

@[simp] theorem mem_crossStrides {h a j : ℕ} : j ∈ crossStrides h a ↔ h ≤ j ∧ j < a := by
  simp [crossStrides, and_comm]

@[simp] theorem card_crossStrides (h a : ℕ) : (crossStrides h a).card = a - h := by
  have hIco : crossStrides h a = Finset.Ico h a := Finset.ext fun _ ↦ by simp
  rw [hIco, Nat.card_Ico]

/-- Summing over the phases of a `2^(h+d)` array gives the factor in equation (10.1).
Phase zero is included in the index set and has no comparator layers. -/
theorem total_crossStrides (h d : ℕ) :
    ∑ a ∈ Finset.range (h + d + 1), (crossStrides h a).card = (d + 1).choose 2 := by
  rw [Nat.add_assoc, Finset.sum_range_add]
  have hlocal : ∑ a ∈ Finset.range h, (crossStrides h a).card = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp [Nat.sub_eq_zero_of_le (Finset.mem_range.mp ha).le]
  rw [hlocal]
  simp [Finset.sum_range_id, Nat.choose_two_right]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMLayout.lean
section

/-!
# The communication fields of the RAM transcript

Lemma 10.1 of *VP and VNP differ over every field* uses two successor fields and
two fields for each cross-site sorting layer. We number the layers in phase order,
with decreasing stride within each phase. A field bit has a contiguous local
offset and either a unique matching bit at another site or a prescribed zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

/-- Number of cross-site layers for `2^d` sites. -/
def layerCount (d : ℕ) : ℕ := (d + 1).choose 2

private theorem layerCount_succ (d : ℕ) : layerCount (d + 1) = layerCount d + (d + 1) := by
  rw [layerCount, Nat.choose_succ_succ (d + 1) 1, Nat.choose_one_right, Nat.add_comm]
  rfl

/-- In phase `h + phase + 1` of an array with `2^h` positions per site,
the cross-site strides decrease from `2^(h+phase)` to `2^h`. -/
@[ext] structure Layer (d : ℕ) where
  /-- Zero-based phase of the cross-site sorting network, below the number of site-index bits. -/
  phase : ℕ
  /-- Zero-based step in a sorting phase, ranging from zero through the phase number in
  decreasing stride order. -/
  step : ℕ
  phase_lt : phase < d
  step_le : step ≤ phase
  deriving DecidableEq

variable {d : ℕ}

/-- Site-index bit flipped to find the partner at this layer, equal to the phase number minus
its step. -/
def Layer.siteBit (s : Layer d) : ℕ := s.phase - s.step

theorem Layer.siteBit_lt (s : Layer d) : s.siteBit < d :=
  lt_of_le_of_lt (Nat.sub_le _ _) s.phase_lt

/-- Translate a cross-site layer to its ordinal among all exchanges. -/
def Layer.ordinal (s : Layer d) : Fin (layerCount d) :=
  ⟨layerCount s.phase + s.step, by
    have h := Nat.choose_le_choose 2 (Nat.succ_le_succ s.phase_lt)
    change layerCount (s.phase + 1) ≤ layerCount d at h
    rw [layerCount_succ] at h
    have := s.step_le
    omega⟩

/-- Decode a layer ordinal by comparing against one triangular prefix per phase. -/
def layerAt : (d : ℕ) → Fin (layerCount d) → Layer d
  | 0, i => Fin.elim0 i
  | d + 1, i =>
    if h : i.val < layerCount d then
      let s := layerAt d ⟨i.val, h⟩
      ⟨s.phase, s.step, Nat.lt_succ_of_lt s.phase_lt, s.step_le⟩
    else
      ⟨d, i.val - layerCount d, Nat.lt_succ_self _, by
        have hbound := i.isLt
        have := layerCount_succ d
        omega⟩

private theorem ordinal_layerAt (i : Fin (layerCount d)) : (layerAt d i).ordinal = i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    apply Fin.ext
    simp only [Layer.ordinal, layerAt]
    split
    · exact congrArg Fin.val (ih _)
    · change layerCount d + (i.val - layerCount d) = i.val
      omega

private theorem Layer.ordinal_injective : Function.Injective (Layer.ordinal (d := d)) := by
  intro a b hab
  have hn := congrArg Fin.val hab
  change layerCount a.phase + a.step = layerCount b.phase + b.step at hn
  have upper (s : Layer d) : layerCount s.phase + s.step < layerCount (s.phase + 1) := by
    rw [layerCount_succ]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le s.step_le) _
  have mono : Monotone layerCount := fun _ _ h ↦ Nat.choose_le_choose 2 (Nat.succ_le_succ h)
  have hp : a.phase = b.phase := by
    rcases lt_trichotomy a.phase b.phase with h | h | h
    · have : layerCount (a.phase + 1) ≤ layerCount b.phase := mono h
      have := upper a
      omega
    · exact h
    · have : layerCount (b.phase + 1) ≤ layerCount a.phase := mono h
      have := upper b
      omega
  exact Layer.ext hp (by rw [hp] at hn; omega)

/-- Bijection between physical sorting layers and their consecutive field numbers. -/
def layerEquiv (d : ℕ) : Layer d ≃ Fin (layerCount d) where
  toFun := Layer.ordinal
  invFun := layerAt d
  left_inv s := Layer.ordinal_injective (ordinal_layerAt s.ordinal)
  right_inv := ordinal_layerAt

/-- One block in a sorting direction contains five words per padded record. -/
def blockBits (H w : ℕ) : ℕ := 4 * H * 5 * w

/-- Successor fields carry status, cost, state, and one final five-word record.
The direction is zero for send and one for receive. -/
abbrev Slot (d H w : ℕ) :=
  (Fin 2 × Fin (8 * w)) ⊕ (Layer d × (Fin 2 × Fin (blockBits H w)))

/-- Number of incident bits at one site, counting both successor fields and a send and receive
block at every cross-site sorting layer. -/
def width (d H w : ℕ) : ℕ := 2 * (8 * w) + layerCount d * (2 * blockBits H w)

/-- Equation (10.1), with `d = log₂ S`. Both endpoints reserve both successor fields. -/
theorem width_eq (d H w : ℕ) :
    width d H w = 16 * w + 40 * H * w * (d + 1).choose 2 := by
  unfold width blockBits layerCount
  ring

/-- A uniform constant in the asymptotic estimate of (10.1), with `H = 2^e`
and `S = 2^d`. The sort has `log₂ (4HS)` phases. -/
theorem width_le (d e w : ℕ) :
    width d (2 ^ e) w ≤ 56 * (2 ^ e) * w * ((4 * 2 ^ e * 2 ^ d).log2) ^ 2 := by
  have hlog : (4 * 2 ^ e * 2 ^ d).log2 = 2 + e + d := by
    rw [show 4 * 2 ^ e * 2 ^ d = 2 ^ (2 + e + d) by rw [pow_add, pow_add]; rfl]
    exact Nat.log2_two_pow
  have hcount : (d + 1).choose 2 ≤ (2 + e + d) ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  have hpos := Nat.two_pow_pos e
  have hsquare : 1 ≤ (2 + e + d) ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [width_eq, hlog]
  calc
    16 * w + 40 * 2 ^ e * w * (d + 1).choose 2 ≤
        (16 * 2 ^ e * w + 40 * 2 ^ e * w) * (2 + e + d) ^ 2 := by
      rw [Nat.add_mul]
      apply Nat.add_le_add
      · exact (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right _ hpos)).trans
          (Nat.le_mul_of_pos_right _ hsquare)
      · exact Nat.mul_le_mul_left _ hcount
    _ = _ := by ring

/-- A contiguous, invertible bit address: the two successor fields precede the
send/receive field pair for each sorting layer in chronological order. -/
def offset (d H w : ℕ) : Slot d H w ≃ Fin (width d H w) :=
  (finProdFinEquiv.sumCongr
    (((layerEquiv d).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

variable {H w : ℕ}

theorem offset_successor (dir : Fin 2) (j : Fin (8 * w)) :
    (offset d H w (.inl (dir, j))).val = 8 * w * dir.val + j.val := by
  change j.val + 8 * w * dir.val = _
  omega

theorem offset_sort (s : Layer d) (dir : Fin 2) (j : Fin (blockBits H w)) :
    (offset d H w (.inr (s, dir, j))).val =
      16 * w + s.ordinal.val * (2 * blockBits H w) + dir.val * blockBits H w + j.val := by
  change 2 * (8 * w) + (j.val + blockBits H w * dir.val + 2 * blockBits H w * s.ordinal.val) = _
  ring

/-- The common partner of all records sent by a site at this layer. -/
def Layer.partner (s : Layer d) (v : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨RAMSort.partner s.siteBit v.val, RAMSort.partner_lt v.isLt s.siteBit_lt⟩

@[simp] theorem Layer.partner_partner (s : Layer d) (v : Fin (2 ^ d)) :
    s.partner (s.partner v) = v :=
  Fin.ext (RAMSort.partner_partner _ _)

theorem Layer.partner_ne (s : Layer d) (v : Fin (2 ^ d)) : s.partner v ≠ v :=
  fun h ↦ RAMSort.partner_ne _ _ (congrArg Fin.val h)

theorem Layer.record_partner (s : Layer d) (v : Fin (2 ^ d)) {h : ℕ} (j : Fin (2 ^ h)) :
    RAMSort.partner (h + s.siteBit) (v.val * 2 ^ h + j.val) =
      (s.partner v).val * 2 ^ h + j.val := by
  simpa [Layer.partner] using RAMSort.partner_cross v.val j.isLt (Nat.le_add_right h s.siteBit)

/-- The missing successor send at the last site and receive at the first site
are represented by `none`. All other bits have one peer with opposite direction. -/
def peer (v : Fin (2 ^ d)) : Slot d H w → Option (Fin (2 ^ d) × Slot d H w)
  | .inl (dir, j) =>
    if dir = 0 then
      if h : v.val + 1 < 2 ^ d then some (⟨v.val + 1, h⟩, .inl (1, j)) else none
    else
      if h : 0 < v.val then some (⟨v.val - 1, by omega⟩, .inl (0, j)) else none
  | .inr (s, dir, j) => some (s.partner v, .inr (s, dir.rev, j))

theorem peer_send_end (v : Fin (2 ^ d)) (h : v.val + 1 = 2 ^ d) (j : Fin (8 * w)) :
    peer (H := H) v (.inl (0, j)) = none := by simp [peer, h]

theorem peer_receive_start (v : Fin (2 ^ d)) (h : v.val = 0) (j : Fin (8 * w)) :
    peer (H := H) v (.inl (1, j)) = none := by simp [peer, h]

/-- Direction of an incident bit, in both parts of the layout. -/
def direction : Slot d H w → Fin 2
  | .inl (dir, _) | .inr (_, dir, _) => dir

private theorem peer_pair {v u : Fin (2 ^ d)} {p q : Slot d H w} (hp : peer v p = some (u, q)) :
    peer u q = some (v, p) ∧ direction q = (direction p).rev := by
  rcases p with ⟨dir, j⟩ | ⟨s, dir, j⟩
  · by_cases hd : dir = 0
    · subst dir
      by_cases h : v.val + 1 < 2 ^ d
      · simp [peer, h] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨by simp [peer], rfl⟩
      · simp [peer, h] at hp
    · have hdir : dir = 1 := by
        apply Fin.ext
        have := dir.isLt
        have : dir.val ≠ 0 := fun he ↦ hd (Fin.ext he)
        omega
      subst dir
      by_cases h : 0 < v.val
      · simp [peer, h] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have he : v.val - 1 + 1 = v.val := by omega
        exact ⟨by simp [peer, he, v.isLt], rfl⟩
      · simp [peer, h] at hp
  · cases hp
    exact ⟨by simp [peer], rfl⟩

/-- Each actual connection pairs two ports and can be traced from either end. -/
theorem peer_reverse {v u : Fin (2 ^ d)} {p q : Slot d H w} (hp : peer v p = some (u, q)) :
    peer u q = some (v, p) := (peer_pair hp).1

theorem peer_direction {v u : Fin (2 ^ d)} {p q : Slot d H w}
    (hp : peer v p = some (u, q)) : direction q = (direction p).rev := (peer_pair hp).2

private theorem rev_eq_zero_iff (i : Fin 2) : i.rev = 0 ↔ i ≠ 0 := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  change 2 - (i.val + 1) = 0 ↔ i.val ≠ 0
  omega

/-- One incident bit position specified by its site and its local communication slot. -/
abbrev Endpoint (d H w : ℕ) := Fin (2 ^ d) × Slot d H w

/-- Shared assignments carry one bit per existing send. There is no independent
assignment to a clamped field or to the receiving copy of a shared bit. -/
def IsSend (x : Endpoint d H w) : Prop :=
  direction x.2 = 0 ∧ (peer x.1 x.2).isSome

instance (x : Endpoint d H w) : Decidable (IsSend x) := by
  unfold IsSend
  infer_instance

/-- A sending endpoint of an existing link, indexing the one Boolean shared with its matching
receiving endpoint. -/
abbrev SharedBit (d H w : ℕ) := {x : Endpoint d H w // IsSend x}

/-- Locate a port's bit in the array of sends. A missing endpoint is zero. -/
def source (x : Endpoint d H w) : Option (Endpoint d H w) :=
  (peer x.1 x.2).map fun y ↦ if direction x.2 = 0 then x else y

theorem source_shared {x s : Endpoint d H w} (hs : source x = some s) : IsSend s := by
  cases h : peer x.1 x.2 with
  | none => simp [source, h] at hs
  | some y =>
    by_cases hx : direction x.2 = 0
    · simp [source, h, hx] at hs
      subst s
      simp [IsSend, hx, h]
    · simp [source, h, hx] at hs
      subst s
      exact ⟨(peer_direction h).trans ((rev_eq_zero_iff _).2 hx), by simp [peer_reverse h]⟩

private theorem source_send (s : SharedBit d H w) : source s.val = some s.val := by
  have hh := s.property.2
  cases h : peer s.val.1 s.val.2 with
  | none => simp [h] at hh
  | some y => simp [source, h, s.property.1]

theorem source_peer {x y : Endpoint d H w} (h : peer x.1 x.2 = some y) :
    source x = source y := by
  have hr := peer_reverse h
  have hd := peer_direction h
  by_cases hx : direction x.2 = 0
  · have hy : direction y.2 ≠ 0 := by simpa [hd, rev_eq_zero_iff] using hx
    simp [source, h, hr, hx, hy]
  · have hy : direction y.2 = 0 := hd.trans ((rev_eq_zero_iff _).2 hx)
    simp [source, h, hr, hx, hy]

/-- Clamps and pairwise equality are exactly the constraints on incident bit values. -/
def Compatible (b : Endpoint d H w → Bool) : Prop :=
  (∀ x, peer x.1 x.2 = none → b x = false) ∧
  (∀ x y, peer x.1 x.2 = some y → b x = b y)

private def sentValue (b : SharedBit d H w → Bool) (s : Endpoint d H w) : Bool :=
  if h : IsSend s then b ⟨s, h⟩ else false

/-- Shared assignments and compatible incident assignments have equal multiplicities,
including the one-site case where both successor fields are clamped. -/
def assignmentEquiv (d H w : ℕ) :
    (SharedBit d H w → Bool) ≃ {b : Endpoint d H w → Bool // Compatible b} where
  toFun b := ⟨fun x ↦ ((source x).map (sentValue b)).getD false, by
    constructor
    · intro x hx
      simp [source, hx]
    · intro x y hxy
      exact congrArg (fun z ↦ (z.map (sentValue b)).getD false) (source_peer hxy)⟩
  invFun b := fun s ↦ b.val s.val
  left_inv b := funext fun s ↦ by simp [source_send, sentValue, s.property]
  right_inv b := by
    apply Subtype.ext
    funext x
    cases h : peer x.1 x.2 with
    | none => simp [source, h, b.property.1 x h]
    | some y =>
      by_cases hx : direction x.2 = 0
      · have hs : source x = some x := by simp [source, h, hx]
        simp [hs, sentValue, source_shared hs]
      · have hs : source x = some y := by simp [source, h, hx]
        simp [hs, sentValue, source_shared hs, b.property.2 x y h]

end RAMLayout

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSharedFields.lean
section

/-!
# Indexing shared assignments by physical sends

A shared assignment in Lemma 10.1 consists of one successor message for each
of the first `S-1` sites and one sorting send per layer and site. The final
successor send and the initial successor receive are clamped. The following
equivalences retain exactly the bits of those actual messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

instance (d : ℕ) : Fintype (Layer d) :=
  Fintype.ofEquiv (Fin (layerCount d)) (layerEquiv d).symm

instance (d H w : ℕ) : DecidableEq (SharedBit d H w) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

/-- Index of one transmitted bit, either on an internal successor wire or in a specified site’s
outgoing block for a sorting layer. -/
abbrev SendIndex (d H w : ℕ) :=
  (Fin (2 ^ d - 1) × Fin (8 * w)) ⊕ (Layer d × (Fin (2 ^ d) × Fin (blockBits H w)))

variable {d H w : ℕ}

/-- The physical source endpoint of each indexed send. -/
def sendBit : SendIndex d H w → SharedBit d H w
  | .inl (u, j) =>
    let v : Fin (2 ^ d) := ⟨u.val, by have := u.isLt; omega⟩
    ⟨(v, .inl (0, j)), rfl, by
      have hv : v.val + 1 < 2 ^ d := by have := u.isLt; dsimp [v]; omega
      simp [peer, hv]⟩
  | .inr (s, v, j) => ⟨(v, .inr (s, 0, j)), rfl, by simp [peer]⟩

private theorem existing_successor {v : Fin (2 ^ d)} {j : Fin (8 * w)}
    (h : (peer (H := H) v (.inl (0, j))).isSome) : v.val < 2 ^ d - 1 := by
  by_contra hn
  have hh : ¬ v.val + 1 < 2 ^ d := by omega
  simp [peer, hh] at h

/-- Recover the array indices of an actual sender from its endpoint. -/
def indexOfSend (x : SharedBit d H w) : SendIndex d H w :=
  match h : x.val.2 with
  | .inl (dir, j) =>
    .inl (⟨x.val.1.val, existing_successor (H := H) (j := j) (by
      have hd := x.property.1
      have hp := x.property.2
      rw [h] at hd hp
      change dir = 0 at hd
      simpa [hd] using hp)⟩, j)
  | .inr (s, _, j) => .inr (s, x.val.1, j)

/-- Bijection between successor-or-sorting array indices and their physical shared sender
endpoints. -/
def sendIndexEquiv (d H w : ℕ) : SendIndex d H w ≃ SharedBit d H w where
  toFun := sendBit
  invFun := indexOfSend
  left_inv i := by
    rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨⟨v, ⟨dir, j⟩ | ⟨s, dir, j⟩⟩, hd, _⟩ <;>
      change dir = 0 at hd <;> subst dir <;> rfl

/-- One successor vector for each internal boundary and one block vector for
each sorting exchange. Each array entry is the vector sent by the named site. -/
abbrev SendArrays (d H w : ℕ) :=
  (Fin (2 ^ d - 1) → Fin (8 * w) → Bool) ×
    (Layer d → Fin (2 ^ d) → Fin (blockBits H w) → Bool)

/-- Reindex an assignment on shared bits as the array of successor messages and the
layer-by-site array of sorting blocks. -/
def sendArraysEquiv (d H w : ℕ) : (SharedBit d H w → Bool) ≃ SendArrays d H w where
  toFun b := (fun v j ↦ b (sendBit (.inl (v, j))),
    fun s v j ↦ b (sendBit (.inr (s, v, j))))
  invFun a x :=
    match indexOfSend x with
    | .inl (v, j) => a.1 v j
    | .inr (s, v, j) => a.2 s v j
  left_inv b := by
    funext x
    obtain ⟨i, rfl⟩ := (sendIndexEquiv d H w).surjective x
    rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> rfl
  right_inv a := by
    apply Prod.ext
    · funext ⟨v, hv⟩ j
      rfl
    · rfl

/-- Reconstruct compatible incident fields from sender-indexed message arrays. -/
def incidentEquiv (d H w : ℕ) :
    SendArrays d H w ≃ {b : Endpoint d H w → Bool // Compatible b} :=
  (sendArraysEquiv d H w).symm.trans (assignmentEquiv d H w)

/-- Linear local bit address for a site's physical sender arrays. -/
def incidentBits (a : SendArrays d H w) (v : Fin (2 ^ d)) : Fin (width d H w) → Bool :=
  fun i ↦ (incidentEquiv d H w a).val (v, (offset d H w).symm i)

@[simp] theorem incidentBits_offset (a : SendArrays d H w) (v : Fin (2 ^ d)) (p : Slot d H w) :
    incidentBits a v (offset d H w p) = (incidentEquiv d H w a).val (v, p) := by
  simp [incidentBits]

theorem incident_send (a : SendArrays d H w) (i : SendIndex d H w) :
    (incidentEquiv d H w a).val (sendBit i).val =
      match i with
      | .inl (v, j) => a.1 v j
      | .inr (s, v, j) => a.2 s v j := by
  have hinv := (assignmentEquiv d H w).symm_apply_apply ((sendArraysEquiv d H w).symm a)
  have he := congrFun hinv (sendBit i)
  rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> exact he

theorem incident_receive_sort (a : SendArrays d H w) (s : Layer d) (v : Fin (2 ^ d))
    (j : Fin (blockBits H w)) :
    (incidentEquiv d H w a).val (v, .inr (s, 1, j)) = a.2 s (s.partner v) j := by
  have h : peer v (.inr (s, 1, j)) = some (sendBit (.inr (s, s.partner v, j))).val := rfl
  exact ((incidentEquiv d H w a).property.2 _ _ h).trans (incident_send a (.inr (s, s.partner v, j)))

theorem incident_receive_successor (a : SendArrays d H w) (v : Fin (2 ^ d)) (hv : 0 < v.val)
    (j : Fin (8 * w)) :
    (incidentEquiv d H w a).val (v, .inl (1, j)) =
      a.1 ⟨v.val - 1, by have := v.isLt; omega⟩ j := by
  let u : Fin (2 ^ d - 1) := ⟨v.val - 1, by have := v.isLt; omega⟩
  have h : peer (H := H) v (.inl (1, j)) = some (sendBit (.inl (u, j))).val := by
    simp [peer, hv, sendBit, u]
  exact ((incidentEquiv d H w a).property.2 _ _ h).trans (incident_send a (.inl (u, j)))

theorem incident_clamp (a : SendArrays d H w) (x : Endpoint d H w) (h : peer x.1 x.2 = none) :
    (incidentEquiv d H w a).val x = false := (incidentEquiv d H w a).property.1 x h

end RAMLayout

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMTranscript.lean
section

/-!
# Addressing internal transcript bits for the paired-group counter

Section 11 of *VP and VNP differ over every field* chooses each internal
directed-message bit at its sending endpoint. The second pass reads this
bit at either endpoint, while the two absent successor ports return zero.
The scratch location is the sender site and the sender's local input offset.
This address calculation uses only public indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open RAMLayout

variable {d H w : ℕ}

/-- Compute the designated sending endpoint, using only the slot indices. -/
def sourcePort : Endpoint d H w → Option (Endpoint d H w)
  | (v, .inl (dir, j)) =>
    if dir = 0 then
      if v.val + 1 < 2 ^ d then some (v, .inl (0, j)) else none
    else
      if 0 < v.val then some (⟨v.val - 1, by omega⟩, .inl (0, j)) else none
  | (v, .inr (l, dir, j)) =>
    some (if dir = 0 then v else l.partner v, .inr (l, 0, j))

theorem sourcePort_eq_source (x : Endpoint d H w) : sourcePort x = source x := by
  rcases x with ⟨v, ⟨dir, j⟩ | ⟨l, dir, j⟩⟩ <;> fin_cases dir
  · by_cases hv : v.val + 1 < 2 ^ d <;> simp [sourcePort, source, peer, direction, hv]
  · by_cases hv : 0 < v.val <;> simp [sourcePort, source, peer, direction, hv]
  · rfl
  · rfl

/-- The first pass chooses one bit at each actual successor or sorting send. -/
def designated : Endpoint d H w → Bool
  | (v, .inl (dir, _)) => decide (dir = 0 ∧ v.val + 1 < 2 ^ d)
  | (_, .inr (_, dir, _)) => decide (dir = 0)

theorem designated_iff (x : Endpoint d H w) : designated x = true ↔ IsSend x := by
  rcases x with ⟨v, ⟨dir, j⟩ | ⟨l, dir, j⟩⟩ <;> fin_cases dir
  · by_cases hv : v.val + 1 < 2 ^ d <;> simp [designated, IsSend, direction, peer, hv]
  · simp [designated, IsSend, direction]
  · simp [designated, IsSend, direction, peer]
  · simp [designated, IsSend, direction]

/-- The bit-choice domain of the first pass is exactly the primed transcript's
shared-bit domain. -/
def designatedEquiv (d H w : ℕ) : {x : Endpoint d H w // designated x = true} ≃ SharedBit d H w :=
  Equiv.subtypeEquivRight designated_iff

theorem sourcePort_eq_self_iff (x : Endpoint d H w) :
    sourcePort x = some x ↔ designated x = true := by
  rw [sourcePort_eq_source, designated_iff]
  refine ⟨source_shared, ?_⟩
  rintro ⟨hd, hp⟩
  cases h : peer x.1 x.2 with
  | none => simp [h] at hp
  | some y => simp [source, h, hd]

/-- Every lookup that finds a sender terminates there. -/
theorem sourcePort_idempotent {x y : Endpoint d H w} (h : sourcePort x = some y) :
    sourcePort y = some y :=
  (sourcePort_eq_self_iff y).mpr ((designated_iff y).mpr
    (source_shared ((sourcePort_eq_source x).symm.trans h)))

/-- Rectangular scratch coordinates within one of the two groups. -/
abbrev Address (d H w : ℕ) := Fin (2 ^ d) × Fin (width d H w)

/-- Identify a transcript endpoint with its site index and its local bit offset in the
rectangular scratch array. -/
def portAddress (d H w : ℕ) : Endpoint d H w ≃ Address d H w :=
  (Equiv.refl _).prodCongr (offset d H w)

/-- In the first pass only designated cells are assigned a choice bit. -/
def scratchBits (bits : SharedBit d H w → Bool) (a : Address d H w) : Bool :=
  let x := (portAddress d H w).symm a
  if h : designated x = true then bits ((designatedEquiv d H w) ⟨x, h⟩) else false

/-- In the second pass every connected port makes one scratch read.
A missing connection returns zero without reading the scratch array. -/
def readPort (bits : SharedBit d H w → Bool) (x : Endpoint d H w) : Bool :=
  ((sourcePort x).map (fun y ↦ scratchBits bits (portAddress d H w y))).getD false

theorem scratchBits_designated (bits : SharedBit d H w → Bool) (x : SharedBit d H w) :
    scratchBits bits (portAddress d H w x.val) = bits x := by
  simp [scratchBits, (designated_iff x.val).mpr x.property, designatedEquiv]
  rfl

/-- Reading a primed endpoint supplies exactly the bit obtained by identifying
its transcript ports, for every assignment of sends. -/
theorem readPort_eq_assignment (bits : SharedBit d H w → Bool) (x : Endpoint d H w) :
    readPort bits x = ((assignmentEquiv d H w) bits).val x := by
  unfold readPort
  rw [sourcePort_eq_source]
  change _ = ((source x).map _).getD false
  cases h : source x with
  | none => rfl
  | some y =>
    have hy := source_shared h
    exact (scratchBits_designated bits ⟨y, hy⟩).trans (by
      change bits ⟨y, hy⟩ = if h' : IsSend y then bits ⟨y, h'⟩ else false
      rw [dite_eq_left hy])

/-- Correctness at a linear incident-input offset. No message parser
participates in this read. -/
theorem readPort_eq_incident (bits : SharedBit d H w → Bool) (v : Fin (2 ^ d))
    (k : Fin (width d H w)) :
    readPort bits (v, (offset d H w).symm k) =
      incidentBits (sendArraysEquiv d H w bits) v k := by
  rw [readPort_eq_assignment]
  simp [incidentBits, incidentEquiv]

end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortPulse.lean
section

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

private theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega

/-- The smaller Boolean output at each opposite pair is a pulse with the
excess over half the original width. -/
theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- The larger Boolean output at each opposite pair is a pulse capped at
half the original width. -/
theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- A rising segment at cut `a` followed by a falling segment at cut `b`
forms one cyclic pulse of length `n - a + b`. -/
theorem pulse_of_segments {n a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2 * n) :
    pulse (2 * n) (2 * n - a) (n - a + b) i =
      if i < n then decide (a ≤ i) else decide (i - n < b) := by
  unfold pulse
  by_cases h : i < a
  · rw [ite_eq_left (show i < n by omega), Nat.mod_eq_of_lt (by omega), decide_eq_decide]
    omega
  · have hm : (i + (2 * n - a)) % (2 * n) = i - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm]
    split <;> rw [decide_eq_decide] <;> omega

end RAMSort

end VPVNP
end Computability
end OAI

end

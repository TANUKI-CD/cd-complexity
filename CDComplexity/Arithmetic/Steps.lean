import OpenTanuki.Complexity.StraightLine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Composing division-free arithmetic circuits

A step judgement lists available and requested values in an R-algebra.
We will use a polynomial algebra for formal computation, and other
algebras for substitutions, differentiation and quadratic descent.
The compilation theorem below counts every operation with Costs.total.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki.StraightLine Set

/-- The values T can be added to the pool S at cost at most c. Constants
are loaded by individual gates of cost zero. A chain keeps all wires. -/
inductive Steps (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A] :
    Set A → ℕ → Set A → Prop
  | read {S T : Set A} : T ⊆ S → Steps R S 0 T
  | lit {S : Set A} (a : R) : Steps R S 0 {algebraMap R A a}
  | add {S : Set A} {a b : A} : a ∈ S → b ∈ S → Steps R S 1 {a + b}
  | sub {S : Set A} {a b : A} : a ∈ S → b ∈ S → Steps R S 1 {a - b}
  | mul {S : Set A} {a b : A} : a ∈ S → b ∈ S → Steps R S 1 {a * b}
  | chain {S T U : Set A} {c d : ℕ} :
      Steps R S c T → Steps R (S ∪ T) d U → Steps R S (c+d) U
  | mono {S T : Set A} {c d : ℕ} : Steps R S c T → c ≤ d → Steps R S d T

namespace Steps
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {S T U V : Set A} {c d n m : ℕ} {x y : A} {I : Type*}

theorem use (h : x ∈ S) : Steps R S 0 {x} := .read (singleton_subset_iff.mpr h)

theorem zero : Steps R S 0 {0} := by simpa using lit (S := S) (0 : R)

theorem one : Steps R S 0 {1} := by simpa using lit (S := S) (1 : R)

theorem weaken (h : Steps R S c T) (hU : S ⊆ U) : Steps R U c T := by
  induction h generalizing U with
  | read h => exact .read (h.trans hU)
  | lit a => exact .lit a
  | add a b => exact .add (hU a) (hU b)
  | sub a b => exact .sub (hU a) (hU b)
  | mul a b => exact .mul (hU a) (hU b)
  | chain _ _ ih ig => exact (ih hU).chain (ig (union_subset_union_left _ hU))
  | mono _ e ih => exact (ih hU).mono e

theorem out (h : Steps R S c T) (hs : U ⊆ S ∪ T) : Steps R S c U :=
  h.chain (.read hs)

theorem outputs (h : Steps R S c T) (hs : U ⊆ T) : Steps R S c U :=
  h.out (hs.trans subset_union_right)

theorem keep (h : Steps R S c T) : Steps R S c (S ∪ T) := h.out Subset.rfl

theorem join (h : Steps R S c T) (g : Steps R S d U) : Steps R S (c+d) (T ∪ U) :=
  h.chain ((g.weaken subset_union_left).out (union_subset_union_left _ subset_union_right))

theorem thenDo (h : Steps R S c T) (g : Steps R T d U) : Steps R S (c+d) U :=
  h.chain (g.weaken subset_union_right)

theorem neg (hx : x ∈ S) : Steps R S 1 {-x} := by
  simpa using (zero (R := R) (S := S)).chain
    (Steps.sub (Or.inr (mem_singleton (0:A))) (Or.inl hx))

theorem smul (a : R) (hx : x ∈ S) : Steps R S 1 {a • x} := by
  simpa [Algebra.smul_def] using (lit (S := S) a).chain
    (Steps.mul (Or.inr (mem_singleton _)) (Or.inl hx))

theorem gatherOn (s : Finset I) (f : I → Set A) (h : ∀ i ∈ s, Steps R S c (f i)) :
    Steps R S (s.card * c) (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty, zero_mul, Finset.notMem_empty, iUnion_false,
      iUnion_empty]; exact .read (empty_subset _)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    refine ((ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))).join
      (h i (Finset.mem_insert_self i s))).outputs ?_
    simp only [iUnion_subset_iff, Finset.mem_insert]
    rintro j (rfl | hj)
    · exact subset_union_right
    · exact (subset_iUnion₂ (s := fun k (_ : k ∈ s) => f k) j hj).trans subset_union_left

theorem gather [Fintype I] (f : I → Set A) (h : ∀ i, Steps R S c (f i)) :
    Steps R S (Fintype.card I * c) (⋃ i, f i) := by
  simpa using gatherOn Finset.univ f (fun i _ => h i)

theorem tabulate [Fintype I] (f : I → A) (h : ∀ i, Steps R S c {f i}) :
    Steps R S (Fintype.card I * c) (range f) := by
  simpa [← range_eq_iUnion] using gather (fun i => {f i}) h

theorem sumOn (s : Finset I) (f : I → A) (h : ∀ i ∈ s, f i ∈ S) :
    Steps R S s.card {∑ i ∈ s, f i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (R := R) (S := S))
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    exact (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))).chain
      (.add (Or.inl (h i (Finset.mem_insert_self i s))) (Or.inr (mem_singleton _)))

theorem sum [Fintype I] (f : I → A) (h : ∀ i, f i ∈ S) :
    Steps R S (Fintype.card I) {∑ i, f i} := sumOn _ f (fun i _ => h i)

theorem sumOf [Fintype I] (f : I → A) (h : ∀ i, Steps R S c {f i}) :
    Steps R S (Fintype.card I * (c+1)) {∑ i, f i} := by
  rw [Nat.mul_succ]
  exact (tabulate f h).thenDo (sum _ (mem_range_self (f := f)))

private theorem append_gate (P : Program R n m) (v : Fin n → A) (ins : Instr R m) :
    range (P.run v) ∪ {ins.eval (P.run v)} ⊆ range ((P.step ins).run v) := by
  rintro a (⟨i,rfl⟩ | rfl)
  · exact ⟨i.castSucc, by simp [Program.run]⟩
  · exact ⟨Fin.last _, by simp [Program.run]⟩

/-- Compile after an arbitrary program. The new program retains even the
registers that were outside S. -/
theorem compile (h : Steps R S c T) (v : Fin n → A) (P : Program R n m)
    (hS : S ⊆ range (P.run v)) :
    ∃ m', ∃ Q : Program R n m', Q.cost Costs.total ≤ P.cost Costs.total + c ∧
      range (P.run v) ∪ T ⊆ range (Q.run v) := by
  induction h generalizing m with
  | read h => exact ⟨_, P, le_rfl, union_subset Subset.rfl (h.trans hS)⟩
  | lit a => exact ⟨_,P.step (.const a),le_refl _,append_gate P v (.const a)⟩
  | add a b =>
    obtain ⟨i,rfl⟩ := hS a
    obtain ⟨j,rfl⟩ := hS b
    exact ⟨_,_,le_refl _,append_gate P v (.add i j)⟩
  | sub a b =>
    obtain ⟨i,rfl⟩ := hS a
    obtain ⟨j,rfl⟩ := hS b
    exact ⟨_,_,le_refl _,append_gate P v (.sub i j)⟩
  | mul a b =>
    obtain ⟨i,rfl⟩ := hS a
    obtain ⟨j,rfl⟩ := hS b
    exact ⟨_,_,le_refl _,append_gate P v (.mul i j)⟩
  | mono _ e ih =>
    obtain ⟨m',Q,hQ,h⟩ := ih P hS
    exact ⟨_,Q,hQ.trans (Nat.add_le_add_left e _),h⟩
  | chain _ _ ih ig =>
    obtain ⟨m',Q,hQ,h⟩ := ih P hS
    obtain ⟨m'',Q',hQ',h'⟩ := ig Q ((union_subset_union_left _ hS).trans h)
    exact ⟨_,Q',by omega,(union_subset_union_left _ (subset_union_left.trans h)).trans h'⟩

theorem program {v : Fin n → A} (h : Steps R (range v) c T) :
    ∃ m, ∃ P : Program R n m, P.cost Costs.total ≤ c ∧ T ⊆ range (P.run v) := by
  obtain ⟨m,P,hP,h⟩ := h.compile v .input Subset.rfl
  exact ⟨m,P,by simpa [Program.cost] using hP,subset_union_right.trans h⟩

theorem toProgram {v : Fin n → A} {w : I → A} (h : Steps R (range v) c (range w)) :
    ∃ m, ∃ P : Program R n m, P.cost Costs.total ≤ c ∧ ∀ i, ∃ j, P.run v j = w i := by
  obtain ⟨m,P,hP,h⟩ := h.program
  exact ⟨m,P,hP,fun i => h (mem_range_self i)⟩

theorem computable {f : Fin m → MvPolynomial (Fin n) R}
    (h : Steps R (range MvPolynomial.X) c (range f)) : ComputableWithin Costs.total f c := by
  obtain ⟨m,P,hP,h⟩ := h.toProgram
  choose out ho using h
  exact ⟨m,P,out,ho,hP⟩

theorem instr (v : Fin m → A) (ins : Instr R m) :
    Steps R (range v) (ins.cost Costs.total) {ins.eval v} := by
  cases ins with
  | const a => exact lit a
  | add i j => exact .add (mem_range_self i) (mem_range_self j)
  | sub i j => exact .sub (mem_range_self i) (mem_range_self j)
  | smul a i => exact smul a (mem_range_self i)
  | mul i j => exact .mul (mem_range_self i) (mem_range_self j)

theorem run (v : Fin n → A) (P : Program R n m) :
    Steps R (range v) (P.cost Costs.total) (range (P.run v)) := by
  induction P with
  | input => exact .read Subset.rfl
  | step prev ins ih =>
    refine ih.thenDo ((instr (prev.run v) ins).out ?_)
    rintro _ ⟨i,rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr (by simp [Program.run])
    | cast j => exact Or.inl ⟨j, by simp [Program.run]⟩

theorem ofComputable {f : Fin m → MvPolynomial (Fin n) R}
    (h : ComputableWithin Costs.total f c) (v : Fin n → A) :
    Steps R (range v) c (range (MvPolynomial.aeval v ∘ f)) := by
  obtain ⟨_,P,out,ho,hP⟩ := h
  refine ((run v P).mono hP).outputs ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨out i,ho.run_eq v i⟩

theorem computable_iff {f : Fin m → MvPolynomial (Fin n) R} :
    ComputableWithin Costs.total f c ↔ Steps R (range MvPolynomial.X) c (range f) := by
  refine ⟨fun h => ?_, fun h => h.computable⟩
  obtain ⟨_,P,out,ho,hP⟩ := h
  refine ((run MvPolynomial.X P).mono hP).outputs ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨out i, ho i⟩

end Steps
end CDComplexity

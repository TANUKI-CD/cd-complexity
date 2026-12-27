-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.ParseIncidenceDefs
import OAI.Computability.BorderVNP.ModelExtension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import OAI.Computability.BorderVNP.CubeLabelISAPassImage
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.MvPolynomial.CommRing
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.VPVNP.LinearNormalizationDirection
import OAI.Computability.BorderVNP.CubeFirstMinimum
import OAI.Computability.BorderVNP.CubeCableChoice
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

-- OAI/Computability/BorderVNP/DecisionTests.lean
section

/-! # Prenex algebraic tests with unrestricted Boolean combinations

Each quantifier block binds one tuple over the entire coefficient field.
An atomic test evaluates a division-free circuit at a point and asks whether
the result is zero. Size counts its distinct inputs, including constants, and
its binary gates. Only the largest individual test size enters the bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open VPVNP
open scoped Classical

universe u
variable {K : Type u} [Field K] {I J : Type}

/-- List the inputs read directly by a reference, omitting internal gates. -/
def inputOf {s : ℕ} : Ref K I s → List (I ⊕ K)
  | .var i => [.inl i]
  | .const k => [.inr k]
  | .gate _ => []

/-- All input occurrences in the two operand slots of every binary gate. -/
def programInputs : {s : ℕ} → Program K I s → List (I ⊕ K)
  | _, .nil => []
  | _, .snoc p _ a b => programInputs p ++ inputOf a ++ inputOf b

/-- Binary gates plus distinct scalar and variable input nodes of an atomic test. -/
noncomputable def testSize {s : ℕ} (c : Circuit K I s) : ℕ :=
  s + (programInputs c.program ++ inputOf c.output).toFinset.card

omit [Field K] in
private theorem inputOf_subst {s : ℕ} (r : Ref K I s) (φ : Projection K I J) :
    inputOf (r.subst φ id) = (inputOf r).map (Sum.elim φ Sum.inr) := by
  cases r with
  | var i => cases hi : φ i <;> simp [Ref.subst, inputOf, hi]
  | const | gate => rfl

omit [Field K] in
private theorem programInputs_subst {s : ℕ} (p : Program K I s) (φ : Projection K I J) :
    programInputs (p.subst φ id) = (programInputs p).map (Sum.elim φ Sum.inr) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp [Program.subst, programInputs, ih, inputOf_subst]

omit [Field K] in
/-- Substituting variables or constants can only identify input nodes. -/
theorem testSize_subst_le {s : ℕ} (c : Circuit K I s) (φ : Projection K I J) :
    testSize (c.subst φ id) ≤ testSize c := by
  classical
  simp only [testSize, Circuit.subst, programInputs_subst, inputOf_subst, ← List.map_append,
    Nat.add_le_add_iff_left]
  have hmap (l : List (I ⊕ K)) :
      (l.map (Sum.elim φ Sum.inr)).toFinset = l.toFinset.image (Sum.elim φ Sum.inr) := by
    ext i
    simp
  rw [hmap]
  exact Finset.card_image_le

/-- Finite Boolean combinations of circuit zero tests. No bound is imposed on
the number of occurrences of atomic tests. -/
inductive BooleanTests (K : Type u) (I : Type) where
  | zero {s : ℕ} (c : Circuit K I s)
  | neg (a : BooleanTests K I)
  | conj (a b : BooleanTests K I)
  | disj (a b : BooleanTests K I)

/-- Truth of a Boolean combination at an assignment of its free coordinates. -/
def BooleanTests.Holds : BooleanTests K I → (I → K) → Prop
  | .zero c, x => c.eval id x = 0
  | .neg a, x => ¬ a.Holds x
  | .conj a b, x => a.Holds x ∧ b.Holds x
  | .disj a b, x => a.Holds x ∨ b.Holds x

/-- The largest individual circuit size. -/
noncomputable def BooleanTests.maxTest : BooleanTests K I → ℕ
  | .zero c => testSize c
  | .neg a => a.maxTest
  | .conj a b | .disj a b => max a.maxTest b.maxTest

/-- Substitution of the free variables inside the atomic test circuits. -/
def BooleanTests.pull (φ : Projection K I J) : BooleanTests K I → BooleanTests K J
  | .zero c => .zero (c.subst φ id)
  | .neg a => .neg (a.pull φ)
  | .conj a b => .conj (a.pull φ) (b.pull φ)
  | .disj a b => .disj (a.pull φ) (b.pull φ)

/-- The pulled-back Boolean combination describes the set-theoretic inverse image. -/
theorem BooleanTests.holds_pull (a : BooleanTests K I) (φ : Projection K I J) (x : J → K) :
    (a.pull φ).Holds x ↔ a.Holds (fun i => (φ i).elim x id) := by
  induction a with
  | zero c => simp only [pull, Holds, Circuit.eval_subst, Function.comp_id]
  | neg a ih => exact not_congr ih
  | conj a b ih ih' => exact and_congr ih ih'
  | disj a b ih ih' => exact or_congr ih ih'

omit [Field K] in
/-- A pullback cannot increase the maximum atomic cost. -/
theorem BooleanTests.maxTest_pull_le (a : BooleanTests K I) (φ : Projection K I J) :
    (a.pull φ).maxTest ≤ a.maxTest := by
  induction a with
  | zero c => exact testSize_subst_le c φ
  | neg a ih => exact ih
  | conj a b ih ih' | disj a b ih ih' => exact max_le_max ih ih'

/-- A prenex prefix followed by a finite Boolean combination of tests. -/
inductive Prenex (K : Type u) : Type → Type (max u 1) where
  | body {I : Type} (tests : BooleanTests K I) : Prenex K I
  | ex {I : Type} (a : ℕ) (next : Prenex K (I ⊕ Fin a)) : Prenex K I
  | all {I : Type} (a : ℕ) (next : Prenex K (I ⊕ Fin a)) : Prenex K I

/-- Semantics of a formula with tuple quantification over the full field. -/
def Prenex.Holds : {I : Type} → Prenex K I → (I → K) → Prop
  | _, .body a, x => a.Holds x
  | _, .ex a f, x => ∃ t : Fin a → K, f.Holds (Sum.elim x t)
  | _, .all a f, x => ∀ t : Fin a → K, f.Holds (Sum.elim x t)

/-- Number of tuple quantifiers in the prefix. -/
def Prenex.blocks : {I : Type} → Prenex K I → ℕ
  | _, .body _ => 0
  | _, .ex _ f | _, .all _ f => f.blocks + 1

/-- Total number of bound field variables. -/
def Prenex.boundVars : {I : Type} → Prenex K I → ℕ
  | _, .body _ => 0
  | _, .ex a f | _, .all a f => a + f.boundVars

/-- Maximum size of an individual atomic test in the Boolean matrix. -/
noncomputable def Prenex.maxTest : {I : Type} → Prenex K I → ℕ
  | _, .body a => a.maxTest
  | _, .ex _ f | _, .all _ f => f.maxTest

/-- Complement a formula by dualizing its quantifiers and negating the matrix. -/
def Prenex.dual : {I : Type} → Prenex K I → Prenex K I
  | _, .body a => .body (.neg a)
  | _, .ex a f => .all a f.dual
  | _, .all a f => .ex a f.dual

/-- Dualization complements the defined set. -/
theorem Prenex.holds_dual (f : Prenex K I) (x : I → K) : f.dual.Holds x ↔ ¬ f.Holds x := by
  induction f with
  | body a => rfl
  | ex a f ih => simp only [dual, Holds, ih, not_exists]
  | all a f ih => simp only [dual, Holds, ih, not_forall]

omit [Field K] in
/-- The three resources monitored in Section 15 are preserved by negation. -/
theorem Prenex.resources_dual (f : Prenex K I) :
    f.dual.blocks = f.blocks ∧ f.dual.boundVars = f.boundVars ∧ f.dual.maxTest = f.maxTest := by
  induction f with
  | body => exact ⟨rfl, rfl, rfl⟩
  | ex a f ih | all a f ih => simp [dual, blocks, boundVars, maxTest, ih.1, ih.2.1, ih.2.2]

/-- Pull back only the free coordinates, preserving each tuple of quantified variables. -/
def Prenex.pull : {I J : Type} → Prenex K I → Projection K I J → Prenex K J
  | _, _, .body a, φ => .body (a.pull φ)
  | _, _, .ex a f, φ => .ex a (f.pull φ.withWitness)
  | _, _, .all a f, φ => .all a (f.pull φ.withWitness)

omit [Field K] in
private theorem assignment_withWitness {a : ℕ} (φ : Projection K I J) (x : J → K) (t : Fin a → K) :
    (fun i => (φ.withWitness i).elim (Sum.elim x t) id) =
      Sum.elim (fun i => (φ i).elim x id) t := by
  funext i
  rcases i with i | j
  · cases h : φ i <;> simp [Projection.withWitness, h]
  · rfl

/-- Prenex formulas commute with arbitrary variable-or-scalar pullbacks. -/
theorem Prenex.holds_pull (f : Prenex K I) (φ : Projection K I J) (x : J → K) :
    (f.pull φ).Holds x ↔ f.Holds (fun i => (φ i).elim x id) := by
  induction f generalizing J with
  | body a => exact a.holds_pull φ x
  | ex a f ih => simp only [pull, Holds, ih, assignment_withWitness]
  | all a f ih => simp only [pull, Holds, ih, assignment_withWitness]

omit [Field K] in
/-- Pullback retains the prefix and its variable count and cannot increase atomic cost. -/
theorem Prenex.resources_pull (f : Prenex K I) (φ : Projection K I J) :
    (f.pull φ).blocks = f.blocks ∧ (f.pull φ).boundVars = f.boundVars ∧
      (f.pull φ).maxTest ≤ f.maxTest := by
  induction f generalizing J with
  | body a => exact ⟨rfl, rfl, a.maxTest_pull_le φ⟩
  | ex a f ih | all a f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih φ.withWitness
    simp only [pull, blocks, boundVars, maxTest, h₁, h₂, h₃, and_self]

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DecisionRecipe.lean
section

/-! # The affine recipes of Section 15

A recipe starts from affine space, takes products, chooses irreducible
components of cuts by equations, and takes closures of rational images.
Circuit systems share gates across their outputs. All geometric operations
are on affine points with the Zariski image closure.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open VPVNP MvPolynomial
open scoped Classical

universe u
variable {K : Type u} [Field K] {I J : Type}

/-- A family of polynomial outputs computed by one shared straight-line program. -/
structure System (K : Type u) (I O : Type) where
  /-- Number of binary gates. -/
  gates : ℕ
  /-- The program shared by every equation or map coordinate. -/
  program : Program K I gates
  /-- The reference read by each output. -/
  output : O → Ref K I gates

/-- Evaluate all outputs of a circuit system at a point. -/
def System.values {O : Type} (s : System K I O) (x : I → K) (j : O) : K :=
  (Circuit.mk s.program (s.output j)).eval id x

/-- Charge binary gates once, distinct inputs once, and each requested output. -/
noncomputable def System.size {O : Type} [Fintype O] (s : System K I O) : ℕ :=
  s.gates + ((programInputs s.program).toFinset ∪
    Finset.univ.biUnion (fun j => (inputOf (s.output j)).toFinset)).card + Fintype.card O

/-- A polynomial vanishes at every point of a set. -/
def VanishesOn (V : Set (I → K)) (p : MvPolynomial I K) : Prop := ∀ x ∈ V, eval x p = 0

/-- Affine irreducibility, using primality of the vanishing ideal. -/
def Irreducible (V : Set (I → K)) : Prop :=
  V.Nonempty ∧ ∀ p q : MvPolynomial I K, VanishesOn V (p * q) → VanishesOn V p ∨ VanishesOn V q

/-- The polynomial definition agrees with primality of the actual vanishing ideal. -/
theorem irreducible_iff_prime (V : Set (I → K)) :
    Irreducible V ↔ (vanishingIdeal K V).IsPrime := by
  constructor
  · rintro ⟨⟨x, hx⟩, hp⟩
    refine ⟨?_, fun {p q} => hp p q⟩
    intro h
    have h1 : (1 : MvPolynomial I K) ∈ vanishingIdeal K V := h ▸ Submodule.mem_top
    exact one_ne_zero (by simpa using h1 x hx : (1 : K) = 0)
  · intro h
    refine ⟨?_, fun _ _ => h.mem_or_mem⟩
    by_contra! he
    rw [he, vanishingIdeal_empty] at h
    exact h.ne_top rfl

/-- Components are maximal nonempty irreducible closed subsets of the given cut. -/
def IsComponent (C V : Set (I → K)) : Prop :=
  C ⊆ V ∧ imageClosure C = C ∧ Irreducible C ∧
    ∀ D, D ⊆ V → imageClosure D = D → Irreducible D → C ⊆ D → D ⊆ C

/-- A polynomial numerator and denominator for every output, sharing one circuit. -/
abbrev RationalSystem (K : Type u) (I J : Type) := System K I (J ⊕ J)

/-- Common regular domain of a rational map. -/
def rationalDomain (f : RationalSystem K I J) : Set (I → K) :=
  {x | ∀ j, f.values x (.inr j) ≠ 0}

/-- Affine output coordinates on the regular domain. -/
def rationalValue (f : RationalSystem K I J) (x : I → K) (j : J) : K :=
  f.values x (.inl j) / f.values x (.inr j)

/-- A recipe with its precise affine output set and charged construction-tree size.
Free choice of a component appears only at an equation-cut node. -/
inductive Recipe (K : Type u) [Field K] : (I : Type) → Set (I → K) → ℕ → Prop
  | affine (I : Type) [Fintype I] : Recipe K I Set.univ (1 + Fintype.card I)
  | product {I J : Type} [Fintype I] [Fintype J] {V : Set (I → K)} {W : Set (J → K)} {v w : ℕ}
      (left : Recipe K I V v) (right : Recipe K J W w) :
      Recipe K (I ⊕ J) {z | z ∘ Sum.inl ∈ V ∧ z ∘ Sum.inr ∈ W}
        (v + w + 1 + Fintype.card (I ⊕ J))
  | cut {I O : Type} [Fintype I] [Fintype O] {V C : Set (I → K)} {v : ℕ}
      (parent : Recipe K I V v) (eqns : System K I O)
      (component : IsComponent C (V ∩ {x | ∀ j, eqns.values x j = 0})) :
      Recipe K I C (v + 1 + Fintype.card I + eqns.size)
  | image {I J : Type} [Fintype J] {V : Set (I → K)} {v : ℕ}
      (parent : Recipe K I V v) (f : RationalSystem K I J)
      (regular : (V ∩ rationalDomain f).Nonempty) :
      Recipe K J (imageClosure (rationalValue f '' (V ∩ rationalDomain f)))
        (v + 1 + Fintype.card J + f.size)

/-- Each output coordinate of a polynomial map is a formal polynomial in the input coordinates. -/
def polynomialImage (f : J → MvPolynomial I K) : Set (J → K) :=
  Set.range (fun (x : I → K) j => eval x (f j))

/-- Polynomially parametrized sets over an infinite field have irreducible image closure. -/
theorem irreducible_polynomialImage [Infinite K] (f : J → MvPolynomial I K) :
    Irreducible (imageClosure (polynomialImage f)) := by
  have pull (p : MvPolynomial J K) (x : I → K) :
      eval x (eval₂Hom C f p) = eval (fun j => eval x (f j)) p := by
    change eval x (eval₂ C f p) = _
    rw [eval_eval₂, show (eval x).comp C = RingHom.id K by ext; simp, eval₂_id]
  refine ⟨⟨_, subset_imageClosure _ ⟨(fun _ : I => (0 : K)), rfl⟩⟩, ?_⟩
  intro p q hpq
  have hz : eval₂Hom C f (p * q) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [pull, map_zero]
    exact hpq _ (subset_imageClosure _ ⟨x, rfl⟩)
  rw [map_mul, mul_eq_zero] at hz
  have lift (r : MvPolynomial J K) (hr : eval₂Hom C f r = 0) :
      VanishesOn (imageClosure (polynomialImage f)) r := by
    intro y hy
    apply hy
    rintro _ ⟨x, rfl⟩
    rw [← pull, hr, map_zero]
  exact hz.imp (lift p) (lift q)

/-- The product criterion forces an irreducible set into a single member of
any finite closed cover. No bound on the cardinality of the cover is needed. -/
theorem subset_member_of_finite_closed_cover {V : Set (I → K)} (hirr : Irreducible V)
    (cover : Finset (Set (I → K))) (hclosed : ∀ W ∈ cover, imageClosure W = W)
    (hcover : V ⊆ ⋃₀ (cover : Set (Set (I → K)))) :
    ∃ W ∈ cover, V ⊆ W := by
  classical
  by_contra! hn
  have sep (W : Set (I → K)) (hW : W ∈ cover) :
      ∃ p : MvPolynomial I K, VanishesOn W p ∧ ¬ VanishesOn V p := by
    obtain ⟨x, hx, hxW⟩ := Set.not_subset.mp (hn W hW)
    rw [← hclosed W hW] at hxW
    change ¬ ∀ q : MvPolynomial I K, VanishesOn W q → eval x q = 0 at hxW
    push Not at hxW
    obtain ⟨p, hp, hx'⟩ := hxW
    exact ⟨p, hp, fun h => hx' (h _ hx)⟩
  choose p hp hbad using sep
  let factors (w : cover) := p w.val w.property
  have allzero : VanishesOn V (∏ w : cover, factors w) := by
    intro x hx
    obtain ⟨W, hW, hxW⟩ := hcover hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨W, hW⟩ : cover)) (hp W hW x hxW)
  have prime := (irreducible_iff_prime V).mp hirr
  change (∏ w : cover, factors w) ∈ vanishingIdeal K V at allzero
  obtain ⟨w, _, hw⟩ := prime.prod_mem_iff.mp allzero
  exact hbad w.val w.property hw

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DecisionComponents.lean
section

/-! # Finite component decomposition in affine recipe coordinates

Minimal primes describe the irreducible components of the zero set over
an algebraically closed field. Their finite number need not be charged in
the largest individual recipe size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision
open MvPolynomial

variable {K : Type*} [Field K] {I : Type}

/-- Every zero locus is already closed under the affine image closure. -/
theorem imageClosure_zeroLocus (J : Ideal (MvPolynomial I K)) :
    imageClosure (zeroLocus K J) = zeroLocus K J :=
  Set.Subset.antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus J)) (subset_imageClosure _)

/-- The zero set of a minimal prime is a maximal irreducible closed piece. -/
theorem component_of_minimalPrime [IsAlgClosed K] [Finite I] {J P : Ideal (MvPolynomial I K)}
    (h : P ∈ J.minimalPrimes) : IsComponent (zeroLocus K P) (zeroLocus K J) := by
  have : P.IsPrime := h.isPrime
  refine ⟨zeroLocus_anti_mono h.le, imageClosure_zeroLocus _, ?_, ?_⟩
  · rw [irreducible_iff_prime, IsPrime.vanishingIdeal_zeroLocus]
    exact h.isPrime
  · intro D hDJ _ hirr hPD
    have prime := (irreducible_iff_prime D).mp hirr
    have below := vanishingIdeal_anti_mono (k := K) hPD
    rw [IsPrime.vanishingIdeal_zeroLocus] at below
    apply le_zeroLocus_iff_le_vanishingIdeal.mpr
    exact h.2 ⟨prime, le_zeroLocus_iff_le_vanishingIdeal.mp hDJ⟩ below

/-- At every point of the zero set, choose a minimal prime beneath the prime
ideal of the point. The resulting pieces form a finite cover. -/
theorem zeroLocus_eq_union_components [IsAlgClosed K] [Finite I] (J : Ideal (MvPolynomial I K)) :
    ∃ c : Finset (Set (I → K)), zeroLocus K J = ⋃₀ (c : Set (Set (I → K))) ∧
      ∀ V ∈ c, IsComponent V (zeroLocus K J) := by
  classical
  let P := (J.finite_minimalPrimes_of_isNoetherianRing _).toFinset
  let c := P.image (zeroLocus K)
  have hcomp {V} (h : V ∈ c) : IsComponent V (zeroLocus K J) := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact component_of_minimalPrime (by simpa [P] using hp)
  refine ⟨c, Set.Subset.antisymm ?_ ?_, fun V h => hcomp h⟩
  · intro x hx
    let m := vanishingIdeal K ({x} : Set (I → K))
    have : m.IsPrime := inferInstanceAs (vanishingIdeal K ({x} : Set (I → K))).IsPrime
    have hJm : J ≤ m := fun p hp y hy => (Set.mem_singleton_iff.mp hy).symm ▸ hx p hp
    obtain ⟨p, hp, hm⟩ := Ideal.exists_minimalPrimes_le hJm
    exact ⟨zeroLocus K p, Finset.mem_image_of_mem _ (by simpa [P] using hp),
      fun r hr => hm hr _ (Set.mem_singleton x)⟩
  · rintro x ⟨V, hV, hx⟩
    exact (hcomp hV).1 hx

/-- Every affine closed set is a finite union of its irreducible components. -/
theorem closed_eq_union_components [IsAlgClosed K] [Finite I] {S : Set (I → K)}
    (h : imageClosure S = S) : ∃ c : Finset (Set (I → K)), S = ⋃₀ (c : Set (Set (I → K))) ∧
      ∀ V ∈ c, IsComponent V S := by
  rw [← h, imageClosure_eq_zeroLocus]
  exact zeroLocus_eq_union_components _

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeneratorSliceComponents.lean
section

/-! # Separating a component before an affine slice

A polynomial can vanish on all the other components while remaining nonzero
somewhere on the chosen component. On its principal open, a finite slice of
that component isolates points of the full sliced variety.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial Decision Set

variable {E : Type*} [Field E] {I : Type}

/-- The affine Zariski topology in which the component separator is a principal open. -/
noncomputable local instance pointTopologyComponents : TopologicalSpace (I → E) := affineTopology I E

private theorem equation_off_closed {B : Set (I → E)} {x : I → E}
    (hB : IsClosed B) (hx : x ∉ B) :
    ∃ p : MvPolynomial I E, eval x p ≠ 0 ∧ VanishesOn B p := by
  rw [← hB.closure_eq, affine_closure] at hx
  change ¬ ∀ p : MvPolynomial I E, VanishesOn B p → eval x p = 0 at hx
  push Not at hx
  obtain ⟨p, hp, hx⟩ := hx
  exact ⟨p, hx, hp⟩

/-- A single polynomial selects the chosen irreducible component on a
nonempty principal open, regardless of the number of other components. -/
theorem component_separator [IsAlgClosed E] [Finite I] {A V : Set (I → E)}
    (closed : imageClosure V = V) (component : IsComponent A V) :
    ∃ f : MvPolynomial I E, (∃ x ∈ A, eval x f ≠ 0) ∧
      ∀ y ∈ V, eval y f ≠ 0 → y ∈ A := by
  classical
  obtain ⟨parts, cover, hp⟩ := closed_eq_union_components closed
  let others := parts.erase A
  let B := ⋃₀ (others : Set (Set (I → E)))
  have hclosed (W) (hW : W ∈ others) : imageClosure W = W :=
    (hp W (Finset.mem_of_mem_erase hW)).2.1
  have hc : IsClosed B := others.finite_toSet.isClosed_sUnion fun W hW =>
    closure_eq_iff_isClosed.mp ((affine_closure W).trans (hclosed W hW))
  have h : ¬ A ⊆ B := by
    intro hsub
    obtain ⟨W, hW, hAW⟩ := subset_member_of_finite_closed_cover component.2.2.1 others hclosed hsub
    have hcomp := hp W (Finset.mem_of_mem_erase hW)
    have hWA := component.2.2.2 W hcomp.1 hcomp.2.1 hcomp.2.2.1 hAW
    exact (Finset.mem_erase.mp hW).1 (Subset.antisymm hWA hAW)
  obtain ⟨x, hx, hxB⟩ := not_subset.mp h
  obtain ⟨f, hxf, hf⟩ := equation_off_closed hc hxB
  refine ⟨f, ⟨x, hx, hxf⟩, fun y hy hn => ?_⟩
  rw [cover] at hy
  obtain ⟨W, hW, hyW⟩ := hy
  by_contra hny
  have hWA : W ≠ A := fun e => hny (e ▸ hyW)
  exact hn (hf y ⟨W, Finset.mem_erase.mpr ⟨hWA, hW⟩, hyW⟩)

/-- Every rational point is Zariski closed in the affine topology. -/
theorem affine_singleton_closed (x : I → E) : IsClosed ({x} : Set (I → E)) := by
  rw [← closure_subset_iff_isClosed, affine_closure]
  intro y hy
  apply mem_singleton_iff.mpr
  funext i
  have h := hy (X i - MvPolynomial.C (x i)) (by simp)
  simpa [sub_eq_zero] using h

/-- If a component has finite intersection with a slice, each point of that
intersection lying off the other components is isolated by a principal open
in the full slice. The slice can be specified by any set of equations. -/
theorem isolate_slice_point {A V T : Set (I → E)} {x : I → E} {f : MvPolynomial I E}
    (sep : ∀ y ∈ V, eval y f ≠ 0 → y ∈ A)
    (finiteSlice : (A ∩ T).Finite) (hf : eval x f ≠ 0) :
    ∃ g : MvPolynomial I E, eval x g ≠ 0 ∧
      ∀ y ∈ V ∩ T, eval y g ≠ 0 → y = x := by
  classical
  let B := (A ∩ T) \ {x}
  have hb : B.Finite := finiteSlice.subset sdiff_subset
  have hc : IsClosed B := by
    let : T1Space (I → E) := ⟨affine_singleton_closed⟩
    exact hb.isClosed
  obtain ⟨p, hpx, hp⟩ := equation_off_closed hc (show x ∉ B by simp [B])
  refine ⟨f * p, by simpa using mul_ne_zero hf hpx, fun y hy hn => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hn
  by_contra hne
  exact hn.2 (hp y ⟨⟨sep y hy.1 hn.1, hy.2⟩, hne⟩)

/-- A principal open isolating a point in a set makes that point a
maximal irreducible closed subset of the set. -/
theorem singleton_component_of_isolating_polynomial {V : Set (I → E)}
    {x : I → E} {g : MvPolynomial I E} (hx : x ∈ V) (hg : eval x g ≠ 0)
    (isolates : ∀ y ∈ V, eval y g ≠ 0 → y = x) : IsComponent {x} V := by
  have closed := (affine_closure ({x} : Set (I → E))).symm.trans (affine_singleton_closed x).closure_eq
  refine ⟨singleton_subset_iff.mpr hx, closed, (irreducible_iff_prime _).mpr inferInstance, ?_⟩
  intro D hDV _ hirr hxD y hy
  rw [← closed]
  intro p hp
  have prod : VanishesOn D (g * p) := by
    intro z hz
    rw [map_mul]
    by_cases h : eval z g = 0
    · rw [h, zero_mul]
    · rw [isolates z (hDV hz) h, hp x rfl, mul_zero]
  have hnp : ¬ VanishesOn D g := fun h => hg (h x (singleton_subset_iff.mp hxD))
  exact ((hirr.2 g p prod).resolve_left hnp) y hy

/-- An isolated affine point of a zero locus gives a minimal prime above the
actual defining ideal, including when the equations generate a nonradical ideal. -/
theorem point_minimalPrime_of_isolating_polynomial [IsAlgClosed E] [Finite I]
    {J : Ideal (MvPolynomial I E)} {x : I → E} {g : MvPolynomial I E}
    (hx : x ∈ zeroLocus E J) (hg : eval x g ≠ 0)
    (isolates : ∀ y ∈ zeroLocus E J, eval y g ≠ 0 → y = x) :
    vanishingIdeal E {x} ∈ J.minimalPrimes := by
  refine ⟨⟨inferInstance, le_zeroLocus_iff_le_vanishingIdeal.mp (singleton_subset_iff.mpr hx)⟩, ?_⟩
  intro Q hQ hQx
  have : Q.IsPrime := hQ.1
  have hxQ : x ∈ zeroLocus E Q := singleton_subset_iff.mp (le_zeroLocus_iff_le_vanishingIdeal.mpr hQx)
  intro p hp
  have prod : g * p ∈ vanishingIdeal E (zeroLocus E Q) := by
    intro y hy
    rw [aeval_eq_eval, map_mul]
    by_cases h : eval y g = 0
    · rw [h, zero_mul]
    · rw [isolates y (zeroLocus_anti_mono hQ.2 hy) h, show eval x p = 0 from hp x rfl, mul_zero]
  rw [IsPrime.vanishingIdeal_zeroLocus] at prod
  exact (Ideal.IsPrime.mem_or_mem inferInstance prod).resolve_left fun h => hg (hxQ g h)

end Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchNonsingularFiber.lean
section

/-! # Finiteness of the nonsingular locus of a square fiber

The finite-difference matrix gives an explicit polynomial isolating each
simple zero. Its determinant specializes to the Jacobian there. Thus each
simple zero contributes a different minimal prime, even if the cleared
equations have positive-dimensional components elsewhere.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

private theorem finite_difference {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι F) (x : ι → F) :
    ∃ D : ι → MvPolynomial ι F, (∀ y, eval y p - eval x p =
        ∑ j, eval y (D j) * (y j - x j)) ∧ ∀ j, eval x (D j) = eval x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨D, hD, hd⟩ := hp
    obtain ⟨B, hB, hb⟩ := hq
    refine ⟨D+B, fun y => ?_, fun j => by simp [hd, hb]⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hD, ← hB]
    abel
  | mul_X p i hp =>
    obtain ⟨D, hD, hd⟩ := hp
    refine ⟨fun j => D j * X i + if j = i then C (eval x p) else 0, fun y => ?_, fun j => ?_⟩
    · have hterm (j : ι) :
          eval y (D j * X i + if j = i then C (eval x p) else 0) * (y j - x j) =
          (eval y (D j) * (y j - x j)) * y i +
            (if j = i then eval x p * (y j - x j) else 0) := by
        by_cases hj : j = i <;> simp [hj] <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hD]
      simp
      ring
    · by_cases hj : j = i
      · subst j
        simp [hd, add_comm, mul_comm]
      · simp [hj, hd, mul_comm]

/-- The finite-difference determinant gives a principal open containing exactly the
selected nonsingular root of a square system. -/
theorem nonsingular_root_isolated {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial ι F) (x : ι → F) (hx : ∀ i, eval x (g i) = 0)
    (hJ : (Matrix.of fun i j => eval x (pderiv j (g i))).det ≠ 0) :
    ∃ P : MvPolynomial ι F, eval x P ≠ 0 ∧
      ∀ y : ι → F, (∀ i, eval y (g i) = 0) → eval y P ≠ 0 → y = x := by
  choose D hD hd using fun i => finite_difference (g i) x
  let M := Matrix.of D
  refine ⟨M.det, ?_, fun y hy hP => ?_⟩
  · rwa [(eval x).map_det, show (eval x).mapMatrix M =
        Matrix.of (fun i j => eval x (pderiv j (g i))) by ext i j; exact hd i j]
  rw [(eval y).map_det] at hP
  have hv : (M.map (eval y)) *ᵥ (y - x) = 0 := by
    funext i
    change (∑ j, eval y (D i j) * (y j - x j)) = 0
    rw [← hD i y, hy, hx, sub_zero]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hP hv)

/-- Over an algebraically closed field the simple zeros of a square system form a finite
set, regardless of the dimension of the locus where the Jacobian vanishes. -/
theorem finite_nonsingular_roots {F : Type*} [Field F] [IsAlgClosed F] {h : ℕ}
    (g : Fin h → MvPolynomial (Fin h) F) :
    {x : Fin h → F | (∀ i, eval x (g i) = 0) ∧
      (Matrix.of fun i j => eval x (pderiv j (g i))).det ≠ 0}.Finite := by
  classical
  let J := Ideal.span (Set.range g)
  have hzero (x : Fin h → F) : x ∈ zeroLocus F J ↔ ∀ i, eval x (g i) = 0 := by
    simp [J, zeroLocus_span, aeval_eq_eval]
  apply Set.Finite.of_injOn (f := fun x : Fin h → F => vanishingIdeal F {x})
    (t := J.minimalPrimes) ?_ ?_ (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J)
  · intro x hx
    obtain ⟨P, hp, hi⟩ := nonsingular_root_isolated g x hx.1 hx.2
    exact Generator.point_minimalPrime_of_isolating_polynomial ((hzero _).2 hx.1) hp
      (fun y hy => hi y ((hzero _).1 hy))
  · intro x _ y _ hxy
    funext j
    have hx : X j - C (x j) ∈ vanishingIdeal F {x} := by
      rw [mem_vanishingIdeal_singleton_iff]; simp
    have hy : X j - C (x j) ∈ vanishingIdeal F {y} := by
      change vanishingIdeal F {x} = vanishingIdeal F {y} at hxy
      rwa [← hxy]
    simpa [mem_vanishingIdeal_singleton_iff, sub_eq_zero, eq_comm] using hy

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingClosure.lean
section

/-!
# Simultaneous border approximations in a crossing

In §4.4 each first side has its own set of attainable splits. Fixing all other
tables specializes a polynomial equation to a polynomial in one side. Successively
using the closures for these independent inputs therefore gives a point in the
closure of the joint attainable sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial
open scoped BigOperators

variable {I K : Type*} {κ : I → Type*} [Field K]

/-- A product of independently attainable table sets, with all entries regarded as one
affine coordinate vector. -/
def jointTables (S : ∀ i, Set (κ i → K)) : Set ((i : I) × κ i → K) :=
  {a | ∀ i, (fun j => a ⟨i, j⟩) ∈ S i}

/-- Specializing all but one table preserves polynomiality in the remaining entries. -/
private theorem polynomial_slice [DecidableEq I] (q : MvPolynomial ((i : I) × κ i) K)
    (y : ∀ i, κ i → K) (i : I) :
    ∃ r : MvPolynomial (κ i) K, ∀ z : κ i → K,
      eval z r = eval (Sigma.uncurry (Function.update y i z)) q := by
  let block : ∀ j, κ j → MvPolynomial (κ i) K :=
    Function.update (fun j k => C (y j k)) i X
  refine ⟨eval₂ C (Sigma.uncurry block) q, fun z => ?_⟩
  rw [← eval_assoc]
  apply congrArg (fun v => eval v q)
  funext ⟨j, k⟩
  by_cases hj : j = i
  · subst j
    simp [block, Sigma.uncurry]
  · simp [block, Sigma.uncurry, hj]

variable [Fintype I]

/-- For a finite collection of independent inputs, closing each set of tables separately
gives exactly the Zariski closure of the jointly attainable table vectors. -/
theorem imageClosure_jointTables (S : ∀ i, Set (κ i → K)) :
    imageClosure (jointTables S) = jointTables (fun i => imageClosure (S i)) := by
  classical
  ext a
  constructor
  · intro ha i
    have h := imageClosure_polynomial ha (fun k : κ i => X (R := K) ⟨i, k⟩)
    simp only [eval_X] at h
    apply imageClosure_mono _ h
    rintro _ ⟨y, hy, rfl⟩
    exact hy i
  · intro ha q hq
    have aux (s : Finset I) (y : ∀ i, κ i → K) (hc : ∀ i ∈ s, y i ∈ imageClosure (S i))
        (he : ∀ i ∉ s, y i ∈ S i) : eval (Sigma.uncurry y) q = 0 := by
      induction s using Finset.induction_on generalizing y with
      | empty => exact hq _ (fun i => he i (Finset.notMem_empty i))
      | @insert i s hi ih =>
        obtain ⟨r, hr⟩ := polynomial_slice q y i
        have hzero := hc i (Finset.mem_insert_self ..) r (fun z hz => by
          rw [hr]
          apply ih
          · intro j hj
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            simpa only [Function.update_of_ne hji] using hc j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j
              simpa only [Function.update_self] using hz
            · simpa only [Function.update_of_ne hji] using he j (by simp [hji, hj]))
        simpa only [hr, Function.update_eq_self] using hzero
    exact aux Finset.univ (fun i j => a ⟨i, j⟩) (fun i _ => ha i) (by simp)

/-- A polynomial contraction of independently approximated sides lies in the closure of
the contractions obtained by choosing actual parameters on every side. -/
theorem imageClosure_joint_contraction {O : Type*} {P : I → Type*}
    (side : ∀ i, P i → κ i → K) (a : ∀ i, κ i → K)
    (ha : ∀ i, a i ∈ imageClosure (Set.range (side i)))
    (Q : O → MvPolynomial ((i : I) × κ i) K) :
    (fun o => eval (Sigma.uncurry a) (Q o)) ∈ imageClosure
      (Set.range fun p : ∀ i, P i => fun o => eval (Sigma.uncurry fun i => side i (p i)) (Q o)) := by
  have h : Sigma.uncurry a ∈ imageClosure (jointTables (fun i => Set.range (side i))) := by
    rw [imageClosure_jointTables]
    exact ha
  apply imageClosure_mono _ (imageClosure_polynomial h Q)
  rintro _ ⟨y, hy, rfl⟩
  choose p hp using hy
  refine ⟨p, ?_⟩
  have he : (Sigma.uncurry fun i => side i (p i)) = y := by
    funext ⟨i, j⟩
    exact congrFun (hp i) j
  exact congrArg (fun z o => eval z (Q o)) he

/-- Contract each approximated first-side table against a fixed opposite-side table and sum
over orientations. This is the linear contraction used in the last paragraph of §4.4. -/
theorem imageClosure_sum_contractions {O : Type*} {P : I → Type*} [∀ i, Fintype (κ i)]
    (side : ∀ i, P i → κ i → K) (a : ∀ i, κ i → K)
    (ha : ∀ i, a i ∈ imageClosure (Set.range (side i)))
    (weights : ∀ i, O → κ i → K) :
    (fun o => ∑ i, ∑ j, weights i o j * a i j) ∈ imageClosure
      (Set.range fun p : ∀ i, P i => fun o => ∑ i, ∑ j, weights i o j * side i (p i) j) := by
  let Q (o : O) : MvPolynomial ((i : I) × κ i) K :=
    ∑ i, ∑ j, C (weights i o j) * X ⟨i, j⟩
  have eqv (v : ∀ i, κ i → K) (o : O) :
      eval (Sigma.uncurry v) (Q o) = ∑ i, ∑ j, weights i o j * v i j := by
    simp only [Q, map_sum, map_mul, eval_C, eval_X, Sigma.uncurry]
  simpa only [eqv] using imageClosure_joint_contraction side a ha Q

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelSpecializationMap.lean
section

/-!
# Linear operations on degree components

A fixed linear operation on formal polynomials induces a polynomial map on the coefficient
space of forms of a given degree. This lets us pass from a construction on actual circuits
to a statement on their image closures, in the order required in §2.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {K σ τ : Type*} [Field K] [Finite σ]

/-- Expand the exact homogeneous component in the basis of degree-`d` monomials. -/
theorem homogeneousComponent_eq_sum_basis (d : ℕ) (p : MvPolynomial σ K) :
    let _ := Fintype.ofFinite (DegreeMonomial σ d)
    homogeneousComponent d p =
      ∑ i : DegreeMonomial σ d, coeffVector d p i • monomial i.val (1 : K) := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  ext m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases hm : m.degree = d
  · simp only [hm, ite_true]
    symm
    trans (coeffVector d p (⟨m, hm⟩ : DegreeMonomial σ d) • monomial m (1 : K)).coeff m
    · apply Finset.sum_eq_single (⟨m, hm⟩ : DegreeMonomial σ d)
      · intro i _ h
        have hi : i.val ≠ m := fun e => h (Subtype.ext e)
        simp [smul_monomial, coeff_monomial, hi]
      · exact fun h => (h (@Finset.mem_univ (DegreeMonomial σ d) (Fintype.ofFinite _) ⟨m, hm⟩)).elim
    · simp [coeffVector, smul_monomial, coeff_monomial]
  · simp only [hm, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.val ≠ m := fun e => hm (e ▸ i.property)
    simp [smul_monomial, coeff_monomial, hi]

/-- Polynomial giving a target coefficient after a fixed linear operation on homogeneous
degree-`d` inputs. -/
noncomputable def componentCoordinate (d e : ℕ) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (j : DegreeMonomial τ e) : MvPolynomial (DegreeMonomial σ d) K := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  exact ∑ i : DegreeMonomial σ d, X i * C ((f (monomial i.val 1)).coeff j.val)

/-- Evaluating the coordinate polynomials applies the linear operation to the extracted form. -/
theorem eval_componentCoordinate (d e : ℕ) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (p : MvPolynomial σ K) :
    (fun j => eval (coeffVector d p) (componentCoordinate d e f j)) =
      coeffVector e (f (homogeneousComponent d p)) := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  funext j
  rw [homogeneousComponent_eq_sum_basis]
  simp [coeffVector, componentCoordinate, map_sum]

/-- To transport an approximation, it suffices to implement the linear operation on actual
degree-`d` circuit outputs and realize their target coefficients with the new gate budget. -/
theorem geometricApprox_componentMap {d e s t : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s p) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (hf : ∀ m ≤ s, ∀ c : VPVNP.Circuit K σ m,
      coeffVector e (f (homogeneousComponent d c.polynomial)) ∈ circuitImage K τ e t) :
    geometricApprox e t (f (homogeneousComponent d p)) := by
  unfold geometricApprox
  rw [← eval_componentCoordinate]
  refine imageClosure_mono ?_ (imageClosure_polynomial h (componentCoordinate d e f))
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  change (fun j => eval (coeffVector d c.polynomial) (componentCoordinate d e f j)) ∈ _
  rw [eval_componentCoordinate]
  exact hf m hm c

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelOrdinary.lean
section

/-!
# Full coefficient closure and the ordinary border class

The degree of a formal output is at most two to the number of binary gates. Thus at each
size the ordinary closure can be taken in the finite space of all coefficients through
that degree, with higher coefficients zero. Projecting this closure to any one degree
gives the weaker approximation condition of §2.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial VPVNP

variable {σ K : Type*} [Field K]

private theorem read_degree_bound {m : ℕ} (r : Ref K σ m)
    (w : Fin m → MvPolynomial σ K) (hw : ∀ i, (w i).totalDegree ≤ 2 ^ m) :
    (r.read C X w).totalDegree ≤ 2 ^ m := by
  cases r with
  | var i => simpa only [Ref.read, totalDegree_X] using Nat.one_le_pow m 2 (by decide)
  | const a => simp [Ref.read]
  | gate j => exact hw j

private theorem gate_degree_bound {m : ℕ} (P : Program K σ m) (i : Fin m) :
    (P.run C X i).totalDegree ≤ 2 ^ m := by
  induction P with
  | nil => exact Fin.elim0 i
  | @snoc n P op l r ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Program.run, Fin.lastCases_last, pow_succ]
      have hl := read_degree_bound l (P.run C X) ih
      have hr := read_degree_bound r (P.run C X) ih
      cases op with
      | add => exact (totalDegree_add ..).trans ((max_le hl hr).trans (by omega))
      | sub => exact (totalDegree_sub ..).trans ((max_le hl hr).trans (by omega))
      | mul => exact (totalDegree_mul ..).trans (by omega)
    · simp only [Program.run, Fin.lastCases_castSucc, pow_succ]
      exact (ih j).trans (by omega)

/-- The total degree of a circuit output is bounded in terms of its number of arithmetic
gates alone, including size-zero outputs. -/
theorem circuit_degree_bound {m : ℕ} (c : Circuit K σ m) : c.polynomial.totalDegree ≤ 2 ^ m :=
  read_degree_bound c.output _ (gate_degree_bound c.program)

/-- All coefficient vectors, with every degree retained, at a given gate bound. -/
def fullCircuitImage (K σ : Type*) [Field K] (s : ℕ) : Set ((σ →₀ ℕ) → K) :=
  {v | ∃ m ≤ s, ∃ c : Circuit K σ m, c.polynomial.coeff = v}

/-- Every high-degree coordinate vanishes on the full size-bounded image. -/
theorem fullCircuitImage_zero_above {s : ℕ} {v : (σ →₀ ℕ) → K} (hv : v ∈ fullCircuitImage K σ s)
    {i : σ →₀ ℕ} (hi : 2 ^ s < i.degree) : v i = 0 := by
  obtain ⟨m, hm, c, rfl⟩ := hv
  by_contra h
  exact hi.not_ge ((le_totalDegree (mem_support_iff.mpr h)).trans
    ((circuit_degree_bound c).trans (Nat.pow_le_pow_right (by decide) hm)))

/-- The ordinary geometric border predicate over the given ambient field. -/
def geometricFullApprox (s : ℕ) (p : MvPolynomial σ K) : Prop :=
  (fun i => p.coeff i) ∈ imageClosure (fullCircuitImage K σ s)

/-- The coordinate subspace containing all full outputs at a fixed size is finite
dimensional when the variable type is finite. -/
abbrev BoundedMonomial (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}

instance {σ : Type*} [Finite σ] (D : ℕ) : Finite (BoundedMonomial σ D) :=
  Finsupp.finite_of_degree_le D

/-- Full border approximation is equivalent to taking a finite coefficient closure through
degree `2 ^ s` and imposing vanishing of every higher coefficient of the target. -/
theorem geometricFullApprox_iff_cutoff (s : ℕ) (p : MvPolynomial σ K) :
    geometricFullApprox s p ↔
      (∀ i : σ →₀ ℕ, 2 ^ s < i.degree → p.coeff i = 0) ∧
      (fun i : BoundedMonomial σ (2 ^ s) => p.coeff i.val) ∈
        imageClosure ((fun (v : (σ →₀ ℕ) → K) (i : BoundedMonomial σ (2 ^ s)) => v i.val) ''
          fullCircuitImage K σ s) := by
  classical
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [eval_X] using h (X i) fun v hv => by
        simpa only [eval_X] using fullCircuitImage_zero_above hv hi
    · simpa only [eval_X] using imageClosure_polynomial h
        (fun i : BoundedMonomial σ (2 ^ s) => X i.val)
  · rintro ⟨hvan, hbounded⟩
    let extend (i : σ →₀ ℕ) : MvPolynomial (BoundedMonomial σ (2 ^ s)) K :=
      if hi : i.degree ≤ 2 ^ s then X ⟨i, hi⟩ else 0
    have recover (v : (σ →₀ ℕ) → K) (hv : ∀ i, 2 ^ s < i.degree → v i = 0) :
        (fun i => eval (fun j : BoundedMonomial σ (2 ^ s) => v j.val) (extend i)) = v := by
      funext i
      by_cases hi : i.degree ≤ 2 ^ s
      · simp only [extend, dite_eq_left hi, eval_X]
      · simp [extend, hi, hv i (Nat.lt_of_not_ge hi)]
    rw [geometricFullApprox, ← recover p.coeff hvan]
    refine imageClosure_mono ?_ (imageClosure_polynomial hbounded extend)
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change (fun i => eval (fun j : BoundedMonomial σ (2 ^ s) => v j.val) (extend i)) ∈ _
    rw [recover v fun _ hi => fullCircuitImage_zero_above hv hi]
    exact hv

/-- Ordinary border approximation takes the closure of the entire output over the
algebraic closure of the scalar field. -/
def OrdinaryApprox (s : ℕ) (p : MvPolynomial σ K) : Prop :=
  geometricFullApprox s (map (algebraMap K (AlgebraicClosure K)) p)

/-- Projecting the entire output to degree `d` is a coordinate selection. -/
theorem geometricApprox_of_full {s : ℕ} {p : MvPolynomial σ K} (h : geometricFullApprox s p)
    (d : ℕ) : geometricApprox d s p := by
  have hc := imageClosure_polynomial h (fun i : DegreeMonomial σ d => (X i.val))
  simp only [eval_X] at hc
  apply imageClosure_mono _ hc
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  exact ⟨m, hm, c, rfl⟩

/-- Full approximation over the algebraic closure implies the component approximation
with the same gate bound. -/
theorem borderApprox_of_ordinary {s : ℕ} {p : MvPolynomial σ K} (h : OrdinaryApprox s p)
    (d : ℕ) : BorderApprox d s p := geometricApprox_of_full h d

/-- The usual nonuniform border VP class, with polynomially bounded variable count, degree,
and full-output geometric circuit size. -/
def IsBorderVP {X : ℕ → Type} [∀ n, Fintype (X n)] (p : Family K X) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, OrdinaryApprox (s n) (p n)

/-- A superpolynomial degree-component border lower bound excludes the usual border VP
class, even when a different degree is selected at each family index. -/
theorem not_isBorderVP_of_eventual_size {X : ℕ → Type} [∀ n, Fintype (X n)] {p : Family K X}
    {d : ℕ → ℕ} (h : EventuallySuperpolynomial (fun n => borderSize (d n) (p n))) :
    ¬ IsBorderVP p := by
  rintro ⟨_, s, ⟨A, b, N, hs⟩, hp⟩
  apply h.not_polynomially_bounded
  exact ⟨A, b, N, fun n hn =>
    (borderSize_le_iff.mpr (borderApprox_of_ordinary (hp n) _)).trans (hs n hn)⟩

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelHomogenize.lean
section

/-! # Homogenization of shared arithmetic circuits

For every original gate the new program retains its components of degrees zero through
`d`. The multiplication step uses one convolution for each of those degrees.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n m : ℕ}

namespace Homogenize

private theorem operand (p : Program R σ n) (q : Program R σ m) (d : ℕ)
    (h : ∀ j i, i ≤ d → HasWire q (homogeneousComponent i (p.run C X j)))
    (a : Ref R σ n) (i : ℕ) (hi : i ≤ d) :
    HasWire q (homogeneousComponent i (a.read C X (p.run C X))) := by
  cases a with
  | gate j => exact h j i hi
  | var x =>
    change HasWire q (homogeneousComponent i (X x))
    rw [homogeneousComponent_of_mem (isHomogeneous_X R x)]
    split
    · exact hasWire_var q x
    · simpa using hasWire_const q 0
  | const a =>
    change HasWire q (homogeneousComponent i (C a))
    rw [homogeneousComponent_of_mem (isHomogeneous_C σ a)]
    split
    · exact hasWire_const q a
    · simpa using hasWire_const q 0

/-- Append a gate component by reading already available components of the two operands. -/
theorem append_component (p : Program R σ n) (op : BinOp) (k : ℕ)
    {a b : MvPolynomial σ R}
    (ha : ∀ i ≤ k, HasWire p (homogeneousComponent i a))
    (hb : ∀ i ≤ k, HasWire p (homogeneousComponent i b)) :
    ∃ l ≤ n + 2*(k+1), ∃ q : Program R σ l,
      Preserves p q ∧ HasWire q (homogeneousComponent k (op.apply a b)) := by
  cases op with
  | mul => exact append_product_component p k ha hb
  | add =>
    obtain ⟨q, hq, h⟩ := append_binary p .add (ha k le_rfl) (hb k le_rfl)
    exact ⟨n+1, by omega, q, hq, by simpa [BinOp.apply] using h⟩
  | sub =>
    obtain ⟨q, hq, h⟩ := append_binary p .sub (ha k le_rfl) (hb k le_rfl)
    exact ⟨n+1, by omega, q, hq, by simpa [BinOp.apply] using h⟩

/-- Each gate of a shared program has all its components through degree `d` available in
a single program of size at most `2*(d+1)^2` times the original size. -/
theorem program_components (p : Program R σ n) (d : ℕ) :
    ∃ m ≤ 2 * (d+1)^2 * n, ∃ q : Program R σ m,
      ∀ j i, i ≤ d → HasWire q (homogeneousComponent i (p.run C X j)) := by
  induction p with
  | nil => exact ⟨0, by simp, .nil, fun j => j.elim0⟩
  | @snoc n p op a b ih =>
    obtain ⟨m, hm, q, h⟩ := ih
    let x := a.read C X (p.run C X)
    let y := b.read C X (p.run C X)
    obtain ⟨m', hm', q', hqq', hnew⟩ :=
      extend_fin q (d+1) (2*(d+1)) (fun i => homogeneousComponent i (op.apply x y)) (by
        intro l r hqr i hi
        obtain ⟨l', hl', r', hrr', hr'⟩ := append_component r op i (a := x) (b := y)
          (fun j hj => hqr _ (operand p q d h a j (by omega)))
          (fun j hj => hqr _ (operand p q d h b j (by omega)))
        exact ⟨l', by omega, r', hrr', hr'⟩)
    refine ⟨m', ?_, q', ?_⟩
    · calc
        m' ≤ m + (d+1) * (2*(d+1)) := hm'
        _ ≤ 2*(d+1)^2*n + (d+1)*(2*(d+1)) := Nat.add_le_add_right hm _
        _ = 2*(d+1)^2*(n+1) := by ring
    · intro j
      refine Fin.lastCases ?_ (fun t => ?_) j
      · intro i hi
        simpa only [Program.run, Fin.lastCases_last, x, y] using hnew i (by omega)
      · intro i hi
        simpa only [Program.run, Fin.lastCases_castSucc] using hqq' _ (h t i hi)

/-- Components of the designated output are available at the same bound as those of
the internal wires, including outputs directly selecting a scalar or variable. -/
theorem circuit_component (c : Circuit R σ n) (d : ℕ) :
    ∃ m ≤ 2 * (d+1)^2 * n, ∃ b : Circuit R σ m,
      b.polynomial = homogeneousComponent d c.polynomial := by
  obtain ⟨m, hm, q, h⟩ := program_components c.program d
  obtain ⟨r, hr⟩ := operand c.program q d h c.output d le_rfl
  exact ⟨m, hm, ⟨q, r⟩, hr⟩

end Homogenize

/-- Taking one homogeneous component of a formal polynomial costs at most a quadratic
factor in its degree. Gate sharing and arbitrary scalar inputs are preserved. -/
theorem circuitSize_homogeneousComponent_le (d : ℕ) (p : MvPolynomial σ R) :
    circuitSize (homogeneousComponent d p) ≤ 2 * (d+1)^2 * circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  obtain ⟨m, hm, b, hb⟩ := Homogenize.circuit_component c d
  exact circuitSize_le_iff.mpr ⟨m, hm, b, hb.trans (congrArg _ hc)⟩

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelSpecialization.lean
section

/-!
# Specialization at the border

Lemma 2.1 and equation (12.1), in the commutative model. The exact homogeneous
component of each approximant is computed before substitution. The desired target
degree is then read directly from the resulting circuit output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial VPVNP

variable {K F σ τ : Type*} [Field K] [Field F] [Finite σ] {d e s m : ℕ}

private theorem attained_of_circuitSize {k : ℕ} (e : ℕ) {p : MvPolynomial τ K}
    (h : circuitSize p ≤ k) : coeffVector e p ∈ circuitImage K τ e k := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  exact ⟨_, h, c, congrArg (coeffVector e) hc⟩

/-- Substituting the outputs of a single shared input program into the exact degree-`d`
component costs that program's size once, even at a point of the image closure. -/
theorem geometricApprox_aeval_shared (P : Program K τ m) (a : σ → Ref K τ m) (e : ℕ)
    {p : MvPolynomial σ K} (h : geometricApprox d s p) :
    geometricApprox e (m + 2 * (d + 1)^2 * s)
      (aeval (fun i => (⟨P, a i⟩ : Circuit K τ m).polynomial) (homogeneousComponent d p)) := by
  refine geometricApprox_componentMap h
    (aeval (fun i => (⟨P, a i⟩ : Circuit K τ m).polynomial)).toLinearMap ?_
  intro n hn c
  apply attained_of_circuitSize
  exact (circuitSize_aeval_shared P a _).trans (Nat.add_le_add_left
    ((circuitSize_homogeneousComponent_le d c.polynomial).trans (Nat.mul_le_mul_left _
      ((circuitSize_le_of_circuit c).trans hn))) m)

/-- A projection by variables and scalars adds no input-computation gates. It is applied
after extracting the degree-`d` component of the approximant. -/
theorem geometricApprox_projection (φ : Projection K σ τ) (e : ℕ) {p : MvPolynomial σ K}
    (h : geometricApprox d s p) :
    geometricApprox e (2 * (d + 1)^2 * s) (φ.hom (homogeneousComponent d p)) := by
  refine geometricApprox_componentMap h
    (aeval (fun i => (φ i).elim (X : τ → MvPolynomial τ K) C)).toLinearMap ?_
  intro n hn c
  apply attained_of_circuitSize
  exact (circuitSize_projection_le φ _).trans ((circuitSize_homogeneousComponent_le d c.polynomial).trans
    (Nat.mul_le_mul_left _ ((circuitSize_le_of_circuit c).trans hn)))

/-- Lemma 2.1 over the algebraic closure of the original scalar field. The shared
program for the substituted inputs can compute any polynomials, including affine forms. -/
theorem borderSize_aeval_shared_le (P : Program F τ m) (a : σ → Ref F τ m)
    {p : MvPolynomial σ F} (hp : p.IsHomogeneous d) (e : ℕ) :
    borderSize e (aeval (fun i => (⟨P, a i⟩ : Circuit F τ m).polynomial) p) ≤
      m + 2 * (d + 1)^2 * borderSize d p := by
  let hF := algebraMap F (AlgebraicClosure F)
  let P' := P.subst (S := AlgebraicClosure F) Sum.inl hF
  let a' := fun i => (a i).subst (S := AlgebraicClosure F) Sum.inl hF
  have base i : (⟨P', a' i⟩ : Circuit (AlgebraicClosure F) τ m).polynomial =
      map hF (⟨P, a i⟩ : Circuit F τ m).polynomial :=
    (⟨P, a i⟩ : Circuit F τ m).map_polynomial hF
  apply borderSize_le_iff.mpr
  change geometricApprox e _ (map hF (eval₂ C _ p))
  rw [map_eval₂]
  have h := geometricApprox_aeval_shared P' a' e (borderSize_spec d p)
  rw [homogeneousComponent_eq_self (hp.map hF)] at h
  change geometricApprox e _ (aeval (fun i => map hF (⟨P, a i⟩ : Circuit F τ m).polynomial) (map hF p))
  simpa only [base] using h

/-- Equation (12.1), with the explicit absolute constant 2. Source and target degrees may
differ since some variables may be set to scalars. -/
theorem borderSize_projection_le (φ : Projection F σ τ) {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous d) (e : ℕ) :
    borderSize e (φ.hom p) ≤ 2 * (d + 1)^2 * borderSize d p := by
  let a : σ → Ref F τ 0 := fun i => (φ i).elim .var .const
  have inputs i : (⟨.nil, a i⟩ : Circuit F τ 0).polynomial =
      (φ i).elim X C := by
    cases h : φ i <;> simp [a, h, Circuit.polynomial, Circuit.eval, Ref.read]
  have bound := borderSize_aeval_shared_le .nil a hp e
  change borderSize e (aeval (fun i => (φ i).elim X C) p) ≤ _
  simpa only [inputs, Nat.zero_add] using bound

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeams.lean
section

/-!
# Greedy assignment of symbol groups to teams

Section 8.2 assigns each group to a team of minimum current weight. We implement
the first-minimum tie rule and prove that every final weight is at most the mean
total weight plus the largest group weight. Rational weights accommodate the
raw-wire charge of one millionth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The new load vector after assigning a group to a minimum-load team. -/
def assignGroup {r : ℕ} (x : Fin (r+1) → ℚ) (w : ℚ) : Fin (r+1) → ℚ :=
  fun j ↦ x j + if j = firstMinimum x then w else 0

/-- Traverse the group weights in the declared order. -/
def assignGroups {r : ℕ} (ws : List ℚ) (x : Fin (r+1) → ℚ) : Fin (r+1) → ℚ :=
  ws.foldl assignGroup x

private theorem total_assign {r : ℕ} (x : Fin (r+1) → ℚ) (w : ℚ) :
    (∑ j, assignGroup x w j) = (∑ j, x j) + w := by
  simp [assignGroup,Finset.sum_add_distrib]

private theorem sum_nonneg (ws : List ℚ) (hw : ∀ w ∈ ws, 0 ≤ w) : 0 ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => exact add_nonneg (hw w (by simp)) (ih (fun t ht ↦ hw t (by simp [ht])))

/-- Adding any list of nonnegative group weights preserves the bound on the
largest load above the mean. -/
theorem assignGroups_bound {r : ℕ} (ws : List ℚ) (x : Fin (r+1) → ℚ) (M : ℚ)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ M)
    (hx : ∀ j, x j ≤ (∑ i, x i)/(r+1) + M) (j : Fin (r+1)) :
    assignGroups ws x j ≤ ((∑ i, x i)+ws.sum)/(r+1) + M := by
  induction ws generalizing x with
  | nil => simpa [assignGroups] using hx j
  | cons w ws ih =>
    obtain ⟨h0,hM⟩ := hw w (by simp)
    have hpos : (0 : ℚ) < r+1 := by positivity
    have hmin : x (firstMinimum x) ≤ (∑ i, x i)/(r+1) := by
      apply (le_div_iff₀ hpos).mpr
      simpa [mul_comm] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ firstMinimum_le x i)
    have step (i : Fin (r+1)) : assignGroup x w i ≤ (∑ k, assignGroup x w k)/(r+1) + M := by
      rw [total_assign,add_div]
      by_cases hi : i = firstMinimum x
      · rw [assignGroup,ite_eq_left hi,hi]
        linarith only [hmin,hM,div_nonneg h0 hpos.le]
      · rw [assignGroup,ite_eq_right hi,add_zero]
        linarith only [hx i,div_nonneg h0 hpos.le]
    have ht := ih (assignGroup x w) (fun t ht ↦ hw t (by simp [ht])) step
    simpa only [assignGroups,List.foldl_cons,List.sum_cons,total_assign,add_assoc] using ht

/-- Starting with empty teams, all final weights are at most the mean plus the
maximum admissible group weight. -/
theorem assigned_weight_le {r : ℕ} (ws : List ℚ) (M : ℚ) (hM : 0 ≤ M)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ M) (i : Fin (r+1)) :
    assignGroups ws (fun _ ↦ 0) i ≤ ws.sum/(r+1) + M := by
  simpa using assignGroups_bound ws (fun _ : Fin (r+1) ↦ 0) M hw (by simpa using hM) i

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamNativeModel.lean
section

/-! # Integer words for the rational team loads of Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

/-- Section 8.2's joint group weight, expressed in millionths of one word. -/
def scaledWeight (shared data raw : ℕ) : ℕ := 1000000*(shared+data)+raw

/-- Interpret the stored integer in the original rational units. -/
def unscale (x : ℕ) : ℚ := (x : ℚ)/1000000

/-- The integer weight records the exact raw-load charge. -/
theorem unscale_scaledWeight (shared data raw : ℕ) :
    unscale (scaledWeight shared data raw) = shared+data+(raw : ℚ)/1000000 := by
  simp [unscale,scaledWeight]
  ring

/-- Positive rescaling preserves the same minimizing team, including ties. -/
theorem firstMinimum_unscale {r : ℕ} (f : Fin (r+1) → ℕ) :
    firstMinimum (fun j => unscale (f j)) = firstMinimum f := by
  apply (firstMinimum_eq_iff _ _).2
  obtain ⟨hm,hfirst⟩ := (firstMinimum_eq_iff f _).1 rfl
  have he (a b : ℕ) : unscale a ≤ unscale b ↔ a ≤ b := by
    simp [unscale,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 1000000)]
  exact ⟨fun j => (he _ _).2 (hm j), fun j hj => hfirst j ((he _ _).1 hj)⟩

/-- Team loads after the first `k` groups, measured in millionths of a word. -/
def loads (r : ℕ) (ws : ℕ → ℕ) : ℕ → Fin (r+1) → ℕ
  | 0 => fun _ => 0
  | k+1 => let x := loads r ws k; let team := firstMinimum x
           Function.update x team (x team + ws k)

/-- Public owner recorded when group `k` enters the schedule. -/
def owner (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) := firstMinimum (loads r ws k)

/-- No intermediate load exceeds the total charge of the groups already assigned. -/
theorem loads_le (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) (j : Fin (r+1)) :
    loads r ws k j ≤ ∑ i ∈ Finset.range k, ws i := by
  induction k generalizing j with
  | zero => simp [loads]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases h : j = owner r ws k
    · subst j
      simpa [loads,owner] using Nat.add_le_add_right (ih (owner r ws k)) (ws k)
    · simpa [loads,owner,show j ≠ firstMinimum (loads r ws k) from h] using
        (ih j).trans (Nat.le_add_right _ _)

/-- The computed team totals agree, in the original units, with the paper's
greedy traversal in public symbol order. -/
theorem loads_unscale (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) :
    (fun j => unscale (loads r ws k j)) =
      assignGroups ((List.range k).map (fun i => unscale (ws i))) (fun _ : Fin (r+1) => 0) := by
  induction k with
  | zero => simp [loads,unscale,assignGroups]
  | succ k ih =>
    rw [List.range_succ, List.map_append]
    simp only [assignGroups, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil]
    rw [show ((List.range k).map (fun i => unscale (ws i))).foldl assignGroup
        (fun _ : Fin (r+1) => 0) = _ from ih.symm]
    funext j
    by_cases h : j = firstMinimum (loads r ws k)
    · simp [loads,assignGroup,firstMinimum_unscale,h]
      simp [unscale,add_div]
    · simp [loads,assignGroup,firstMinimum_unscale,h]

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedDigits.lean
section

/-! # Inserting the fixed row symbol in a product-alphabet address

A row cursor traverses the other coordinates in little-endian order. One division
and one remainder split that address at the chosen grouping coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Insert a digit at the place with weight `place`, retaining both parts of the old address. -/
def insertDigit (radix place digit tail : ℕ) : ℕ :=
  tail % place + place * (digit + radix * (tail / place))

private theorem consRank {r n : ℕ} (x : Fin r) (f : Fin n → Fin r) :
    (finFunctionFinEquiv (Fin.cons x f) : ℕ) = x.val + r * (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ, finFunctionFinEquiv_apply, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem insertDigit_step {r : ℕ} (x : Fin r) (place digit tail : ℕ) :
    insertDigit r (r * place) digit (x.val + r * tail) =
      x.val + r * insertDigit r place digit tail := by
  have hx := x.isLt
  have hr : 0 < r := Nat.zero_lt_of_lt hx
  have hm : (x.val + r * tail) % r = x.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hd : (x.val + r * tail) / r = tail := by
    rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add]
  unfold insertDigit
  rw [Nat.mod_mul, hm, hd, ← Nat.div_div_eq_div_mul, hd]
  ring

/-- The ordinary word-arithmetic formula is the exact `finFunctionFinEquiv` code
of the full tuple with its specified coordinate inserted. -/
theorem rank_insertNth {r n : ℕ} (i : Fin (n+1)) (digit : Fin r) (tail : Fin n → Fin r) :
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin r) digit tail) : ℕ) =
      insertDigit r (r^i.val) digit.val (finFunctionFinEquiv tail).val := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [Fin.insertNth_zero', consRank]
    simp [insertDigit, Nat.mod_one]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.insertNth_zero', consRank]
      simp [insertDigit, Nat.mod_one]
    | succ i =>
      rw [← Fin.cons_self_tail tail, Fin.insertNth_succ_cons, consRank, ih, consRank,
        Fin.val_succ, pow_succ', insertDigit_step]

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

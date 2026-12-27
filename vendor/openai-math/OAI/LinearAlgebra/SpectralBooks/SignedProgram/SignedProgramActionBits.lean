-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport
import OAI.LinearAlgebra.SpectralBooks.NonTreePlane
import OAI.LinearAlgebra.SpectralBooks.Sector
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import Mathlib.Tactic
import Mathlib.Data.Fintype.Sigma
import OAI.Computability.QuantumFactoring.WordResize
import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.LinearAlgebra.SpectralBooks.PlanarBookConstruction

-- OAI/LinearAlgebra/SpectralBooks/SignedWitnessBorder.lean
section

/-! # The circuit-size bound throughout one characteristic

These results specialize the degree-component border model to the signed universal
polynomial. They transport a lower bound from one field to all fields of its
characteristic with the same exponent and the same threshold length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

/-- In a fixed characteristic the signed witness has the same geometric border complexity
in each degree, independently of the coefficient field. -/
theorem signedWitnessBorderSize_eq_of_charP (F G : Type*) [Field F] [Field G] (p n : ℕ)
    [CharP F p] [CharP G p] :
    degreeBorderSize n (signedWitnessPolynomial F n) =
      degreeBorderSize n (signedWitnessPolynomial G n) := by
  simpa only [map_signedWitnessPolynomial] using
    (degreeBorderSize_eq_of_charP F G p n (signedWitnessPolynomial ℤ n))

/-- The degree-component stretched-exponential estimate over one field. -/
def SignedWitnessHardness (F : Type*) [Field F] (ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, DegreeBorderSizeAtLeast n ((2 : ℝ) ^ ((n : ℝ) ^ ε))
    (signedWitnessPolynomial F n)

/-- The field change preserves every single length that satisfies the lower bound. -/
theorem signedWitnessHardness_iff_of_charP (F G : Type*) [Field F] [Field G] (p : ℕ)
    [CharP F p] [CharP G p] (ε : ℝ) :
    SignedWitnessHardness F ε ↔ SignedWitnessHardness G ε :=
  Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ by
    unfold DegreeBorderSizeAtLeast
    rw [signedWitnessBorderSize_eq_of_charP F G p n])

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ParseCircuit.lean
section

/-! # Realizing degree components of all bounded circuits by a single parse table -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped Classical

noncomputable section
variable {K σ : Type*} [CommRing K] [Fintype σ]

/-- One choice of parameters gives every positive-degree gate component through the cutoff. -/
theorem exists_parseForm_register {r n : ℕ} (p : Program K σ r) :
    ∃ x : ParseParameter n (Fin r) σ → K, ∀ k < n, ∀ g,
      parseForm x k g = homogeneousComponent (k+1) (registerPolynomial p g) := by
  choose lin hlin using exists_parse_linear p
  choose prod hprod using exists_parse_product p
  let x : ParseParameter n (Fin r) σ → K := Sum.elim
    (fun v ↦ lin v.1 v.2)
    (fun ⟨g, d, e, a, b⟩ ↦ if h : e.val < d.val + 1 then prod g d.val (⟨e.val,h⟩,a,b) else 0)
  refine ⟨x, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk g
    cases k with
    | zero => exact (parseForm_zero x g).trans (hlin g).symm
    | succ k =>
      rw [parseForm_succ, hprod g k]
      apply Finset.sum_congr rfl
      intro q _
      rcases q with ⟨e,a,b⟩
      have he := e.isLt
      have h₁ : Fin.ofNat (n+1) k = ⟨k, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h₂ : Fin.ofNat (n+1) e.val = ⟨e.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      dsimp only [Prod.fst, Prod.snd]
      rw [ih _ he (by omega), ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _)) (by omega), h₁, h₂]
      simp only [x, Sum.elim_inr, dite_eq_left he]

/-- The fixed integral degree-`n` parse map evaluated over `F`. The output slot is zero for
every circuit with the given size budget. -/
def parseImage (F σ : Type*) [Field F] [Fintype σ] (n s : ℕ) : Set (DegreeMonomial σ n → F) :=
  Set.range fun x : ParseParameter n (Fin (3*s+3)) σ → F ↦
    fun m ↦ eval₂ (Int.castRingHom F) x (parseCoordinates n (0 : Fin (3*s+3)) m)

/-- The integral table contains every degree component attainable with the gate budget. -/
theorem circuitCoefficientVectors_subset_parseImage (F σ : Type*) [Field F] [Fintype σ]
    {n s : ℕ} (hn : 0 < n) : circuitCoefficientVectors F σ n s ⊆ parseImage F σ n s := by
  rintro v ⟨r, p, o, hs, rfl⟩
  obtain ⟨q, hq⟩ := exists_fixed_register_program p o hs
  obtain ⟨x, hx⟩ := exists_parseForm_register (n := n) q
  refine ⟨x, ?_⟩
  funext m
  change eval₂ (Int.castRingHom F) x (parseCoordinates n (0 : Fin (3*s+3)) m) = _
  rw [eval₂_parseCoordinates (0 : Fin (3*s+3)) m x, hx _ (by omega), show n - 1 + 1 = n by omega, hq]
  exact congrFun (degreeCoefficientVector_homogeneousComponent n (registerPolynomial p o)) m

/-- Small degree-component border size puts the full coefficient vector in the closure of
one polynomial map, uniformly in the circuit topology. -/
theorem DegreeBorderSizeAtMost.mem_parseClosure {F σ : Type*} [Field F] [Fintype σ]
    {n s : ℕ} {f : MvPolynomial σ F} (h : DegreeBorderSizeAtMost n s f) (hn : 0 < n) :
    degreeCoefficientVector n (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∈
      zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
        (parseImage (AlgebraicClosure F) σ n s)) :=
  zeroLocus_anti_mono (vanishingIdeal_anti_mono (circuitCoefficientVectors_subset_parseImage _ _ hn)) h

/-- Every coefficient of the signed witness has one common parse-table border approximation. -/
theorem signedWitness_mem_parseClosure (F : Type*) [Field F] {n s : ℕ}
    (hn : 0 < n) (h : degreeBorderSize n (signedWitnessPolynomial F n) ≤ s) :
    degreeCoefficientVector n (signedWitnessPolynomial (AlgebraicClosure F) n) ∈
      zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
        (parseImage (AlgebraicClosure F) (Fin n × Bool) n s)) := by
  have hmap : MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (signedWitnessPolynomial F n) =
      signedWitnessPolynomial (AlgebraicClosure F) n := by simp [signedWitnessPolynomial]
  exact hmap ▸ ((degreeBorderSize_le_iff n s _).mp h).mem_parseClosure hn

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedQueries.lean
section

/-! # Coefficient queries for the signed universal polynomial

An input word selects one variable from each pair. Projecting to the coordinates
of these monomials recovers the signed path sums, also for points in an image closure.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

noncomputable section

/-- The degree-`n` monomial selecting the variable `Z_{i,x_i}` at every position. -/
def signedQueryMonomial {n : ℕ} (x : Fin n → Bool) : DegreeMonomial (Fin n × Bool) n :=
  ⟨∑ i, Finsupp.single (i, x i) 1, by simp [map_sum, Finsupp.degree_single]⟩

theorem signedQueryMonomial_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (signedQueryMonomial x).val (i, b) = if x i = b then 1 else 0 := by
  classical
  simp only [signedQueryMonomial, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.single_apply, Prod.mk.injEq]
  · intro j _ hji
    simp [Prod.mk.injEq, hji]
  · simp

theorem signedQueryMonomial_injective (n : ℕ) :
    Function.Injective (signedQueryMonomial (n := n)) := by
  intro x y h
  funext i
  have hi := congrArg (fun m : DegreeMonomial (Fin n × Bool) n ↦ m.val (i, x i)) h
  simpa [signedQueryMonomial_apply, eq_comm] using hi

/-- The addressed coefficient is exactly the signed path count, reduced in the given ring. -/
theorem coeff_signedWitnessPolynomial (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → Bool) :
    (signedWitnessPolynomial R n).coeff (signedQueryMonomial x).val = (signedWitness x : R) := by
  classical
  have term (y : Fin n → Bool) :
      C (signedWitness y : R) * ∏ i, X (i, y i) =
        monomial (signedQueryMonomial y).val (signedWitness y : R) :=
    (monomial_sum_index _ _ _).symm
  have eq {y z : Fin n → Bool} :
      (signedQueryMonomial y).val = (signedQueryMonomial z).val ↔ y = z :=
    Subtype.val_injective.eq_iff.trans (signedQueryMonomial_injective n).eq_iff
  simp only [signedWitnessPolynomial, coeff_sum, term, coeff_monomial, eq]
  simp

/-- Coordinate selection sends a point in an affine Zariski closure into the closure
of the selected coordinates of the original set. -/
theorem selectedCoordinates_mem_closure {K ι τ : Type*} [Field K] (f : τ → ι)
    {S : Set (ι → K)} {x : ι → K} (hx : x ∈ zeroLocus K (vanishingIdeal K S)) :
    x ∘ f ∈ zeroLocus K (vanishingIdeal K ((fun y : ι → K ↦ y ∘ f) '' S)) := by
  intro p hp
  change eval (x ∘ f) p = 0
  rw [← eval_rename f x p]
  apply hx
  intro y hy
  change eval y (rename f p) = 0
  rw [eval_rename]
  exact hp _ ⟨y, hy, rfl⟩

/-- Any full coefficient closure containing the witness projects to a closure containing
the vector of signed path sums. -/
theorem signedQueries_mem_closure {K : Type*} [Field K] {n : ℕ}
    {S : Set (DegreeMonomial (Fin n × Bool) n → K)}
    (h : degreeCoefficientVector n (signedWitnessPolynomial K n) ∈
      zeroLocus K (vanishingIdeal K S)) :
    (fun x : Fin n → Bool ↦ (signedWitness x : K)) ∈ zeroLocus K
      (vanishingIdeal K ((fun y ↦ y ∘ signedQueryMonomial) '' S)) := by
  simpa only [Function.comp_def, degreeCoefficientVector, coeff_signedWitnessPolynomial] using
    selectedCoordinates_mem_closure signedQueryMonomial h

/-- The integral parse-table coefficient polynomial queried by an input word. -/
def signedQueryCoordinate {n : ℕ} (s : ℕ) (x : Fin n → Bool) :
    MvPolynomial (ParseParameter n (Fin (3*s+3)) (Fin n × Bool)) ℤ :=
  parseCoordinates n (0 : Fin (3*s+3)) (signedQueryMonomial x)

/-- A small circuit in the border model places the signed path counts in the closure of
the simultaneous evaluations of the integral query polynomials. -/
theorem signedQueries_mem_parseClosure (F : Type*) [Field F] {n s : ℕ}
    (hn : 0 < n) (hs : degreeBorderSize n (signedWitnessPolynomial F n) ≤ s) :
    (fun x : Fin n → Bool ↦ (signedWitness x : AlgebraicClosure F)) ∈
      zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
        (Set.range fun a : ParseParameter n (Fin (3*s+3)) (Fin n × Bool) → AlgebraicClosure F ↦
          fun x ↦ eval₂ (Int.castRingHom (AlgebraicClosure F)) a (signedQueryCoordinate s x))) := by
  have h := signedQueries_mem_closure (signedWitness_mem_parseClosure F hn hs)
  simpa only [parseImage, ← Set.range_comp, Function.comp_def, signedQueryCoordinate] using h

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchFormula.lean
section

/-! # Formula sizes for contractions in a tree patch

The weight of a division-free expression is its number of arithmetic gates plus one.
Weights add under binary gates. This gives one bound for all the contractions
that eliminate scalar branches and absorb matrices at adjacent vertices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

open Arithmetic MvPolynomial

variable {F I : Type*} [Field F]

/-- The polynomial is represented formally by a formula of the indicated weight. -/
def HasFormula (n : ℕ) (p : MvPolynomial I F) : Prop :=
  ∃ e : Expression F I, expressionPolynomial e = p ∧ e.cost + 1 ≤ n

namespace HasFormula

theorem mono {a b : ℕ} {p : MvPolynomial I F} (hp : HasFormula a p) (h : a ≤ b) :
    HasFormula b p := by
  obtain ⟨e, he, hc⟩ := hp
  exact ⟨e, he, hc.trans h⟩

theorem const (c : F) : HasFormula 1 (C c : MvPolynomial I F) :=
  ⟨.constant c, rfl, le_rfl⟩

theorem input (i : I) : HasFormula 1 (X i : MvPolynomial I F) :=
  ⟨.input i, rfl, le_rfl⟩

theorem add {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p + r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.add e f, rfl, by simp only [Expression.cost]; omega⟩

theorem mul {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p * r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.mul e f, rfl, by simp only [Expression.cost]; omega⟩

theorem finSum {n W : ℕ} {p : Fin n → MvPolynomial I F} (hW : 1 ≤ W)
    (hp : ∀ a, HasFormula W (p a)) : HasFormula ((n + 1) * W) (∑ a, p a) := by
  induction n with
  | zero =>
    simpa using (const (I := I) (0 : F)).mono hW
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact ((hp 0).add (ih (fun a ↦ hp a.succ))).mono (by rw [Nat.succ_mul (n + 1) W, Nat.add_comm])

end HasFormula

variable {C D q i j k l p : ℕ}

private theorem oneSum {n : ℕ} {f : Fin n → MvPolynomial I F} (hC : 1 ≤ C) (hn : n ≤ D)
    (hf : ∀ a, HasFormula (4 * C) (f a)) :
    HasFormula (4 * (D + 1)^2 * C) (∑ a, f a) := by
  apply (HasFormula.finSum (by omega) hf).mono
  calc
    (n + 1) * (4 * C) ≤ (D + 1) * (4 * C) := by gcongr
    _ ≤ (D + 1) * (4 * C) * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by ring

private theorem twoSum {n m : ℕ} {f : Fin n → Fin m → MvPolynomial I F}
    (hC : 1 ≤ C) (hn : n ≤ D) (hm : m ≤ D) (hf : ∀ a b, HasFormula (4 * C) (f a b)) :
    HasFormula (4 * (D + 1)^2 * C) (∑ a, ∑ b, f a b) := by
  have hp : 0 < (m + 1) * (4 * C) := Nat.mul_pos (by omega) (by omega)
  apply (HasFormula.finSum hp fun a ↦ HasFormula.finSum (by omega) (hf a)).mono
  calc
    (n + 1) * ((m + 1) * (4 * C)) ≤ (D + 1) * ((D + 1) * (4 * C)) := by gcongr
    _ = _ := by ring

theorem hasFormula_linId (q : ℕ) (o a : Fin q) :
    HasFormula 1 (linId (K := MvPolynomial I F) q o a) := by
  by_cases h : a = o
  · simpa [linId, h] using (HasFormula.const (I := I) (1 : F))
  · simpa [linId, h] using (HasFormula.const (I := I) (0 : F))

theorem hasFormula_linEval {M : LinTable (MvPolynomial I F) q i} {v : Fin i → MvPolynomial I F}
    (hC : 1 ≤ C) (hi : i ≤ D) (hM : ∀ o a, HasFormula C (M o a))
    (hv : ∀ a, HasFormula C (v a)) (o : Fin q) :
    HasFormula (4 * (D + 1)^2 * C) (linEval M v o) :=
  oneSum hC hi fun a ↦ ((hM o a).mul (hv a)).mono (by omega)

theorem hasFormula_linComp {M : LinTable (MvPolynomial I F) q i}
    {N : LinTable (MvPolynomial I F) i j} (hC : 1 ≤ C) (hi : i ≤ D)
    (hM : ∀ o a, HasFormula C (M o a)) (hN : ∀ a b, HasFormula C (N a b))
    (o : Fin q) (b : Fin j) : HasFormula (4 * (D + 1)^2 * C) (linComp M N o b) :=
  oneSum hC hi fun a ↦ ((hM o a).mul (hN a b)).mono (by omega)

theorem hasFormula_triLeftScalar {B : TriTable (MvPolynomial I F) q i j}
    {v : Fin i → MvPolynomial I F} (hC : 1 ≤ C) (hi : i ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hv : ∀ a, HasFormula C (v a)) (o : Fin q)
    (b : Fin j) : HasFormula (4 * (D + 1)^2 * C) (triLeftScalar B v o b) :=
  oneSum hC hi fun a ↦ ((hB o a b).mul (hv a)).mono (by omega)

theorem hasFormula_triRightScalar {B : TriTable (MvPolynomial I F) q i j}
    {w : Fin j → MvPolynomial I F} (hC : 1 ≤ C) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hw : ∀ b, HasFormula C (w b)) (o : Fin q)
    (a : Fin i) : HasFormula (4 * (D + 1)^2 * C) (triRightScalar B w o a) :=
  oneSum hC hj fun b ↦ ((hB o a b).mul (hw b)).mono (by omega)

theorem hasFormula_triEval {B : TriTable (MvPolynomial I F) q i j}
    {v : Fin i → MvPolynomial I F} {w : Fin j → MvPolynomial I F}
    (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hv : ∀ a, HasFormula C (v a))
    (hw : ∀ b, HasFormula C (w b)) (o : Fin q) :
    HasFormula (4 * (D + 1)^2 * C) (triEval B v w o) :=
  twoSum hC hi hj fun a b ↦ (((hB o a b).mul (hv a)).mul (hw b)).mono (by omega)

theorem hasFormula_triPrecomp {B : TriTable (MvPolynomial I F) q i j}
    {M : LinTable (MvPolynomial I F) i k} {N : LinTable (MvPolynomial I F) j l}
    (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D) (hB : ∀ o a b, HasFormula C (B o a b))
    (hM : ∀ a s, HasFormula C (M a s)) (hN : ∀ b t, HasFormula C (N b t))
    (o : Fin q) (s : Fin k) (t : Fin l) :
    HasFormula (4 * (D + 1)^2 * C) (triPrecomp B M N o s t) :=
  twoSum hC hi hj fun a b ↦ (((hB o a b).mul (hM a s)).mul (hN b t)).mono (by omega)

theorem hasFormula_triPostcomp {M : LinTable (MvPolynomial I F) p q}
    {B : TriTable (MvPolynomial I F) q i j} (hC : 1 ≤ C) (hq : q ≤ D)
    (hM : ∀ o t, HasFormula C (M o t)) (hB : ∀ t a b, HasFormula C (B t a b))
    (o : Fin p) (a : Fin i) (b : Fin j) :
    HasFormula (4 * (D + 1)^2 * C) (triPostcomp M B o a b) :=
  oneSum hC hq fun t ↦ ((hM o t).mul (hB t a b)).mono (by omega)

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchPruneCost.lean
section

/-! # Gate cost of pruning a tree of patch tables

We run the scalar, unary, and trivalent pruning operations on formal polynomials
in the original patch entries. Each level performs at most two successive finite
contractions. The resulting expressions compile to one division-free program,
with an output register for every table entry of the pruned tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PlanarPatch

open Arithmetic
noncomputable section

variable {F I V : Type*} [Field F] {d : V → ℕ}

private abbrev Poly := MvPolynomial I F

/-- A common formula-weight bound on every local coefficient of an unpruned tree. -/
def OrderedTensorTree.FormulaBound (C : ℕ) :
    {q : ℕ} → OrderedTensorTree (MvPolynomial I F) d q → Prop
  | _, .scalar v => ∀ o, HasFormula C (v o)
  | _, .stub _ M => ∀ o a, HasFormula C (M o a)
  | _, .unary M t => (∀ o a, HasFormula C (M o a)) ∧ t.FormulaBound C
  | _, .branch B t u => (∀ o a b, HasFormula C (B o a b)) ∧ t.FormulaBound C ∧ u.FormulaBound C

/-- A common formula-weight bound on the coefficient tables of the output tree. -/
def TrivalentTree.FormulaBound {q : ℕ} (C : ℕ) (t : TrivalentTree (MvPolynomial I F) d q) :=
  ∀ e : t.Entry, HasFormula C (t.entry e)

private theorem branch_formulaBound {q i j C : ℕ} {B : TriTable (Poly (I := I) (F := F)) q i j}
    {t : TrivalentTree _ d i} {u : TrivalentTree _ d j} :
    (TrivalentTree.branch B t u).FormulaBound C ↔
      (∀ o a b, HasFormula C (B o a b)) ∧ t.FormulaBound C ∧ u.FormulaBound C := by
  constructor
  · intro h
    exact ⟨fun o a b ↦ h (Sum.inl (o,a,b)),
      fun e ↦ h (Sum.inr (Sum.inl e)), fun e ↦ h (Sum.inr (Sum.inr e))⟩
  · rintro ⟨h, ht, hu⟩ (⟨o,a,b⟩ | (e | e))
    · exact h o a b
    · exact ht e
    · exact hu e

private theorem TrivalentTree.FormulaBound.mono {q a b : ℕ} {t : TrivalentTree (MvPolynomial I F) d q}
    (h : t.FormulaBound a) (hab : a ≤ b) : t.FormulaBound b := fun e ↦ (h e).mono hab

private def Pruned.FormulaBound {q : ℕ} (C : ℕ) : Pruned (MvPolynomial I F) d q → Prop
  | .scalar v => ∀ o, HasFormula C (v o)
  | .tree M t => (∀ o a, HasFormula C (M o a)) ∧ t.FormulaBound C

private theorem Pruned.FormulaBound.mono {q a b : ℕ} {t : Pruned (MvPolynomial I F) d q}
    (h : t.FormulaBound a) (hab : a ≤ b) : t.FormulaBound b := by
  cases t with
  | scalar => exact fun o ↦ (h o).mono hab
  | tree => exact ⟨fun o i ↦ (h.1 o i).mono hab, h.2.mono hab⟩

/-- A single table contraction on at most two summed indices grows the
weight bound by at most this factor. -/
def contractionFactor (D : ℕ) := 4 * (D+1)^2

private theorem le_factor_mul (D C : ℕ) : C ≤ contractionFactor D * C := by
  apply Nat.le_mul_of_pos_left
  unfold contractionFactor
  positivity

private theorem Pruned.formulaBound_post {q i C D : ℕ} {M : LinTable (MvPolynomial I F) q i}
    {t : Pruned _ d i} (hC : 1 ≤ C) (hi : i ≤ D) (hM : ∀ o a, HasFormula C (M o a))
    (ht : t.FormulaBound C) : (post M t).FormulaBound (contractionFactor D * C) := by
  cases t with
  | scalar v => exact fun o ↦ hasFormula_linEval hC hi hM ht o
  | tree N t =>
    exact ⟨fun o a ↦ hasFormula_linComp hC hi hM ht.1 o a, ht.2.mono (le_factor_mul ..)⟩

private theorem Pruned.formulaBound_fuse {q i j C D : ℕ} {B : TriTable (MvPolynomial I F) q i j}
    {t : Pruned _ d i} {u : Pruned _ d j} (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (ht : t.FormulaBound C) (hu : u.FormulaBound C) :
    (fuse B t u).FormulaBound (contractionFactor D * (contractionFactor D * C)) := by
  have h₁ := le_factor_mul D C
  have h₂ := le_factor_mul D (contractionFactor D * C)
  cases t with
  | scalar v =>
    cases u with
    | scalar w => exact fun o ↦ (hasFormula_triEval hC hi hj hB ht hu o).mono h₂
    | tree N u =>
      exact ⟨fun o a ↦ hasFormula_linComp (hC.trans h₁) hj
        (fun o b ↦ hasFormula_triLeftScalar hC hi hB ht o b)
        (fun c a ↦ (hu.1 c a).mono h₁) o a, hu.2.mono (h₁.trans h₂)⟩
  | tree M t =>
    cases u with
    | scalar w =>
      exact ⟨fun o a ↦ hasFormula_linComp (hC.trans h₁) hi
        (fun o a ↦ hasFormula_triRightScalar hC hj hB hu o a)
        (fun c a ↦ (ht.1 c a).mono h₁) o a, ht.2.mono (h₁.trans h₂)⟩
    | tree N u =>
      exact ⟨fun o a ↦ (hasFormula_linId q o a).mono (hC.trans (h₁.trans h₂)),
        branch_formulaBound.mpr ⟨fun o a b ↦ (hasFormula_triPrecomp hC hi hj hB ht.1 hu.1 o a b).mono h₂,
          ht.2.mono (h₁.trans h₂), hu.2.mono (h₁.trans h₂)⟩⟩

private def budget (D C h : ℕ) := contractionFactor D ^ (2*h) * C

private theorem budget_mono (D C : ℕ) {h k : ℕ} (hh : h ≤ k) : budget D C h ≤ budget D C k := by
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by unfold contractionFactor; positivity) (Nat.mul_le_mul_left 2 hh)

private theorem budget_base (D C h : ℕ) : C ≤ budget D C h := by
  simpa [budget] using budget_mono D C (Nat.zero_le h)

private theorem budget_succ (D C h : ℕ) :
    budget D C (h+1) = contractionFactor D * (contractionFactor D * budget D C h) := by
  simp only [budget, Nat.mul_add, Nat.mul_one, pow_add]
  ring

private theorem OrderedTensorTree.formulaBound_prune {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) :
    t.prune.FormulaBound (budget D C t.height) := by
  induction t with
  | scalar => simpa [height, budget, prune, Pruned.FormulaBound, FormulaBound] using ht
  | stub v M =>
    simp only [height, budget, Nat.mul_zero, pow_zero, one_mul, prune]
    exact ⟨ht, fun e ↦ Empty.elim e⟩
  | unary M t ih =>
    rw [height, budget_succ, prune]
    have h₀ := budget_base D C t.height
    exact (Pruned.formulaBound_post (hC.trans h₀) (root_bounded t hb.2)
      (fun o a ↦ (ht.1 o a).mono h₀) (ih hb.2 ht.2)).mono (le_factor_mul ..)
  | branch B t u ih jh =>
    rw [height, budget_succ, prune]
    have h₀ := budget_base D C (max t.height u.height)
    exact Pruned.formulaBound_fuse (hC.trans h₀) (root_bounded t hb.2.1) (root_bounded u hb.2.2)
      (fun o a b ↦ (ht.1 o a b).mono h₀)
      ((ih hb.2.1 ht.2.1).mono (budget_mono D C (le_max_left ..)))
      ((jh hb.2.2 ht.2.2).mono (budget_mono D C (le_max_right ..)))

/-- Pruning preserves the contraction as a formal polynomial in the patch inputs.
Every coefficient in the resulting tree admits an expression of bounded weight. -/
theorem OrderedTensorTree.trivalent_pruning_formulaBound {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) (hports : 2 ≤ t.labels.length) :
    ∃ (u : TrivalentTree (MvPolynomial I F) d q), u.labels = t.labels ∧ u.Bounded D ∧
      u.vertices + 2 = t.labels.length + 1 ∧ (∀ x, u.eval x = t.eval x) ∧
      u.FormulaBound (contractionFactor D ^ (2*t.height+1) * C) := by
  have hl := t.labels_prune
  have he := t.eval_prune
  have hdim := t.bounded_prune hb
  have hc := t.formulaBound_prune hC hb ht
  cases hp : t.prune with
  | scalar v =>
    rw [hp] at hl
    change [] = t.labels at hl
    simp [← hl] at hports
  | tree M u =>
    rw [hp] at hl hdim hc
    cases u with
    | port v =>
      change [v] = t.labels at hl
      simp [← hl] at hports
    | branch B l r =>
      let u := TrivalentTree.branch (triPostcomp M B) l r
      have hlu : u.labels = t.labels := hl
      have hdu : u.Bounded D := ⟨t.root_bounded hb, hdim.2⟩
      refine ⟨u, hlu, hdu, ?_, ?_, ?_⟩
      · have hh := u.vertices_add_one_eq_length
        rw [hlu] at hh
        omega
      · intro x
        specialize he x
        rw [hp] at he
        exact (triEval_postcomp M B _ _).trans he
      · have h₀ := hC.trans (budget_base D C t.height)
        obtain ⟨hB, hL, hR⟩ := branch_formulaBound.mp hc.2
        have hu : u.FormulaBound (contractionFactor D * budget D C t.height) :=
          branch_formulaBound.mpr ⟨fun o a b ↦ hasFormula_triPostcomp h₀ hdim.1 hc.1 hB o a b,
            hL.mono (le_factor_mul ..), hR.mono (le_factor_mul ..)⟩

        convert hu using 1
        simp only [budget, pow_succ]
        ring

/-- Pruning preserves the contraction as a formal polynomial in the patch inputs.
The same straight-line program computes all entries of the resulting tree. -/
theorem OrderedTensorTree.trivalent_pruning_cost {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) (hports : 2 ≤ t.labels.length) :
    ∃ (u : TrivalentTree (MvPolynomial I F) d q), u.labels = t.labels ∧ u.Bounded D ∧
      u.vertices + 2 = t.labels.length + 1 ∧ (∀ x, u.eval x = t.eval x) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : u.Entry → Fin r),
        (∀ e, registerPolynomial p (out e) = u.entry e) ∧
          p.cost ≤ u.vertices * D^3 * (contractionFactor D ^ (2*t.height+1) * C) := by
  obtain ⟨u, hl, hbu, hv, he, hu⟩ := t.trivalent_pruning_formulaBound hC hb ht hports
  refine ⟨u, hl, hbu, hv, he, ?_⟩
  choose E hE hcost using hu
  let p := Expression.compileFamily E
  refine ⟨p.registers, p.program, p.output,
    fun e ↦ (registerPolynomial_compileFamily E e).trans (hE e), ?_⟩
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : u.Entry, contractionFactor D ^ (2*t.height+1) * C :=
      Finset.sum_le_sum (fun e _ ↦ (Nat.le_succ _).trans (hcost e))
    _ = Fintype.card u.Entry * (contractionFactor D ^ (2*t.height+1) * C) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (u.card_entry_le hbu)

end
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchBatchCost.lean
section

/-! # Computing all pruned tables of a patch

A single program computes the table entries for all terms in the straightening
identity. The exponent is linear in the wire width when the patch size, hence
the maximum number of vertices and the triangulation depth, is fixed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace PlanarPatch

open Arithmetic

variable {F I V T : Type*} [Field F] [Fintype T] {d : V → ℕ} {q : ℕ}

/-- Compile every entry at every vertex in every summand into one program. -/
theorem compile_tree_tables {D W n : ℕ} (u : T → TrivalentTree (MvPolynomial I F) d q)
    (hb : ∀ k, (u k).Bounded D) (hn : ∀ k, (u k).vertices ≤ n)
    (hw : ∀ k, (u k).FormulaBound W) :
    ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
      (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
        p.cost ≤ Fintype.card T * n * D^3 * W := by
  classical
  choose E hE hC using fun ke : (k : T) × (u k).Entry ↦ hw ke.1 ke.2
  let p := Expression.compileFamily E
  refine ⟨p.registers, p.program, fun k e ↦ p.output ⟨k,e⟩,
    fun k e ↦ (registerPolynomial_compileFamily E ⟨k,e⟩).trans (hE ⟨k,e⟩), ?_⟩
  have hc : Fintype.card ((k : T) × (u k).Entry) ≤ Fintype.card T * (n * D^3) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : T, n * D^3 := Finset.sum_le_sum fun k _ ↦
        ((u k).card_entry_le (hb k)).trans (Nat.mul_le_mul_right _ (hn k))
      _ = _ := by simp
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : (k : T) × (u k).Entry, W :=
      Finset.sum_le_sum fun ke _ ↦ (Nat.le_succ _).trans (hC ke)
    _ = Fintype.card ((k : T) × (u k).Entry) * W := by simp
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right W hc

/-- With width at most `8*w`, each pruning operation has formula growth
at most `2^(20*(w+1))`. -/
theorem contractionFactor_le_pow {D w : ℕ} (hD : D ≤ 2^(8*w)) :
    contractionFactor D ≤ 2^(20*(w+1)) := by
  have hd : D+1 ≤ 2^(8*w+1) := by
    rw [pow_succ]
    have hp : 0 < 2^(8*w) := by positivity
    omega
  calc
    _ ≤ 4 * (2^(8*w+1))^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd 2)
    _ = 2^(2 + (8*w+1)*2) := by rw [pow_add 2 2, pow_mul 2 (8*w+1) 2]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The gate budget for the whole patch, with the dependence on the width
and the fixed patch parameters separated explicitly. -/
theorem patch_table_gate_budget {m n D C H w a c : ℕ}
    (hm : m ≤ 2^(w+c)) (hD : D ≤ 2^(8*w)) (hC : C ≤ 2^(a*(w+1))) :
    m*n*D^3*(contractionFactor D^(2*H+1)*C) ≤
      2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  have hn : n ≤ (2 : ℕ)^n := Nat.lt_two_pow_self.le
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul hm hn) (Nat.pow_le_pow_left hD 3))
    (Nat.mul_le_mul (Nat.pow_le_pow_left (contractionFactor_le_pow hD) (2*H+1)) hC)
  refine bound.trans ?_
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.zero_le (c*w), Nat.zero_le (n*w)]

/-- For given polynomial tables, prune an entire straightening decomposition
and compute the resulting coefficients together. There are at most `2^(w+c)`
terms, bonds have dimension at most `2^(8*w)`, and the starting coefficient
weight is at most `2^(a*(w+1))`. The final program has `2^O(w+1)` gates for
fixed `c, n, H, a`. -/
theorem compile_pruned_patch_with_formulas {w c a H n D C : ℕ}
    (t : T → OrderedTensorTree (MvPolynomial I F) d q)
    (hm : Fintype.card T ≤ 2^(w+c)) (hD : D ≤ 2^(8*w))
    (hC : 1 ≤ C) (hsize : C ≤ 2^(a*(w+1)))
    (hb : ∀ k, (t k).Bounded D) (hc : ∀ k, (t k).FormulaBound C)
    (hh : ∀ k, (t k).height ≤ H)
    (hp : ∀ k, 2 ≤ (t k).labels.length) (hn : ∀ k, (t k).labels.length ≤ n+1) :
    ∃ (u : T → TrivalentTree (MvPolynomial I F) d q),
      (∀ k, (u k).labels = (t k).labels ∧ (u k).Bounded D ∧
        (u k).vertices + 2 = (t k).labels.length + 1 ∧ ∀ x, (u k).eval x = (t k).eval x) ∧
      (∀ k, (u k).FormulaBound (2^((20*(2*H+1)+a)*(w+1)))) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
        (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
          p.cost ≤ 2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  classical
  choose u hul hub huv hue huf using fun k ↦
    (t k).trivalent_pruning_formulaBound hC (hb k) (hc k) (hp k)
  refine ⟨u, fun k ↦ ⟨hul k, hub k, huv k, hue k⟩, ?_⟩
  have hweight (k : T) : (u k).FormulaBound (contractionFactor D^(2*H+1)*C) := by
    intro e
    apply (huf k e).mono
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by unfold contractionFactor; positivity) (by have := hh k; omega)
  have hvertex (k : T) : (u k).vertices ≤ n := by have := huv k; have := hn k; omega
  obtain ⟨r,p,out,he,hs⟩ := compile_tree_tables u hub hvertex hweight
  refine ⟨fun k e => (hweight k e).mono ?_, r,p,out,he,hs.trans (patch_table_gate_budget hm hD hsize)⟩
  calc
    _ ≤ (2^(20*(w+1)))^(2*H+1) * 2^(a*(w+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (contractionFactor_le_pow hD) _) hsize
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- For given polynomial tables, prune an entire straightening decomposition
and compute the resulting coefficients together. There are at most `2^(w+c)`
terms, bonds have dimension at most `2^(8*w)`, and the starting coefficient
weight is at most `2^(a*(w+1))`. The final program has `2^O(w+1)` gates for
fixed `c, n, H, a`. -/
theorem compile_pruned_patch {w c a H n D C : ℕ}
    (t : T → OrderedTensorTree (MvPolynomial I F) d q)
    (hm : Fintype.card T ≤ 2^(w+c)) (hD : D ≤ 2^(8*w))
    (hC : 1 ≤ C) (hsize : C ≤ 2^(a*(w+1)))
    (hb : ∀ k, (t k).Bounded D) (hc : ∀ k, (t k).FormulaBound C)
    (hh : ∀ k, (t k).height ≤ H)
    (hp : ∀ k, 2 ≤ (t k).labels.length) (hn : ∀ k, (t k).labels.length ≤ n+1) :
    ∃ (u : T → TrivalentTree (MvPolynomial I F) d q),
      (∀ k, (u k).labels = (t k).labels ∧ (u k).Bounded D ∧
        (u k).vertices + 2 = (t k).labels.length + 1 ∧ ∀ x, (u k).eval x = (t k).eval x) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
        (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
          p.cost ≤ 2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  obtain ⟨u,hu,_,hprogram⟩ := compile_pruned_patch_with_formulas t hm hD hC hsize hb hc hh hp hn
  exact ⟨u,hu,hprogram⟩

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BooleanChoice/SignedBooleanVerifier.lean
section

/-! # Signed polynomial-size verifier circuits for the universal witness

The first output marks a positive contribution, and the second a negative
one. Guess bits can include uniquely checked auxiliary certificates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace BooleanChoice
open ExactQuantumFactoring Filter

def pathCoefficient {n h : ℕ} (c : BooleanNetwork (n+h) 2) (x : Fin n → Bool) : ℤ :=
  ∑ g : Fin h → Bool,
    ((if c.eval (Fin.append x g) 0 then (1:ℤ) else 0) -
      (if c.eval (Fin.append x g) 1 then 1 else 0))

/-- A circuit family of polynomial arity and size whose signed counts are the
coefficients of the universal witness. -/
def PolynomialSignedVerifier : Prop :=
  ∃ C b : ℕ, 0 < C ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (h : ℕ) (c : BooleanNetwork (n+h) 2),
      n + h + c.net.count + 1 ≤ C * n^b ∧ ∀ x, pathCoefficient c x = signedWitness x

end BooleanChoice

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedFrame/SignedFrameVerifier.lean
section

/-! # Splitting immutable certificate bits from chronological verifier guesses -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedFrame
open ExactQuantumFactoring BooleanChoice
open scoped BigOperators

variable {n h O : ℕ} (F : ℕ → ℕ) (step : ∀ r, BooleanNetwork ((n+h+1) + F (r+1)) (F r))

/-- Input bits consist of `n` public bits followed by one private witness. Its
first `h` bits form an immutable certificate and its last `t` bits drive the ticks. -/
def withCertificate (t : ℕ) (start : BooleanNetwork (n+h) (F t))
    (readout : BooleanNetwork (n+h+F 0) O) : BooleanNetwork (n+(h+t)) O :=
  (BooleanNetwork.select (Fin.cast (Nat.add_assoc n h t))).comp (verifier F step t start readout)

theorem withCertificate_eval (t : ℕ) (start : BooleanNetwork (n+h) (F t))
    (readout : BooleanNetwork (n+h+F 0) O) (x : Fin n → Bool) (cert : Fin h → Bool) (bits : Fin t → Bool) :
    (withCertificate F step t start readout).eval (Fin.append x (Fin.append cert bits)) =
      let imm := Fin.append x cert
      readout.eval (Fin.append imm (run F (tickEval F step) imm t bits (start.eval imm))) := by
  rw [withCertificate, BooleanNetwork.eval_comp, BooleanNetwork.eval_select, ← Fin.append_assoc]
  exact verifier_eval F step t start readout _ _

theorem withCertificate_count (t : ℕ) (start : BooleanNetwork (n+h) (F t))
    (readout : BooleanNetwork (n+h+F 0) O) :
    (withCertificate F step t start readout).net.count =
      start.net.count + (∑ r : Fin t, (step r.val).net.count) + readout.net.count := by
  simp [withCertificate, BooleanNetwork.count_comp, verifier_count]

/-- The signed path count separates the sum over certificates from the sum
over chronological choices, without imposing uniqueness on either. -/
theorem pathCoefficient_withCertificate (t : ℕ) (start : BooleanNetwork (n+h) (F t))
    (readout : BooleanNetwork (n+h+F 0) 2) (x : Fin n → Bool) :
    pathCoefficient (withCertificate F step t start readout) x =
      ∑ cert : Fin h → Bool, ∑ bits : Fin t → Bool,
        let imm := Fin.append x cert
        let output := readout.eval (Fin.append imm (run F (tickEval F step) imm t bits (start.eval imm)))
        ((if output 0 then (1:ℤ) else 0) - (if output 1 then 1 else 0)) := by
  unfold pathCoefficient
  rw [← (Fin.appendEquiv h t).sum_comp, Fintype.sum_prod_type]
  have he (y : (Fin h → Bool) × (Fin t → Bool)) :
      Fin.appendEquiv h t y = Fin.append y.1 y.2 := rfl
  simp only [he, withCertificate_eval]

end SignedFrame

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramUnaryCircuit.lean
section

/-! # Boolean verification of a self-delimiting sequence of fields

The input bits, unary field indicators, and cursor guesses are supplied by wire
selectors or Boolean subcircuits. The verifier tests the value of each cursor
and every consumed input bit. An out-of-range transition always rejects.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Unary

open ExactQuantumFactoring BooleanNetwork
open scoped Classical

variable {n s m : ℕ}

def andOver {ι : Type*} [Fintype ι] (f : ι → BooleanNetwork m 1) : BooleanNetwork m 1 :=
  all (List.ofFn (fun i => f ((Fintype.equivFin ι).symm i)))

def orOver {ι : Type*} [Fintype ι] (f : ι → BooleanNetwork m 1) : BooleanNetwork m 1 :=
  any (List.ofFn (fun i => f ((Fintype.equivFin ι).symm i)))

theorem andOver_eval {ι : Type*} [Fintype ι] (f : ι → BooleanNetwork m 1) (x : Basis m) :
    (andOver f).eval x 0 = true ↔ ∀ i, (f i).eval x 0 = true := by
  simp only [andOver, all_eval, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  exact (Fintype.equivFin ι).symm.forall_congr_right (q := fun i => (f i).eval x 0 = true)

theorem orOver_eval {ι : Type*} [Fintype ι] (f : ι → BooleanNetwork m 1) (x : Basis m) :
    (orOver f).eval x 0 = true ↔ ∃ i, (f i).eval x 0 = true := by
  simp only [orOver, any_eval, List.mem_ofFn, exists_exists_eq_and]
  exact (Fintype.equivFin ι).symm.exists_congr_right (q := fun i => (f i).eval x 0 = true)

theorem andOver_count {ι : Type*} [Fintype ι] {C : ℕ} (f : ι → BooleanNetwork m 1)
    (hf : ∀ i, (f i).net.count ≤ C) : (andOver f).net.count ≤ Fintype.card ι*(C+1)+1 := by
  apply (all_count _ (c := C) ?_).trans (by simp)
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hf _

theorem orOver_count {ι : Type*} [Fintype ι] {C : ℕ} (f : ι → BooleanNetwork m 1)
    (hf : ∀ i, (f i).net.count ≤ C) : (orOver f).net.count ≤ Fintype.card ι*(C+4)+1 := by
  apply (any_count _ (c := C) ?_).trans (by simp)
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hf _

private def equalBit (g : BooleanNetwork m 1) (b : Bool) := if b then g else g.bnot

private theorem equalBit_eval (g : BooleanNetwork m 1) (b : Bool) (x : Basis m) :
    (equalBit g b).eval x 0 = true ↔ g.eval x 0 = b := by cases b <;> simp [equalBit]

private theorem equalBit_count (g : BooleanNetwork m 1) (b : Bool) :
    (equalBit g b).net.count ≤ g.net.count + 1 := by cases b <;> simp [equalBit]

private def hot (markers : Fin (n+1) → BooleanNetwork m 1) (t : Fin (n+1)) :=
  andOver fun j => equalBit (markers j) (decide (j=t))

private theorem hot_eval (g : Fin (n+1) → BooleanNetwork m 1) (t : Fin (n+1)) (x : Basis m) :
    (hot g t).eval x 0 = true ↔ ∀ j, (g j).eval x 0 = true ↔ j = t := by
  rw [hot, andOver_eval]
  apply forall_congr'
  intro j
  rw [equalBit_eval, Bool.eq_iff_iff, decide_eq_true_eq]

private theorem hot_count (g : Fin (n+1) → BooleanNetwork m 1) (t : Fin (n+1)) {C : ℕ}
    (hg : ∀ i, (g i).net.count ≤ C) : (hot g t).net.count ≤ (n+1)*(C+2)+1 := by
  apply (andOver_count _ (C := C+1) (fun j => (equalBit_count _ _).trans (Nat.add_le_add_right (hg j) 1))).trans
  simp

/-- Bounds on the input and cursor domains prevent a field from running past the last bit. -/
private def matchWord (inp : Fin n → BooleanNetwork m 1) (b : Fin (n+1)) (z : Slot n)
    (hi : b.val + (emit z).length ≤ n) :=
  andOver fun j : Fin (emit z).length =>
    equalBit (inp ⟨b.val+j.val, by have := j.isLt; omega⟩) ((emit z)[j.val])

private theorem matchWord_eval (inp : Fin n → BooleanNetwork m 1) (b : Fin (n+1))
    (z : Slot n) (hi) (x : Basis m) :
    (matchWord inp b z hi).eval x 0 = true ↔
      emit z <+: (List.ofFn fun i => (inp i).eval x 0).drop b.val := by
  rw [matchWord, andOver_eval, List.prefix_iff_getElem]
  constructor
  · intro hf
    refine ⟨by simp only [List.length_drop, List.length_ofFn]; omega, fun j hj => ?_⟩
    rw [List.getElem_drop, List.getElem_ofFn]
    exact ((equalBit_eval _ _ _).mp (hf ⟨j,hj⟩)).symm
  · rintro ⟨_,h⟩ j
    apply (equalBit_eval _ _ _).mpr
    simpa only [List.getElem_drop, List.getElem_ofFn] using (h j j.isLt).symm

private theorem matchWord_count (inp : Fin n → BooleanNetwork m 1) (b : Fin (n+1)) (z : Slot n) (hi)
    {C : ℕ} (h : ∀ i, (inp i).net.count ≤ C) : (matchWord inp b z hi).net.count ≤ (n+1)*(C+2)+1 := by
  apply (andOver_count _ (C := C+1) (fun _ => (equalBit_count _ _).trans (Nat.add_le_add_right (h _) 1))).trans
  simp only [Fintype.card_fin]
  gcongr
  omega

/-- The Boolean wires supplied to the verifier. Each option-valued slot uses
one indicator for each possible value, including the disabled value. -/
structure Wires (m n s : ℕ) where
  input : Fin n → BooleanNetwork m 1
  field : Fin s → Slot n → BooleanNetwork m 1
  cursor : Fin (s+1) → Fin (n+1) → BooleanNetwork m 1

private def branch (W : Wires m n s) (i : Fin s) (b : Fin (n+1)) (z : Slot n) :
    BooleanNetwork m 1 :=
  if hb : b.val + (emit z).length ≤ n then
    (((W.cursor i.castSucc b).band (W.field i z)).band (matchWord W.input b z hb)).band
      (hot (W.cursor i.succ) ⟨_, Nat.lt_succ_iff.mpr hb⟩)
  else constant false

private theorem branch_eval (W : Wires m n s) (i : Fin s) (b : Fin (n+1)) (z : Slot n) (x : Basis m) :
    (branch W i b z).eval x 0 = true ↔
      (W.field i z).eval x 0 = true ∧ ∃ t, (W.cursor i.castSucc b).eval x 0 = true ∧
        Step (fun j => (W.input j).eval x 0) b t z ∧
        ∀ j, (W.cursor i.succ j).eval x 0 = true ↔ j = t := by
  by_cases hb : b.val + (emit z).length ≤ n
  · simp only [branch, hb, ↓reduceDIte, eval_band, Bool.and_eq_true, matchWord_eval, hot_eval, Step]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
      exact ⟨h2,_,h1,⟨rfl,h3⟩,h4⟩
    · rintro ⟨h2,t,h1,⟨ht,h3⟩,h4⟩
      have eq : t = ⟨_, Nat.lt_succ_iff.mpr hb⟩ := Fin.ext ht
      exact ⟨⟨⟨h1,h2⟩,h3⟩,eq ▸ h4⟩
  · simp only [branch, hb, ↓reduceDIte, eval_constant, Bool.false_eq_true, false_iff]
    rintro ⟨_,t,_,ht,_⟩
    exact hb (ht.1 ▸ Nat.lt_succ_iff.mp t.isLt)

def check (W : Wires m n s) : BooleanNetwork m 1 :=
  (hot (W.cursor 0) 0).band (andOver fun i => orOver fun b => orOver fun z => branch W i b z)

/-- Correctness holds on every proposed Boolean cursor array. Thus malformed
or multiply-marked cursor guesses also reject. -/
theorem check_correct (W : Wires m n s) (x : Basis m) (f : Fin s → Slot n)
    (hf : ∀ i z, (W.field i z).eval x 0 = true ↔ z = f i) :
    (check W).eval x 0 = true ↔ LocalCheck (fun j => (W.input j).eval x 0) f
      (fun i j => (W.cursor i j).eval x 0 = true) := by
  simp only [check, eval_band, Bool.and_eq_true, hot_eval, andOver_eval, orOver_eval,
    branch_eval, hf, exists_eq_left, LocalCheck]

private theorem branch_count (W : Wires m n s) (i : Fin s) (b : Fin (n+1)) (z : Slot n)
    {C : ℕ} (hi : ∀ j, (W.input j).net.count ≤ C) (hf : ∀ i z, (W.field i z).net.count ≤ C)
    (hc : ∀ i j, (W.cursor i j).net.count ≤ C) :
    (branch W i b z).net.count ≤ 2*C + 2*((n+1)*(C+2)+1) + 3 := by
  by_cases hb : b.val + (emit z).length ≤ n
  · rw [branch, dite_eq_left hb]
    simp only [count_band]
    have hm := matchWord_count _ _ _ hb hi
    have hh := hot_count (W.cursor i.succ) ⟨_, Nat.lt_succ_iff.mpr hb⟩ (hc i.succ)
    have := hf i z
    have := hc i.castSucc b
    omega
  · rw [branch, dite_eq_right hb, count_constant]
    omega

/-- The gate bound is cubic in input length, linear in slot count and linear
in the largest input-selector cost. -/
theorem check_count (W : Wires m n s) (C : ℕ)
    (hi : ∀ j, (W.input j).net.count ≤ C) (hf : ∀ i z, (W.field i z).net.count ≤ C)
    (hc : ∀ i j, (W.cursor i j).net.count ≤ C) :
    (check W).net.count ≤ 200*(s+1)*(n+2)^3*(C+1) := by
  let H := (n+1)*(C+2)+1
  let T := 2*C+2*H+3
  have hz i b : (orOver (fun z => branch W i b z)).net.count ≤ (n+2)*(T+4)+1 := by
    apply (orOver_count _ (C := T) (fun z => branch_count _ _ _ _ hi hf hc)).trans
    simp [Slot]
  have hb i : (orOver (fun b => orOver fun z => branch W i b z)).net.count ≤
      (n+1)*((n+2)*(T+4)+1+4)+1 := by
    simpa only [Fintype.card_fin] using orOver_count _ (hz i)
  have ha := andOver_count _ hb
  have hh := hot_count (W.cursor 0) 0 (hc 0)
  rw [check, count_band]
  simp only [Fintype.card_fin] at ha
  calc
    _ ≤ H + (s*((n+1)*((n+2)*(T+4)+1+4)+1+1)+1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hh ha) 1
    _ ≤ _ := by
      dsimp only [H,T]
      zify
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- A body of length `b` follows its `b+1`-bit header. The verifier reads
the last cursor at the resulting combined length, rejecting overflow. -/
def frameTest (frame last : Fin (n+1) → BooleanNetwork m 1) : BooleanNetwork m 1 :=
  orOver fun r : Fin (n+1) =>
    if h : 2*r.val+1 ≤ n then (frame r).band (last ⟨_,Nat.lt_succ_iff.mpr h⟩) else constant false

theorem frameTest_correct (frame last : Fin (n+1) → BooleanNetwork m 1) (x : Basis m)
    (r e : Fin (n+1)) (hr : ∀ j, (frame j).eval x 0 = true ↔ j = r)
    (he : ∀ j, (last j).eval x 0 = true ↔ j = e) :
    (frameTest frame last).eval x 0 = true ↔ e.val = 2*r.val+1 := by
  rw [frameTest, orOver_eval]
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : 2*j.val+1 ≤ n
    · simp only [dite_eq_left h, eval_band, Bool.and_eq_true, hr, he] at hj
      obtain ⟨rfl,hh⟩ := hj
      exact (congrArg Fin.val hh).symm
    · simp only [dite_eq_right h, eval_constant, Bool.false_eq_true] at hj
  · intro hh
    have h : 2*r.val+1 ≤ n := hh ▸ Nat.lt_succ_iff.mp e.isLt
    exact ⟨r, by simp only [dite_eq_left h, eval_band, Bool.and_eq_true, hr, he, true_and]
                 exact Fin.ext hh.symm⟩

theorem frameTest_count (frame last : Fin (n+1) → BooleanNetwork m 1) {C : ℕ}
    (hr : ∀ i, (frame i).net.count ≤ C) (he : ∀ i, (last i).net.count ≤ C) :
    (frameTest frame last).net.count ≤ (n+1)*(2*C+5)+1 := by
  apply (orOver_count (f := fun r : Fin (n+1) => if h : 2*r.val+1 ≤ n then (frame r).band (last ⟨_,Nat.lt_succ_iff.mpr h⟩) else constant false) (C := 2*C+1) ?_).trans
  · simp
  · intro r
    by_cases h : 2*r.val+1 ≤ n
    · rw [dite_eq_left h, count_band]
      have := hr r
      have := he ⟨_,Nat.lt_succ_iff.mpr h⟩
      omega
    · rw [dite_eq_right h, count_constant]
      omega

end SignedProgram.Unary

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramLookup.lean
section

/-! # Bounded Boolean networks for transition-table lookup

The key compares state, input symbol, and all active work-head symbols.
A priority multiplexer returns the requested action field of the first active
matching row. The encoded program and the current configuration may both be
inputs to the network.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram
open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork

variable {n a : ℕ}

/-- The primitive Boolean tests on encoded rows and the machine configuration. -/
structure LookupSignals (n a : ℕ) where
  rowActive : Fin n → BooleanNetwork a 1
  stateEq : Fin n → BooleanNetwork a 1
  inputEq : Fin n → BooleanNetwork a 1
  tapeActive : Fin n → BooleanNetwork a 1
  workEq : Fin n → Fin n → BooleanNetwork a 1

/-- Meaning of each test on a particular input string. -/
structure LookupSignals.Agrees (W : LookupSignals n a) (x : Fin a → Bool) (t : Table n)
    (q : Fin (n+1)) (s : Symbol) (w : Fin n → Symbol) : Prop where
  row : ∀ i, (W.rowActive i).eval x 0 = decide (i.val < t.rows.val)
  state : ∀ i, (W.stateEq i).eval x 0 = decide ((t.row i).state = q)
  input : ∀ i, (W.inputEq i).eval x 0 = decide ((t.row i).input = s)
  tape : ∀ j, (W.tapeActive j).eval x 0 = decide (j.val < t.tapes.val)
  work : ∀ i j, (W.workEq i j).eval x 0 = decide ((t.row i).reads j = w j)

def rowMatchNet (W : LookupSignals n a) (i : Fin n) : BooleanNetwork a 1 :=
  (((W.rowActive i).band (W.stateEq i)).band (W.inputEq i)).band <|
    all (List.ofFn fun j => (W.tapeActive j).bnot.bor (W.workEq i j))

theorem rowMatchNet_eval (W : LookupSignals n a) (x : Fin a → Bool) (t : Table n)
    (q : Fin (n+1)) (s : Symbol) (w : Fin n → Symbol)
    (h : W.Agrees x t q s w) (i : Fin n) :
    (rowMatchNet W i).eval x 0 = keyMatch t q s w i := by
  apply Bool.eq_iff_iff.mpr
  simp only [rowMatchNet, eval_band, h.row, h.state, h.input, Bool.and_eq_true,
    decide_eq_true_eq, all_eval, keyMatch]
  have hwork :
      (∀ c ∈ List.ofFn (fun j => (W.tapeActive j).bnot.bor (W.workEq i j)), c.eval x 0 = true) ↔
      ∀ j : Fin n, j.val < t.tapes.val → (t.row i).reads j = w j := by
    simp [List.mem_ofFn, h.tape, h.work, or_iff_not_imp_left]
  rw [hwork]
  tauto

/-- Evaluate whichever Boolean field is requested, with the specified fallback bit. -/
private def priority (W : LookupSignals n a) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) : List (Fin n) → BooleanNetwork a 1
  | [] => constant fallback
  | i :: rest => mux (rowMatchNet W i) (field i) (priority W field fallback rest)

def lookupBitNet (W : LookupSignals n a) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) : BooleanNetwork a 1 :=
  priority W field fallback (List.ofFn id)

theorem lookupBitNet_eval (W : LookupSignals n a) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) (x : Fin a → Bool) (t : Table n) (q : Fin (n+1)) (s : Symbol)
    (w : Fin n → Symbol) (h : W.Agrees x t q s w) :
    (lookupBitNet W field fallback).eval x 0 =
      ((firstRow t q s w).map (fun i => (field i).eval x 0)).getD fallback := by
  have selectBit (is : List (Fin n)) :
      (priority W field fallback is).eval x 0 =
      ((is.find? (keyMatch t q s w)).map (fun i => (field i).eval x 0)).getD fallback := by
    induction is with
    | nil => simp [priority]
    | cons i is ih =>
      simp only [priority, eval_mux, rowMatchNet_eval W x t q s w h, List.find?_cons]
      cases hk : keyMatch t q s w i <;> simp [ih]
  exact selectBit (List.ofFn id)

/-- Bound for each of the primitive input tests. -/
structure LookupSignals.Bounded (W : LookupSignals n a) (C : ℕ) : Prop where
  row : ∀ i, (W.rowActive i).net.count ≤ C
  state : ∀ i, (W.stateEq i).net.count ≤ C
  input : ∀ i, (W.inputEq i).net.count ≤ C
  tape : ∀ j, (W.tapeActive j).net.count ≤ C
  work : ∀ i j, (W.workEq i j).net.count ≤ C

def rowMatchBudget (n C : ℕ) := 3 * C + 4 + n * (2 * C + 6)

theorem rowMatchNet_count (W : LookupSignals n a) {C : ℕ} (h : W.Bounded C) (i : Fin n) :
    (rowMatchNet W i).net.count ≤ rowMatchBudget n C := by
  have h₁ := all_count (List.ofFn fun j => (W.tapeActive j).bnot.bor (W.workEq i j))
    (c := 2 * C + 5) (by
      intro c hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      simp only [count_bor, count_bnot]
      have := h.tape j
      have := h.work i j
      omega)
  simp only [List.length_ofFn, Nat.add_assoc, Nat.reduceAdd] at h₁
  simp only [rowMatchNet, count_band, rowMatchBudget]
  have := h.row i
  have := h.state i
  have := h.input i
  omega

def lookupBitBudget (n C F : ℕ) := 1 + n * (2 * rowMatchBudget n C + F + 7)

/-- Every requested field has polynomial gate count in the table width and signal costs. -/
theorem lookupBitNet_count (W : LookupSignals n a) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) {C F : ℕ} (h : W.Bounded C) (hf : ∀ i, (field i).net.count ≤ F) :
    (lookupBitNet W field fallback).net.count ≤ lookupBitBudget n C F := by
  have aux (is : List (Fin n)) :
      (priority W field fallback is).net.count ≤ 1 + is.length * (2 * rowMatchBudget n C + F + 7) := by
    induction is with
    | nil => simp [priority]
    | cons i is ih =>
      simp only [priority, count_mux, List.length_cons, Nat.add_mul, one_mul]
      have := rowMatchNet_count W h i
      have := hf i
      omega
  simpa [lookupBitNet, lookupBitBudget] using aux (List.ofFn id)

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramActionBits.lean
section

/-! # One-hot tests for the table key and action fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram
open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork

variable {n a : ℕ}

/-- The branch index selects one of the two padded moves stored in the row. -/
structure ActionSignals (n a : ℕ) where
  kind : Fin n → Fin 3 → BooleanNetwork a 1
  out : Fin n → Output → BooleanNetwork a 1
  state : Fin n → Bool → Fin (n+1) → BooleanNetwork a 1
  inputMove : Fin n → Bool → Direction → BooleanNetwork a 1
  workWrite : Fin n → Bool → Fin n → Symbol → BooleanNetwork a 1
  workMove : Fin n → Bool → Fin n → Direction → BooleanNetwork a 1

structure ActionSignals.Agrees (A : ActionSignals n a) (x : Fin a → Bool) (t : Table n) : Prop where
  kind : ∀ i d, (A.kind i d).eval x 0 = decide ((t.row i).kind = d)
  out : ∀ i o, (A.out i o).eval x 0 = decide ((t.row i).out = o)
  state : ∀ i p q, (A.state i p q).eval x 0 = decide (((t.row i).next p).state = q)
  inputMove : ∀ i p d, (A.inputMove i p d).eval x 0 = decide (((t.row i).next p).inputMove = d)
  workWrite : ∀ i p j s, (A.workWrite i p j s).eval x 0 = decide ((((t.row i).next p).work j).1 = s)
  workMove : ∀ i p j d, (A.workMove i p j d).eval x 0 = decide ((((t.row i).next p).work j).2 = d)

structure ActionSignals.Bounded (A : ActionSignals n a) (C : ℕ) : Prop where
  kind : ∀ i d, (A.kind i d).net.count ≤ C
  out : ∀ i o, (A.out i o).net.count ≤ C
  state : ∀ i p q, (A.state i p q).net.count ≤ C
  inputMove : ∀ i p d, (A.inputMove i p d).net.count ≤ C
  workWrite : ∀ i p j s, (A.workWrite i p j s).net.count ≤ C
  workMove : ∀ i p j d, (A.workMove i p j d).net.count ≤ C

/-- Compare two one-hot words by testing for a common asserted letter. -/
def oneHotEqNet {α : Type*} (letters : List α) (u v : α → BooleanNetwork a 1) : BooleanNetwork a 1 :=
  any (letters.map fun i => (u i).band (v i))

theorem oneHotEqNet_eval {α : Type*} [DecidableEq α] (letters : List α)
    (u v : α → BooleanNetwork a 1) (x : Fin a → Bool) (p q : α) (hp : p ∈ letters)
    (hu : ∀ i, (u i).eval x 0 = decide (p = i)) (hv : ∀ i, (v i).eval x 0 = decide (q = i)) :
    (oneHotEqNet letters u v).eval x 0 = decide (p = q) := by
  apply Bool.eq_iff_iff.mpr
  rw [oneHotEqNet, any_eval, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp only [eval_band, hu, hv, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.trans h.2.symm
  · rintro rfl
    exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [hu, hv]⟩

theorem oneHotEqNet_count {α : Type*} (letters : List α) (u v : α → BooleanNetwork a 1)
    {C : ℕ} (hu : ∀ i, (u i).net.count ≤ C) (hv : ∀ i, (v i).net.count ≤ C) :
    (oneHotEqNet letters u v).net.count ≤ letters.length * (2 * C + 5) + 1 := by
  have h := any_count (letters.map (fun i => (u i).band (v i))) (c := 2 * C + 1) (by
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp only [count_band]
    have := hu i
    have := hv i
    omega)
  simpa [oneHotEqNet, Nat.add_assoc] using h

/-- One-hot key tests supplied by the table encoding and the tape-window frame. -/
structure KeyInputs (n a : ℕ) where
  rowActive : Fin n → BooleanNetwork a 1
  tapeActive : Fin n → BooleanNetwork a 1
  rowState : Fin n → Fin (n+1) → BooleanNetwork a 1
  configState : Fin (n+1) → BooleanNetwork a 1
  rowInput : Fin n → Symbol → BooleanNetwork a 1
  inputHead : Symbol → BooleanNetwork a 1
  rowRead : Fin n → Fin n → Symbol → BooleanNetwork a 1
  workHead : Fin n → Symbol → BooleanNetwork a 1

private def symbolLetters : List Symbol := [.blank,.zero,.one]

private theorem mem_symbolLetters (s : Symbol) : s ∈ symbolLetters := by cases s <;> simp [symbolLetters]

def keySignalsOfOneHot (F : KeyInputs n a) : LookupSignals n a where
  rowActive := F.rowActive
  tapeActive := F.tapeActive
  stateEq i := oneHotEqNet (List.ofFn id) (F.rowState i) F.configState
  inputEq i := oneHotEqNet symbolLetters (F.rowInput i) F.inputHead
  workEq i j := oneHotEqNet symbolLetters (F.rowRead i j) (F.workHead j)

structure KeyInputs.Agrees (F : KeyInputs n a) (x : Fin a → Bool) (t : Table n)
    (q : Fin (n+1)) (s : Symbol) (w : Fin n → Symbol) : Prop where
  row : ∀ i, (F.rowActive i).eval x 0 = decide (i.val < t.rows.val)
  tape : ∀ j, (F.tapeActive j).eval x 0 = decide (j.val < t.tapes.val)
  rowState : ∀ i p, (F.rowState i p).eval x 0 = decide ((t.row i).state = p)
  configState : ∀ p, (F.configState p).eval x 0 = decide (q = p)
  rowInput : ∀ i c, (F.rowInput i c).eval x 0 = decide ((t.row i).input = c)
  inputHead : ∀ c, (F.inputHead c).eval x 0 = decide (s = c)
  rowRead : ∀ i j c, (F.rowRead i j c).eval x 0 = decide ((t.row i).reads j = c)
  workHead : ∀ j c, (F.workHead j c).eval x 0 = decide (w j = c)

theorem KeyInputs.Agrees.keySignals {F : KeyInputs n a} {x t q s w} (h : F.Agrees x t q s w) :
    (keySignalsOfOneHot F).Agrees x t q s w where
  row := h.row
  tape := h.tape
  state i := oneHotEqNet_eval _ _ _ _ _ _ (List.mem_ofFn.mpr ⟨_,rfl⟩) (h.rowState i) h.configState
  input i := oneHotEqNet_eval _ _ _ _ _ _ (mem_symbolLetters _) (h.rowInput i) h.inputHead
  work i j := oneHotEqNet_eval _ _ _ _ _ _ (mem_symbolLetters _) (h.rowRead i j) (h.workHead j)

structure KeyInputs.Bounded (F : KeyInputs n a) (C : ℕ) : Prop where
  row : ∀ i, (F.rowActive i).net.count ≤ C
  tape : ∀ j, (F.tapeActive j).net.count ≤ C
  rowState : ∀ i p, (F.rowState i p).net.count ≤ C
  configState : ∀ p, (F.configState p).net.count ≤ C
  rowInput : ∀ i c, (F.rowInput i c).net.count ≤ C
  inputHead : ∀ c, (F.inputHead c).net.count ≤ C
  rowRead : ∀ i j c, (F.rowRead i j c).net.count ≤ C
  workHead : ∀ j c, (F.workHead j c).net.count ≤ C

theorem KeyInputs.Bounded.keySignals {F : KeyInputs n a} {C : ℕ} (h : F.Bounded C) :
    (keySignalsOfOneHot F).Bounded ((n+3) * (2*C+5) + 1) := by
  have hC : C ≤ (n+3) * (2*C+5) + 1 := by nlinarith
  refine ⟨fun i => (h.row i).trans hC, ?_, ?_, fun j => (h.tape j).trans hC, ?_⟩
  · intro i
    have hh := oneHotEqNet_count (List.ofFn id) _ _ (h.rowState i) h.configState
    rw [List.length_ofFn] at hh
    exact hh.trans (by nlinarith)
  · exact fun i => (oneHotEqNet_count symbolLetters _ _ (h.rowInput i) h.inputHead).trans
      (show 3*(2*C+5)+1 ≤ _ by nlinarith)
  · exact fun i j => (oneHotEqNet_count symbolLetters _ _ (h.rowRead i j) (h.workHead j)).trans
      (show 3*(2*C+5)+1 ≤ _ by nlinarith)

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

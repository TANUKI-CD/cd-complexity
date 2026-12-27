-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Cycle.Basic
import OAI.Computability.VPVNP.ProjectionDegree
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import OAI.Computability.VPVNP.LinearNormalizationDirection
import OAI.Computability.VPVNP.PermanentPadding
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.EquivFin
import OAI.Computability.VPVNP.QueryTape
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import OAI.Computability.VPVNP.ParseIncidenceDefs
import OAI.Computability.VPVNP.PerronSimplex
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Card

-- OAI/Computability/VPVNP/ParseCoefficients.lean
section

/-!
# Extracting squarefree coefficients of parse products

In §8.1 of *VP and VNP differ over every field*, each queried monomial uses each
of its variables once. A product gate partitions those variables between its two
ordered children. For a product of linear forms this amounts to assigning each
leaf one queried variable, using every queried variable exactly once.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {σ ι κ R : Type*} [CommSemiring R]

/-- The exponent vector of the squarefree monomial supported on `s`. -/
noncomputable def squarefreeDegree (s : Finset σ) : σ →₀ ℕ :=
  ∑ j ∈ s, Finsupp.single j 1

@[simp] theorem squarefreeDegree_apply [DecidableEq σ] (s : Finset σ) (j : σ) :
    squarefreeDegree s j = if j ∈ s then 1 else 0 := by
  simp [squarefreeDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

@[simp] theorem support_squarefreeDegree (s : Finset σ) : (squarefreeDegree s).support = s := by
  classical
  ext j
  by_cases hj : j ∈ s <;> simp [Finsupp.mem_support_iff, hj]

private theorem split_squarefreeDegree [DecidableEq σ] {s : Finset σ} {a b : σ →₀ ℕ}
    (h : a + b = squarefreeDegree s) :
    a.support ⊆ s ∧ squarefreeDegree a.support = a ∧ squarefreeDegree (s \ a.support) = b := by
  have hj (j : σ) : a j + b j = if j ∈ s then 1 else 0 := by
    simpa using DFunLike.congr_fun h j
  refine ⟨?_, Finsupp.ext fun j ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
  · intro j hj'
    have hnon := Finsupp.mem_support_iff.mp hj'
    by_contra hjs
    simpa [hjs, hnon] using hj j
  · simp only [squarefreeDegree_apply, Finsupp.mem_support_iff]
    have := hj j
    split at this <;> split <;> omega
  · simp only [squarefreeDegree_apply, Finset.mem_sdiff, Finsupp.mem_support_iff]
    have := hj j
    by_cases hjs : j ∈ s <;> simp [hjs] at this ⊢ <;> (try split_ifs) <;> omega

/-- The coefficient at a squarefree monomial of a product is a sum over subsets.
The first factor uses exactly that subset and the second factor uses its complement. -/
theorem coeff_mul_squarefree [DecidableEq σ] (p q : MvPolynomial σ R) (s : Finset σ) :
    (p * q).coeff (squarefreeDegree s) =
      ∑ t ∈ s.powerset, p.coeff (squarefreeDegree t) * q.coeff (squarefreeDegree (s \ t)) := by
  rw [coeff_mul]
  symm
  refine Finset.sum_bij (fun t _ ↦ (squarefreeDegree t, squarefreeDegree (s \ t)))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht
    apply Finset.mem_antidiagonal.mpr
    apply Finsupp.ext
    intro j
    by_cases hjt : j ∈ t
    · simp [hjt, Finset.mem_powerset.mp ht hjt]
    · simp [hjt]
  · intro t _ u _ h
    simpa using congrArg (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ x.1.support) h
  · rintro ⟨a,b⟩ h
    obtain ⟨hsub, ha, hb⟩ := split_squarefreeDegree (Finset.mem_antidiagonal.mp h)
    exact ⟨a.support, Finset.mem_powerset.mpr hsub, Prod.ext ha hb⟩

private theorem assignment_degree_eq_iff [Fintype ι] (s : Finset σ) (f : ι → σ) :
    (∑ i, Finsupp.single (f i) 1) = squarefreeDegree s ↔
      ∃ e : ι ≃ ↥s, ∀ i, (e i : σ) = f i := by
  classical
  constructor
  · intro h
    have hcount (j : σ) :
        (Finset.univ.filter (fun i ↦ f i = j)).card = if j ∈ s then 1 else 0 := by
      have hj := DFunLike.congr_fun h j
      simpa [squarefreeDegree_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] using hj
    have hmem (i : ι) : f i ∈ s := by
      by_contra hnot
      have hzero : (Finset.univ.filter (fun k ↦ f k = f i)).card = 0 := by
        simpa [hnot] using hcount (f i)
      have hempty := Finset.card_eq_zero.mp hzero
      have hi : i ∈ Finset.univ.filter (fun k ↦ f k = f i) := by simp
      simp [hempty] at hi
    have hone (j : ↥s) : ∃! i, f i = j.val := by
      have hc : (Finset.univ.filter (fun i ↦ f i = j.val)).card = 1 := by
        simpa [j.property] using hcount j.val
      simpa using Finset.card_eq_one_iff_existsUnique.mp hc
    let g (i : ι) : ↥s := ⟨f i, hmem i⟩
    have hb : Function.Bijective g := by
      constructor
      · intro a b hab
        exact (hone (g b)).unique (congrArg Subtype.val hab) rfl
      · intro j
        obtain ⟨i, hi⟩ := (hone j).exists
        exact ⟨i, Subtype.ext hi⟩
    exact ⟨Equiv.ofBijective g hb, fun _ ↦ rfl⟩
  · rintro ⟨e, he⟩
    simp_rw [← he]
    calc
      ∑ i, Finsupp.single ((e i).val) 1 =
          ∑ j : ↥s, Finsupp.single j.val 1 :=
        e.sum_comp (fun j ↦ Finsupp.single j.val (1 : ℕ))
      _ = squarefreeDegree s := by
        simpa only [squarefreeDegree, Finset.attach_eq_univ] using
          Finset.sum_attach s (fun j ↦ Finsupp.single j (1 : ℕ))

/-- A squarefree coefficient of a product of linear forms is the sum of the
weights of all bijections from the factors to the selected variables. -/
theorem coeff_prod_linearForms [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (s : Finset σ) (a : ι → σ → R) :
    (∏ i, ∑ j, C (a i j) * X j).coeff (squarefreeDegree s) =
      ∑ e : ι ≃ ↥s, ∏ i, a i (e i).val := by
  classical
  simp_rw [C_mul_X_eq_monomial]
  rw [Fintype.prod_sum, coeff_sum]
  simp_rw [← monomial_sum_prod, coeff_monomial]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (e : ι ≃ ↥s) _ ↦ fun i ↦ (e i).val)
  · intro e _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (assignment_degree_eq_iff _ _).mpr
      ⟨e, fun _ ↦ rfl⟩⟩
  · intro e _ e' _ h
    exact Equiv.ext fun i ↦ Subtype.ext (congrFun h i)
  · intro f hf
    obtain ⟨e, he⟩ := (assignment_degree_eq_iff s f).mp (Finset.mem_filter.mp hf).2
    exact ⟨e, Finset.mem_univ _, funext he⟩
  · intro _ _
    rfl

/-- Indexed form of the leaf-bijection rule in §8.1. The query is an embedding,
so every chosen variable occurs once even when a leaf could choose any variable
of the ambient polynomial ring. -/
theorem coeff_prod_linearForms_query [Fintype σ] [Fintype ι] [Fintype κ]
    [DecidableEq σ] [DecidableEq ι] [DecidableEq κ] (query : κ ↪ σ) (a : ι → σ → R) :
    (∏ i, ∑ j, C (a i j) * X j).coeff (∑ j, Finsupp.single (query j) 1) =
      ∑ e : ι ≃ κ, ∏ i, a i (query (e i)) := by
  let s := Finset.univ.map query
  have hd : squarefreeDegree s = ∑ j, Finsupp.single (query j) 1 := by
    simp [s, squarefreeDegree]
  rw [← hd, coeff_prod_linearForms]
  let u : κ ≃ ↥(Finset.univ : Finset κ) :=
    ⟨fun j ↦ ⟨j, Finset.mem_univ j⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e := u.trans (Finset.equivMap query Finset.univ)
  exact ((Equiv.equivCongr (Equiv.refl ι) e).sum_comp
    (fun f : ι ≃ ↥s ↦ ∏ i, a i (f i).val)).symm

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/BalancedCoefficients.lean
section

/-!
# Splitting a coefficient over a cut of the parties

In §4 of *VP and VNP differ over every field*, a homogeneous product contributes
to the coefficient tensor through a sum of products across party cuts. Choosing one
variable at each party makes the queried monomial squarefree. The degree of the first
factor fixes the size of the first side of the cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {I J R : Type*}

/-- Exponent vector selecting the variable `(i, a i)` for each party `i ∈ S`. -/
noncomputable def partyExponent (S : Finset I) (a : I → J) : (I × J) →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single (i, a i) 1

/-- An exponent on one side of the cut depends only on assignments on that side. -/
theorem partyExponent_congr (S : Finset I) {a b : I → J} (h : ∀ i ∈ S, a i = b i) :
    partyExponent S a = partyExponent S b := by
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

@[simp] theorem degree_partyExponent (S : Finset I) (a : I → J) :
    (partyExponent S a).degree = S.card := by
  simp [partyExponent, Finsupp.degree_single]

variable [CommSemiring R] [Fintype I] [DecidableEq I]

/-- Coefficient of a product on all parties, expressed as a sum over cuts of the
parties themselves. Each term uses the assignments on its respective sides. -/
theorem coeff_mul_partyExponent (f g : MvPolynomial (I × J) R) (a : I → J) :
    (f * g).coeff (partyExponent Finset.univ a) =
      ∑ S : Finset I, f.coeff (partyExponent S a) * g.coeff (partyExponent Sᶜ a) := by
  classical
  let e : I ↪ I × J := ⟨fun i ↦ (i, a i), fun _ _ h ↦ congrArg Prod.fst h⟩
  have hdeg (S : Finset I) : partyExponent S a = squarefreeDegree (S.map e) := by
    simp only [partyExponent, squarefreeDegree, Finset.sum_map]
    rfl
  have hsets : (Finset.univ.map e).powerset = Finset.univ.image (Finset.map e) := by
    simp [Finset.map_eq_image, Finset.powerset_image]
    congr 1
    funext S
    exact (Finset.map_eq_image e S).symm
  rw [hdeg, coeff_mul_squarefree, hsets, Finset.sum_image]
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.map_sdiff, ← hdeg, ← hdeg]
    rfl
  · exact fun _ _ _ _ h ↦ Finset.map_injective e h

/-- If the first factor is homogeneous of degree `d`, only cuts of size `d`
contribute. The product for each such cut is separated across its two sides. -/
theorem coeff_mul_partyExponent_homogeneous (f g : MvPolynomial (I × J) R) {d : ℕ}
    (hf : f.IsHomogeneous d) (a : I → J) :
    (f * g).coeff (partyExponent Finset.univ a) =
      ∑ S : Finset I with S.card = d,
        f.coeff (partyExponent S a) * g.coeff (partyExponent Sᶜ a) := by
  classical
  rw [coeff_mul_partyExponent, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S.card = d
  · simp [hS]
  · have hz : f.coeff (partyExponent S a) = 0 := by
      apply IsWeightedHomogeneous.coeff_eq_zero hf
      change Finsupp.weight (fun _ ↦ 1) (partyExponent S a) ≠ d
      rwa [← Finsupp.degree_eq_weight_one, degree_partyExponent]
    simp [hS, hz]

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/Hamiltonian.lean
section

/-!
# Directed Hamiltonian cycles as binary matrices

Section 1.1 of *VP and VNP differ over every field* projects the pair of
variables encoding an edge bit to `(1, X e)`. This gives one monomial for
each accepted adjacency matrix. The identity below identifies their sum,
as a formal polynomial, with the sum indexed by single-cycle permutations.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- The edge polynomial obtained by retaining exactly the variables at true bits. -/
noncomputable def booleanPolynomial {E R : Type*} [Fintype E] [DecidableEq E] [CommSemiring R]
    (u : (E → Bool) → R) : MvPolynomial E R :=
  ∑ x, C (u x) * ∏ e, if x e then X e else 1

/-- The adjacency matrix of the directed edges from each vertex to its image. -/
def permutationEdges {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m × Fin m) : Bool :=
  decide (π e.1 = e.2)

theorem permutationEdges_injective {m : ℕ} :
    Function.Injective (permutationEdges (m := m)) := by
  intro π τ h
  apply Equiv.ext
  intro i
  have hi : τ i = π i := by simpa [permutationEdges] using congrFun h (i, π i)
  exact hi.symm

/-- Single directed cycles on all vertices. A loop is a cycle of order one. -/
noncomputable def spanningCycles (m : ℕ) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact Finset.univ.filter (fun π => 0 < m ∧ π.IsCycleOn Set.univ)

/-- Scan a row for its first edge. The diagonal default is used for an empty row. -/
def rowSuccessor {m : ℕ} (x : Fin m × Fin m → Bool) (i : Fin m) : Fin m :=
  ((List.finRange m).find? (fun j => x (i, j))).getD i

theorem rowSuccessor_permutationEdges {m : ℕ} (π : Equiv.Perm (Fin m)) :
    rowSuccessor (permutationEdges π) = π := by
  funext i
  unfold rowSuccessor
  cases h : (List.finRange m).find? (fun j => permutationEdges π (i, j)) with
  | none =>
    have hn := List.find?_eq_none.mp h (π i) (List.mem_finRange _)
    simp [permutationEdges] at hn
  | some j =>
    have hj := List.find?_some h
    simpa [permutationEdges, eq_comm] using hj

/-- Each row is the graph of its scanned successor,
every column is hit, and all vertices occur in the first `m` steps starting from `root`.
Every quantifier in this Boolean test ranges over the vertices. -/
def acceptsCycleMatrix {m : ℕ} (root : Fin m) (x : Fin m × Fin m → Bool) : Bool :=
  decide ((∀ i j, x (i, j) = decide (rowSuccessor x i = j)) ∧
    (∀ j, ∃ i, rowSuccessor x i = j) ∧
    (∀ j, ∃ k : Fin m, (rowSuccessor x)^[k.val] root = j))

theorem acceptsCycleMatrix_iff {m : ℕ} (root : Fin m) (x : Fin m × Fin m → Bool) :
    acceptsCycleMatrix root x = true ↔ x ∈ (spanningCycles m).image permutationEdges := by
  classical
  rw [acceptsCycleMatrix, decide_eq_true_eq]
  have hm : 0 < m := Nat.zero_lt_of_lt root.isLt
  constructor
  · rintro ⟨hrow, hsurj, hreach⟩
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective (rowSuccessor x)
      ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have orbit (i : Fin m) : π.SameCycle root i := by
      obtain ⟨k, hk⟩ := hreach i
      refine ⟨(k.val : ℤ), ?_⟩
      rw [zpow_natCast]
      change (rowSuccessor x)^[k.val] root = i
      exact hk
    have hπ : π.IsCycleOn Set.univ :=
      ⟨π.bijective.bijOn_univ, fun i _ j _ => (orbit i).symm.trans (orbit j)⟩
    refine Finset.mem_image.mpr ⟨π, by simpa [spanningCycles, hm] using hπ, ?_⟩
    funext ⟨i, j⟩
    exact (hrow i j).symm
  · rintro hx
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hx
    rw [rowSuccessor_permutationEdges]
    refine ⟨fun _ _ => rfl, π.surjective, ?_⟩
    intro j
    have hcyc : π.IsCycleOn (Finset.univ : Finset (Fin m)) := by
      simpa [spanningCycles, hm] using hπ
    obtain ⟨n, hn, heq⟩ := hcyc.exists_pow_eq (Finset.mem_univ root) (Finset.mem_univ j)
    exact ⟨⟨n, by simpa using hn⟩, by simpa only [Equiv.Perm.coe_pow] using heq⟩

/-- The zero-one coefficient for a deterministic Hamiltonian-cycle predicate. -/
noncomputable def cycleIndicator (R : Type*) [CommSemiring R] (m : ℕ)
    (x : Fin m × Fin m → Bool) : R := by
  classical
  exact if x ∈ (spanningCycles m).image permutationEdges then 1 else 0

theorem cycleIndicator_eq_check (R : Type*) [CommSemiring R] {m : ℕ}
    (root : Fin m) (x : Fin m × Fin m → Bool) :
    cycleIndicator R m x = if acceptsCycleMatrix root x then 1 else 0 := by
  classical
  simp only [cycleIndicator, acceptsCycleMatrix_iff]

/-- The directed Hamiltonian-cycle polynomial in matrix indeterminates. -/
noncomputable def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ π ∈ spanningCycles m, ∏ i, X (i, π i)

theorem booleanPolynomial_cycleIndicator (R : Type*) [CommSemiring R] (m : ℕ) :
    booleanPolynomial (cycleIndicator R m) = hamiltonianCyclePolynomial R m := by
  classical
  unfold booleanPolynomial cycleIndicator hamiltonianCyclePolynomial
  simp only [apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_ite_mem, Finset.sum_image permutationEdges_injective.injOn]
  apply Finset.sum_congr rfl
  intro π _
  rw [Fintype.prod_prod_type]
  simp [permutationEdges]

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/Pinning.lean
section

/-!
# Pinning the program bits

In §1.1 of *VP and VNP differ over every field*, a fixed prefix selects a
program, and the remaining bits encode a directed graph. Pinning a prefix
removes every monomial belonging to a different program. The Hamiltonian
cycle projection follows whenever the selected program counts each spanning
cycle once and rejects all other adjacency matrices within the clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped BigOperators
open MvPolynomial

section

variable {E R : Type*} [CommSemiring R] {p k : ℕ}

/-- The projection pins the prefix. Each suffix bit selects either one or its edge variable. -/
def pinVariables (bits : Fin p → Bool) (edge : Fin k ≃ E) : Projection R (Fin (p + k) × Bool) E :=
  fun v => Fin.append (fun i ↦ Sum.inr (if v.2 = bits i then 1 else 0))
    (fun j ↦ if v.2 then Sum.inl (edge j) else Sum.inr 1) v.1

private def appendEdgeBits (edge : Fin k ≃ E) :
    ((Fin p → Bool) × (E → Bool)) ≃ (Fin (p + k) → Bool) where
  toFun w := Fin.append w.1 (w.2 ∘ edge)
  invFun w := (w ∘ Fin.castAdd k, fun e ↦ w (Fin.natAdd p (edge.symm e)))
  left_inv := by
    intro w
    ext i <;> simp [Function.comp_def]
  right_inv := by
    intro w
    simpa [Function.comp_def] using (Fin.append_castAdd_natAdd (f := w))

private theorem pinVariables_product [Fintype E] (bits actual : Fin p → Bool)
    (edge : Fin k ≃ E) (x : E → Bool) :
    (∏ j, (pinVariables (R := R) bits edge (j, Fin.append actual (x ∘ edge) j)).elim X C) =
      if actual = bits then ∏ e, if x e then X e else 1 else 0 := by
  rw [Fin.prod_univ_add]
  simp only [pinVariables, Fin.append_left, Fin.append_right, Function.comp_apply,
    Sum.elim_inr, apply_ite C, map_one, map_zero,
    apply_ite (fun z : E ⊕ R => z.elim X C), Sum.elim_inl]
  simp only [Fintype.prod_boole, ← funext_iff]
  split_ifs
  · simpa using edge.prod_comp (fun e ↦ (if x e then X e else 1 : MvPolynomial E R))
  · exact zero_mul _

/-- The coefficient hypothesis concerns only words beginning with the chosen prefix. -/
theorem pairedPolynomial_pin [Fintype E] [DecidableEq E] (bits : Fin p → Bool)
    (edge : Fin k ≃ E) (u : (Fin (p + k) → Bool) → R) (w : (E → Bool) → R)
    (agree : ∀ x, u (Fin.append bits (x ∘ edge)) = w x) :
    (pinVariables bits edge).hom (pairedPolynomial u) = booleanPolynomial w := by
  classical
  simp only [Projection.hom, pairedPolynomial, map_sum, map_mul, eval₂Hom_C, map_prod, eval₂Hom_X']
  rw [← (appendEdgeBits (p := p) edge).sum_comp, Fintype.sum_prod_type]
  change (∑ a : Fin p → Bool, ∑ x : E → Bool, C (u (Fin.append a (x ∘ edge))) *
    ∏ j, (pinVariables bits edge (j, Fin.append a (x ∘ edge) j)).elim X C) = _
  simp only [pinVariables_product]
  rw [Finset.sum_eq_single bits]
  · simp [booleanPolynomial, agree]
  · intro a _ ha
    simp [ha]
  · simp

/-- Pinning a prefix whose coefficients recognize Hamiltonian adjacency matrices
projects the family member at length `p + m * m` to the directed cycle polynomial. -/
theorem pairedPolynomial_pin_hamiltonian (bits : Fin p → Bool) (m : ℕ)
    (u : (Fin (p + m * m) → Bool) → R)
    (agree : ∀ x : Fin m × Fin m → Bool,
      u (Fin.append bits (x ∘ finProdFinEquiv.symm)) = cycleIndicator R m x) :
    (pinVariables bits finProdFinEquiv.symm).hom (pairedPolynomial u) =
      hamiltonianCyclePolynomial R m :=
  (pairedPolynomial_pin bits finProdFinEquiv.symm u (cycleIndicator R m) agree).trans
    (booleanPolynomial_cycleIndicator R m)

/-- The selected integer counts may be recognized before base change to the field. -/
theorem P_pin_hamiltonian {p : ℕ} (bits : Fin p → Bool) (m : ℕ)
    (agree : ∀ x : Fin m × Fin m → Bool,
      acceptingCount (Fin.append bits (x ∘ finProdFinEquiv.symm)) = cycleIndicator ℕ m x)
    (S : Type*) [CommRing S] :
    (pinVariables bits finProdFinEquiv.symm).hom
      (MvPolynomial.map (Int.castRingHom S) (P (p + m * m))) =
      hamiltonianCyclePolynomial S m := by
  rw [map_P]
  apply pairedPolynomial_pin_hamiltonian
  intro x
  rw [agree]
  classical
  simp [cycleIndicator, Nat.cast_ite]

end

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/HamiltonianRelabel.lean
section

/-!
# Weighted directed Hamiltonian cycles on a finite vertex type

Relabel the vertices by matrix indices, substitute zero on forbidden arcs, and
put the indicated variable or scalar on each allowed arc. In the resulting
formal polynomial only the permitted spanning permutations contribute.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial
open scoped Classical

private theorem cycle_relabel {α β : Type*} (e : α ≃ β) {π : Equiv.Perm α}
    (h : π.IsCycleOn Set.univ) : (e.permCongr π).IsCycleOn Set.univ := by
  refine ⟨(e.permCongr π).bijective.bijOn_univ, fun x _ y _ => ?_⟩
  obtain ⟨i, hi⟩ := h.2 (Set.mem_univ (e.symm x)) (Set.mem_univ (e.symm y))
  refine ⟨i, ?_⟩
  change (e.permCongrHom π ^ i) x = y
  rw [← map_zpow]
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]

/-- The projected matrix has the given arc label on allowed arcs and zero elsewhere. -/
theorem hamiltonian_projection_on_allowed {V R τ : Type*} [Fintype V] [CommRing R] {m : ℕ}
    (e : Fin m ≃ V) (hm : 0 < m) (ok : V → V → Prop) (w : V → V → τ ⊕ R) :
    ∃ ψ : Projection R (Fin m × Fin m) τ, ψ.hom (hamiltonianCyclePolynomial R m) =
      ∑ π : {π : Equiv.Perm V // π.IsCycleOn Set.univ ∧ ∀ i, ok i (π i)},
        ∏ i, (w i (π.val i)).elim X C := by
  classical
  let ψ : Projection R (Fin m × Fin m) τ := fun (i,j) =>
    if ok (e i) (e j) then w (e i) (e j) else .inr 0
  let good (π : Equiv.Perm V) := π.IsCycleOn Set.univ ∧ ∀ i, ok i (π i)
  let weight (π : Equiv.Perm V) := ∏ i, (w i (π i)).elim (X (R := R)) C
  refine ⟨ψ, ?_⟩
  change ψ.hom (hamiltonianCyclePolynomial R m) = ∑ π : {π // good π}, weight π.val
  rw [← Finset.sum_subtype (Finset.univ.filter good) (by simp) weight, Finset.sum_filter,
    ← e.permCongr.sum_comp (fun π => if good π then weight π else 0)]
  simp only [hamiltonianCyclePolynomial, spanningCycles, map_sum, Finset.sum_filter,
    hm, true_and]
  apply Finset.sum_congr rfl
  intro π _
  have hc : (e.permCongr π).IsCycleOn Set.univ ↔ π.IsCycleOn Set.univ := by
    constructor
    · intro hc
      have hr := cycle_relabel e.symm hc
      change (e.permCongr.symm (e.permCongr π)).IsCycleOn Set.univ at hr
      rw [Equiv.symm_apply_apply] at hr
      exact hr
    · exact cycle_relabel e
  by_cases hcycle : π.IsCycleOn Set.univ
  · simp only [hcycle, ite_true, good, hc, true_and, map_prod]
    by_cases hok : ∀ i, ok i (e.permCongr π i)
    · rw [ite_eq_left hok]
      dsimp only [weight]
      rw [← e.prod_comp (fun i => (w i (e.permCongr π i)).elim X C)]
      apply Finset.prod_congr rfl
      intro i _
      have hi : ok (e i) (e (π i)) := by simpa using hok (e i)
      simp [Projection.hom, ψ, hi]
    · rw [ite_eq_right hok]
      obtain ⟨v, hv⟩ := not_forall.mp hok
      apply Finset.prod_eq_zero (Finset.mem_univ (e.symm v))
      have hi : ¬ok v (e (π (e.symm v))) := hv
      simp [Projection.hom, ψ, hi]
  · simp [hcycle, good, hc]

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CompleteFieldDescent.lean
section

/-!
# Uniformity across fields of a fixed characteristic

Section 15.1 of *VP and VNP differ over every field* proves its bounds for the
Hamiltonian cycle and permanent over an algebraic closure of the prime field.
The sums defining these polynomials commute with coefficient maps. Thus the
same threshold and exponent in a bound over that closure apply to every field
of the given characteristic, even when circuits use arbitrary constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

@[simp] theorem map_hamiltonianCyclePolynomial (f : R →+* S) (m : ℕ) :
    map f (hamiltonianCyclePolynomial R m) = hamiltonianCyclePolynomial S m := by
  simp only [hamiltonianCyclePolynomial, map_sum, map_prod, map_X]

@[simp] theorem map_permanentPolynomial (f : R →+* S) (m : ℕ) :
    map f (permanentPolynomial R m) = permanentPolynomial S m := by
  simp only [permanentPolynomial_eq_sum, map_sum, map_prod, map_X]

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F]

/-- Every integer polynomial has minimum gate count over an algebraically closed
field among fields of the same characteristic. This includes characteristic zero. -/
theorem circuitSize_intCast_descent {σ : Type*} (q : ℕ) [CharP K q] [CharP F q]
    (P : MvPolynomial σ ℤ) :
    circuitSize (map (Int.castRingHom K) P) ≤ circuitSize (map (Int.castRingHom F) P) := by
  have through (k : Type) [Field k] [Algebra k K] [Algebra k F] :
      circuitSize (map (Int.castRingHom K) P) ≤ circuitSize (map (Int.castRingHom F) P) := by
    have hK : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim ..
    have hF : (algebraMap k F).comp (Int.castRingHom k) = Int.castRingHom F := Subsingleton.elim ..
    simpa only [map_map, hK, hF] using
      circuitSize_descent_le (K := K) (F := F) (map (Int.castRingHom k) P)
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · have : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra K q
    let := ZMod.algebra F q
    exact through (ZMod q)
  · have := CharP.charP_to_charZero K
    have := CharP.charP_to_charZero F
    exact through ℚ

/-- For an integer family, a lower bound over one algebraically closed field
supplies a single threshold before quantifying over all fields of the characteristic. -/
theorem circuitSize_intCast_uniform_bound {σ : ℕ → Type*} (P : (n : ℕ) → MvPolynomial (σ n) ℤ)
    (q C N : ℕ) [CharP K q]
    (h : ∀ n ≥ N, n ^ C < circuitSize (map (Int.castRingHom K) (P n))) :
    ∀ n ≥ N, ∀ (F : Type*) [Field F] [CharP F q],
      n ^ C < circuitSize (map (Int.castRingHom F) (P n)) := by
  intro n hn F _ _
  exact (h n hn).trans_le (circuitSize_intCast_descent q (P n))

/-- Comparison of directed Hamiltonian-cycle circuit sizes at the same order. -/
theorem hamiltonianCyclePolynomial_size_descent (q m : ℕ) [CharP K q] [CharP F q] :
    circuitSize (hamiltonianCyclePolynomial K m) ≤ circuitSize (hamiltonianCyclePolynomial F m) := by
  simpa only [map_hamiltonianCyclePolynomial] using
    circuitSize_intCast_descent (K := K) (F := F) q (hamiltonianCyclePolynomial ℤ m)

/-- Comparison of permanent circuit sizes at the same order. Scalar descent
applies in every characteristic, including characteristic two. -/
theorem permanentPolynomial_size_descent (q m : ℕ) [CharP K q] [CharP F q] :
    circuitSize (permanentPolynomial K m) ≤ circuitSize (permanentPolynomial F m) := by
  simpa only [map_permanentPolynomial] using
    circuitSize_intCast_descent (K := K) (F := F) q (permanentPolynomial ℤ m)

/-- A threshold for Hamiltonian cycles over the algebraic closure works uniformly
for every field of its characteristic. -/
theorem hamiltonianCyclePolynomial_uniform_bound (q C N : ℕ) [CharP K q]
    (h : ∀ m ≥ N, m ^ C < circuitSize (hamiltonianCyclePolynomial K m)) :
    ∀ m ≥ N, ∀ (F : Type*) [Field F] [CharP F q],
      m ^ C < circuitSize (hamiltonianCyclePolynomial F m) := by
  intro m hm F _ _
  exact (h m hm).trans_le (hamiltonianCyclePolynomial_size_descent q m)

/-- A threshold for the permanent over the algebraic closure works uniformly
for every field of its characteristic. -/
theorem permanentPolynomial_uniform_bound (q C N : ℕ) [CharP K q]
    (h : ∀ m ≥ N, m ^ C < circuitSize (permanentPolynomial K m)) :
    ∀ m ≥ N, ∀ (F : Type*) [Field F] [CharP F q],
      m ^ C < circuitSize (permanentPolynomial F m) := by
  intro m hm F _ _
  exact (h m hm).trans_le (permanentPolynomial_size_descent q m)

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TableCompiler.lean
section

/-!
# Deterministic finite controls as literal transition tables

A control reads the head of the first tape and either halts or moves that head.
The compiled two-tape table preserves both tapes' symbols and the second head's
position. The ordering of the running states puts the given start state first.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TableCompiler

open UniversalMachine

/-- A deterministic read-only control action that halts with an acceptance bit or enters
another state with a specified motion of the first tape head. -/
inductive Step (Q : Type*) where
  | halt (accept : Bool)
  | move (next : Q) (dir : Fin 3)

variable {Q : Type*} [Fintype Q]

private theorem card_pos (start : Q) : 0 < Fintype.card Q :=
  Fintype.card_pos_iff.mpr ⟨start⟩

private noncomputable def numbering (start : Q) : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q start) ⟨0, card_pos start⟩)

private theorem numbering_start (start : Q) : (numbering start start).val = 0 := by
  simp [numbering]

private noncomputable def stateNumber (start q : Q) : Fin (Fintype.card Q + 2) :=
  ⟨(numbering start q).val + 2, Nat.add_lt_add_right (numbering start q).isLt 2⟩

private noncomputable def instruction (start : Q) (s : Step Q) (first second : Symbol) :
    Instruction (Fintype.card Q) :=
  match s with
  | .halt accept => ⟨⟨if accept then 1 else 0, by split <;> omega⟩, first, 0, second, 0⟩
  | .move next dir => ⟨stateNumber start next, first, dir, second, 0⟩

private def rowState (i : Fin (Fintype.card Q * 9)) : Fin (Fintype.card Q) :=
  ⟨i.val / 9, by omega⟩

private def rowFirst {m : ℕ} (i : Fin (m * 9)) : Symbol := ⟨i.val % 9 / 3, by omega⟩
private def rowSecond {m : ℕ} (i : Fin (m * 9)) : Symbol := ⟨i.val % 3, by omega⟩

private noncomputable def row (start : Q) (f : Q → Symbol → Step Q)
    (i : Fin (Fintype.card Q * 9)) : Branches (Fintype.card Q) :=
  .one (instruction start (f ((numbering start).symm (rowState i)) (rowFirst i))
    (rowFirst i) (rowSecond i))

/-- The nine rows per running state, in the order used by the literal machine. -/
noncomputable abbrev compile (start : Q) (f : Q → Symbol → Step Q) : UniversalMachine.Program :=
  ⟨Fintype.card Q, List.ofFn (row start f), List.length_ofFn⟩

/-- Running configuration corresponding to a finite control state. -/
noncomputable def running (start q : Q) (tape work : Turing.Tape Symbol) : Config (Fintype.card Q) :=
  ⟨stateNumber start q, tape, work⟩

/-- Motion of the read-only head, with the literal codes stay, left, right. -/
def moveTape (tape : Turing.Tape Symbol) (dir : Fin 3) : Turing.Tape Symbol :=
  match dir.val with
  | 0 => tape
  | 1 => tape.move .left
  | _ => tape.move .right

theorem initial_eq_running (start : Q) (f : Q → Symbol → Step Q) (input : Word) :
    initial (compile start f) input =
      running start start (Turing.Tape.mk₁ (input.map fun b => if b then 2 else 1))
        (Turing.Tape.mk₁ []) := by
  unfold initial running
  congr 1
  apply Fin.ext
  simp [compile, (card_pos start).ne', stateNumber, numbering_start]

private theorem lookup (start : Q) (f : Q → Symbol → Step Q) (q : Q)
    (tape work : Turing.Tape Symbol) :
    branches (compile start f) (running start q tape work) =
      .one (instruction start (f q tape.head) tape.head work.head) := by
  let j := (numbering start q).val * 9 + tape.head.val * 3 + work.head.val
  have hj : j < Fintype.card Q * 9 := by
    have := (numbering start q).isLt
    have := tape.head.isLt
    have := work.head.isLt
    dsimp [j]
    omega
  let i : Fin (Fintype.card Q * 9) := ⟨j, hj⟩
  have hs : rowState i = numbering start q := by
    apply Fin.ext
    change j / 9 = _
    have := tape.head.isLt
    have := work.head.isLt
    dsimp [j]
    omega
  have hfirst : rowFirst i = tape.head := by
    apply Fin.ext
    change j % 9 / 3 = _
    have := tape.head.isLt
    have := work.head.isLt
    dsimp [j]
    omega
  have hsecond : rowSecond i = work.head := by
    apply Fin.ext
    change j % 3 = _
    have := work.head.isLt
    dsimp [j]
    omega
  have hrow : row start f i = .one (instruction start (f q tape.head) tape.head work.head) := by
    simp [row, hs, hfirst, hsecond]
  unfold branches compile running stateNumber
  simp only [Nat.add_sub_cancel]
  change (List.ofFn (row start f))[j]?.getD .stop = _
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simpa only [Option.getD_some, List.getElem_ofFn] using hrow

theorem paths_running_succ (start : Q) (f : Q → Symbol → Step Q) (q : Q)
    (tape work : Turing.Tape Symbol) (fuel : ℕ) :
    paths (compile start f) (fuel + 1) (running start q tape work) =
      match f q tape.head with
      | .halt b => if b then 1 else 0
      | .move next dir => paths (compile start f) fuel (running start next (moveTape tape dir) work) := by
  have h1 : (running start q tape work).state.val ≠ 1 := by
    change (numbering start q).val + 2 ≠ 1
    omega
  have h0 : (running start q tape work).state.val ≠ 0 := by
    change (numbering start q).val + 2 ≠ 0
    omega
  rw [paths]
  simp only [ite_eq_right h1, ite_eq_right h0, lookup]
  cases f q tape.head with
  | halt b =>
    cases b
    · exact paths_reject _ _ rfl _
    · exact paths_accept _ _ rfl _
  | move next dir =>
    congr 1

end TableCompiler

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/QueryControl.lean
section

/-!
# Read a query bit on the literal machine's tape

A control records the remaining number of queries, the query-program state, and a phase.
Phase zero scans right until the blank immediately after the input. A query for suffix bit
`i` then moves left by `k - i` cells. Phase one reads the selected symbol and starts the next
query. The input and work tapes are preserved throughout the simulation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryMachine

open UniversalMachine TableCompiler QueryTape

/-- Control state recording the remaining query budget, the query-program state, and the
tape-scan phase. -/
abbrev Control (t k : ℕ) (Q : Type*) := Fin (t + 1) × Q × Fin (k + 1)

/-- Decrease a bounded counter by one, saturating at zero. -/
def predFin {n : ℕ} (a : Fin (n + 1)) : Fin (n + 1) := ⟨a.val - 1, by omega⟩

/-- Distance from the blank after the payload to bit `i` of its `k`-bit suffix. -/
def offset {k : ℕ} (i : Fin k) : Fin (k + 1) := ⟨k - i.val, by omega⟩

variable {k : ℕ} {Q : Type*} (p : QueryProgram k Q) (t : ℕ)

/-- Start at the query program's initial state with all `t` queries available and scan phase
zero. -/
def start : Control t k Q := (Fin.last t, p.start, 0)

/-- Take one tape-control step toward the requested bit, branch on its value when reached, or
halt with the query result. -/
def command (c : Control t k Q) (a : Symbol) : Step (Control t k Q) :=
  let (r, q, phase) := c
  match p.step q with
  | .halt b => .halt b
  | .read i low high =>
    if r.val = 0 then .halt false else
    if phase.val = 0 then
      if a = 0 then .move (r, q, offset i) 1 else .move (r, q, 0) 2
    else if phase.val = 1 then .move (predFin r, if a = 2 then high else low, 0) 0
    else .move (r, q, predFin phase) 1

variable [Fintype Q]

/-- Compile the bounded binary query controller into the universal machine's instruction table. -/
noncomputable def machine : UniversalMachine.Program := compile (start p t) (command p t)

/-- Count accepting paths with the specified tick budget, control state, input-head position,
and initially blank work tape. -/
noncomputable def countAt (input : Word) (pos : ℕ) (c : Control t k Q) (ticks : ℕ) : ℕ :=
  paths (machine p t) ticks
    (running (start p t) c (atPosition input pos) (Turing.Tape.mk₁ []))

theorem countAt_step (input : Word) (pos : ℕ) (c : Control t k Q) (ticks : ℕ) :
    countAt p t input pos c (ticks + 1) =
      match command p t c (atPosition input pos).head with
      | .halt b => if b then 1 else 0
      | .move next dir => paths (machine p t) ticks
          (running (start p t) next (moveTape (atPosition input pos) dir) (Turing.Tape.mk₁ [])) :=
  by
    have h := paths_running_succ (start p t) (command p t) c (atPosition input pos) (Turing.Tape.mk₁ []) ticks
    cases hc : command p t c (atPosition input pos).head <;> simp only [hc] at h <;> exact h

end QueryMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/QueryScan.lean
section

/-!
# Traversal time for a payload query

The rightward scan stops on the blank after the entire input. The leftward scan
then counts down to phase one, when the selected payload bit is under the head.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryMachine

open UniversalMachine TableCompiler QueryTape

variable {k : ℕ} {Q : Type*} [Fintype Q] (p : QueryProgram k Q) (t : ℕ) (input : Word)
  {r : Fin (t + 1)} {q : Q} {i : Fin k} {low high : Q}

/-- Phase zero scans each remaining input bit in one transition. -/
theorem scanRight (hr : r.val ≠ 0) (h : p.step q = .read i low high)
    (pos dist budget : ℕ) (hend : pos + dist = input.length) :
    countAt p t input pos (r, q, 0) (dist + budget) =
      countAt p t input input.length (r, q, 0) budget := by
  induction dist generalizing pos with
  | zero => simpa using congrArg (fun j => countAt p t input j (r, q, 0) budget) hend
  | succ dist ih =>
    have hpos : pos < input.length := by omega
    have hbit : (atPosition input pos).head ≠ 0 := by
      rw [head_atPosition_of_lt _ _ hpos]
      split <;> decide
    have hcommand : command p t (r, q, 0) (atPosition input pos).head =
        .move (r, q, 0) 2 := by simp [command, h, hr, hbit]
    rw [Nat.succ_add, countAt_step, hcommand]
    change paths (machine p t) (dist + budget)
      (running (start p t) (r, q, 0) ((atPosition input pos).move .right) _) = _
    rw [move_right_atPosition]
    exact ih (pos + 1) (by omega)

/-- Each left move lowers the phase counter by one until the read phase. -/
theorem scanLeft (hr : r.val ≠ 0) (h : p.step q = .read i low high)
    (base rem budget : ℕ) (hrem : rem + 1 < k + 1) :
    countAt p t input (base + rem) (r, q, ⟨rem + 1, hrem⟩) (rem + budget) =
      countAt p t input base (r, q, ⟨1, by omega⟩) budget := by
  induction rem with
  | zero => simp
  | succ rem ih =>
    have hprev : rem + 1 < k + 1 := by omega
    have hcommand (a : Symbol) : command p t (r, q, ⟨rem.succ + 1, hrem⟩) a =
        .move (r, q, ⟨rem + 1, hprev⟩) 1 := by
      simp [command, h, hr, predFin]
    rw [Nat.succ_add rem budget, countAt_step, hcommand]
    change paths (machine p t) (rem + budget)
      (running (start p t) (r, q, ⟨rem + 1, hprev⟩)
        ((atPosition input ((base + rem) + 1)).move .left) _) = _
    rw [move_left_atPosition_succ]
    exact ih hprev

end QueryMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/QueryMachine.lean
section

/-!
# Clocked simulation of a finite query program

For every query the head scans to the end of the input, then back to the selected payload
bit. The bound allows one final transition into a halting state, including on query timeout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryMachine

open UniversalMachine TableCompiler QueryTape

variable {k : ℕ} {Q : Type*} [Fintype Q] (p : QueryProgram k Q) (t : ℕ)

private theorem readAtEnd (pre : Word) (x : Fin k → Bool) (r : Fin (t + 1)) (q : Q)
    {i : Fin k} {low high : Q} (hr : r.val ≠ 0) (hq : p.step q = .read i low high)
    (budget : ℕ) :
    countAt p t (pre ++ List.ofFn x) (pre.length + k) (r, q, 0) (k - i.val + 1 + budget) =
      countAt p t (pre ++ List.ofFn x) (pre.length + i.val)
        (predFin r, if x i then high else low, 0) budget := by
  let input := pre ++ List.ofFn x
  let base := pre.length + i.val
  let rem := k - i.val - 1
  have hphase : rem + 1 < k + 1 := by dsimp [rem]; omega
  let one : Fin (k + 1) := ⟨1, by omega⟩
  have hlast : input.length = pre.length + k := by simp [input]
  have hblank : (atPosition input (pre.length + k)).head = 0 := hlast ▸ head_atPosition_length input
  have hpos : pre.length + k = (base + rem) + 1 := by dsimp [base, rem]; omega
  have hoff : offset i = ⟨rem + 1, hphase⟩ := by apply Fin.ext; dsimp [offset, rem]; omega
  have depart (j : ℕ) :
      countAt p t input (pre.length + k) (r, q, 0) (j + 1) =
        countAt p t input (base + rem) (r, q, ⟨rem + 1, hphase⟩) j := by
    rw [countAt_step, hblank]
    simp [command, hq, hr, hoff, moveTape, hpos, move_left_atPosition_succ, countAt]
  have read : countAt p t input base (r, q, one) (budget + 1) =
      countAt p t input base (predFin r, if x i then high else low, 0) budget := by
    rw [countAt_step, show (atPosition input base).head = _ from head_atPosition_suffix pre x i]
    cases x i <;> simp [command, hq, hr, one, countAt, moveTape]
  have htime : k - i.val + 1 + budget = (rem + (budget + 1)) + 1 := by dsimp [rem]; omega
  rw [htime]
  exact (depart _).trans ((scanLeft p t input hr hq base rem (budget + 1) hphase).trans read)

private theorem runAt (pre : Word) (x : Fin k → Bool) (d : ℕ) (r : Fin (t + 1))
    (hrd : r.val = d) (q : Q) (pos ticks : ℕ) (hpos : pos ≤ pre.length + k)
    (ht : d * (pre.length + k + k + 1) + 1 ≤ ticks) :
    countAt p t (pre ++ List.ofFn x) pos (r, q, 0) ticks = (p.eval x d q).toNat := by
  induction d generalizing r q pos ticks with
  | zero =>
    obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [countAt_step]
    cases hq : p.step q with
    | halt b => cases b <;> simp [command, hq, QueryProgram.eval]
    | read i low high => simp [command, hq, hrd, QueryProgram.eval]
  | succ d ih =>
    cases hq : p.step q with
    | halt b =>
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [countAt_step]
      cases b <;> simp [command, hq, QueryProgram.eval]
    | read i low high =>
      let input := pre ++ List.ofFn x
      let dist := pre.length + k - pos
      let budget := ticks - (dist + (k - i.val + 1))
      have hr : r.val ≠ 0 := by omega
      have hlen : input.length = pre.length + k := by simp [input]
      have hend : pos + dist = input.length := by dsimp [dist]; omega
      rw [Nat.succ_mul] at ht
      have hbudget : d * (pre.length + k + k + 1) + 1 ≤ budget := by dsimp [budget, dist]; omega
      have htime : ticks = dist + (k - i.val + 1 + budget) := by dsimp [budget, dist]; omega
      have hpred : (predFin r).val = d := by dsimp [predFin]; omega
      simp only [QueryProgram.eval, hq]
      rw [htime, scanRight p t input hr hq pos dist _ hend, hlen, readAtEnd p t pre x r q hr hq]
      exact ih (predFin r) hpred _ (pre.length + i.val) budget (by omega) hbudget

/-- At every clock above the bound the literal table counts exactly the query result. -/
theorem correct (pre : Word) (x : Fin k → Bool) (ticks : ℕ)
    (ht : t * (pre.length + k + k + 1) + 1 ≤ ticks) :
    paths (machine p t) ticks (initial (machine p t) (pre ++ List.ofFn x)) =
      (p.eval x t p.start).toNat := by
  rw [machine, initial_eq_running]
  exact runAt p t pre x t (Fin.last t) rfl p.start 0 ticks (Nat.zero_le _) ht

end QueryMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/QueryClock.lean
section

/-!
# Clock and length bounds for compiled payload queries

Each query can scan the full input and then move at most the length of the
payload to reach the addressed bit. The literal table contributes enough
prefix bits for a cubic bound on the total number of steps.
-/

namespace OAI
namespace Computability
namespace VPVNP

open UniversalMachine

/-- The unary state-count header alone has one bit for each running state. -/
theorem queryPrefix_lower {p : UniversalMachine.Program} {t : ℕ} (ht : t + 1 ≤ p.extra) :
    t + 2 ≤ (programPrefix p).length := by
  have hpos : p.extra ≠ 0 := by omega
  have htable : p.extra ≤ (tableBits p).length := by
    simp [tableBits, hpos, unary]
    omega
  simp [programPrefix, unary]
  omega

/-- The fixed clock of §1.1 allows a full scan and a payload traversal for
each query, plus the halting instruction. -/
theorem querySteps_le_clock {t k ℓ n : ℕ} (hn : n = ℓ + k) (ht : t + 2 ≤ ℓ) :
    t * (n + k + 1) + 1 ≤ n ^ clockExponent := by
  have hn2 : 2 ≤ n := by omega
  calc
    t * (n + k + 1) + 1 ≤ (t + 1) * (n + k + 1) := by rw [Nat.succ_mul]; omega
    _ ≤ n * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn2)
    _ = n ^ 3 := by simp [pow_succ, Nat.mul_assoc]
    _ ≤ n ^ clockExponent := Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ clockExponent)

/-- A quadratic table encoding preserves polynomial bounds on the number of
queries, the number of query-program states, and the payload length. -/
theorem queryInputLength_le {t q k ℓ A B : ℕ}
    (hprefix : ℓ ≤ A * ((t + 1) * q * (k + 1) + 1) ^ 2)
    (ht : t + 1 ≤ B) (hq : q ≤ B) (hk : k + 1 ≤ B) :
    ℓ + k ≤ (4 * A + 1) * B ^ 6 := by
  have hpos : 0 < B := by omega
  have hcontrols : (t + 1) * q * (k + 1) ≤ B ^ 3 := by
    simpa [pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul ht hq) hk
  have hplus : (t + 1) * q * (k + 1) + 1 ≤ 2 * B ^ 3 := by
    have := Nat.pow_pos hpos (n := 3)
    omega
  have hsq := Nat.pow_le_pow_left hplus 2
  have hk6 : k ≤ B ^ 6 := calc
    k ≤ B ^ 1 := by simpa using (show k ≤ B by omega)
    _ ≤ B ^ 6 := Nat.pow_le_pow_right hpos (by decide)
  calc
    ℓ + k ≤ A * (2 * B ^ 3) ^ 2 + B ^ 6 :=
      Nat.add_le_add (hprefix.trans (Nat.mul_le_mul_left _ hsq)) hk6
    _ = (4 * A + 1) * B ^ 6 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm A]

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ProgramLength.lean
section

/-!
# Length of a literal coefficient-machine program

There are nine table rows per running state, each with at most two transition
records. A unary target takes at most one bit per state including the halting
states. This gives a quadratic bound for the self-delimiting program prefix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

private theorem unary_length (k : ℕ) : (unary k).length = k + 1 := by simp [unary]

private theorem instructionBits_length_le {extra : ℕ} (a : Instruction extra) :
    ((instructionFields a).flatMap unary).length ≤ extra + 14 := by
  simp only [instructionFields, List.flatMap_cons, List.flatMap_nil, List.length_append,
    unary_length, List.length_nil]
  have := a.target.isLt
  have := a.firstSymbol.isLt
  have := a.secondSymbol.isLt
  have := a.firstMove.isLt
  have := a.secondMove.isLt
  omega

private theorem branchBits_length_le {extra : ℕ} (b : Branches extra) :
    ((branchFields b).flatMap unary).length ≤ 2 * extra + 31 := by
  cases b with
  | stop => simp [branchFields, unary_length]
  | one a =>
    simp only [branchFields, List.flatMap_cons, List.length_append, unary_length]
    have := instructionBits_length_le a
    omega
  | two a b =>
    simp only [branchFields, List.flatMap_cons, List.flatMap_append, List.length_append,
      unary_length]
    have := instructionBits_length_le a
    have := instructionBits_length_le b
    omega

private theorem rowsBits_length_le {extra : ℕ} (rows : List (Branches extra)) :
    ((rows.flatMap branchFields).flatMap unary).length ≤ rows.length * (2 * extra + 31) := by
  induction rows with
  | nil => simp
  | cons b rows ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (branchBits_length_le b) ih).trans_eq (Nat.add_comm ..)

/-- Including its unary length header, a literal table has polynomial size in its state count. -/
theorem programPrefix_length_le (p : Program) :
    (programPrefix p).length ≤ 1000 * (p.extra + 1) ^ 2 := by
  have hrows := rowsBits_length_le p.rows
  rw [p.rows_length] at hrows
  simp only [programPrefix, List.length_append, unary_length, tableBits]
  split
  · simp_all
  · simp only [List.flatMap_cons, List.length_append, unary_length]
    have hsub : p.extra - 1 + 1 = p.extra := by omega
    rw [hsub]
    nlinarith [Nat.zero_le (p.extra ^ 2)]

end UniversalMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/QueryPrefix.lean
section

/-!
# Query predicates as coefficients of the explicit family

The literal encoding of a bounded query program supplies a fixed prefix.
Appending any payload computes its Boolean query result with the universal
coefficient machine's prescribed clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryMachine

open UniversalMachine

/-- A single program prefix compiles the entire finite query program at a
given query budget. Every payload is interpreted with the fixed clock of §1.1. -/
theorem exists_prefix {k : ℕ} {Q : Type*} [Fintype Q] (p : QueryProgram k Q) (t : ℕ) :
    ∃ (l : ℕ) (bits : Fin l → Bool),
      l ≤ 1000 * ((t + 1) * Fintype.card Q * (k + 1) + 1) ^ 2 ∧
      ∀ x : Fin k → Bool, acceptingCount (Fin.append bits x) = (p.eval x t p.start).toNat := by
  let pre := programPrefix (machine p t)
  have hc : (machine p t).extra = (t + 1) * Fintype.card Q * (k + 1) := by
    simp [machine, TableCompiler.compile, Control, Nat.mul_assoc]
  refine ⟨pre.length, pre.get, (programPrefix_length_le _).trans_eq (by rw [hc]), ?_⟩
  intro x
  have hq : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨p.start⟩
  have hstates : t + 1 ≤ (machine p t).extra := by
    rw [hc]
    exact (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right _ (by omega))
  simp only [acceptingCount, List.ofFn_fin_append, List.ofFn_get, pre, decode_programPrefix]
  exact correct p t pre x _ (querySteps_le_clock rfl (queryPrefix_lower hstates))

end QueryMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/HardnessQuery.lean
section

/-!
# Weighted Boolean predicates as projections of the universal family

A finite query program reads the bits of a proposed assignment. Each selected
bit contributes its assigned weight, which may be a scalar or a formal variable.
Pinning the literal program prefix and projecting the payload gives the sum of
those products over the accepted assignments, in every characteristic.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R τ : Type*} [CommRing R] {k : ℕ}

/-- The formal generating polynomial of a Boolean predicate with variable or scalar weights. -/
noncomputable def weightedPredicate (accept : (Fin k → Bool) → Bool)
    (weight : Projection R (Fin k) τ) : MvPolynomial τ R :=
  ∑ x, if accept x then ∏ i, if x i then (weight i).elim X C else 1 else 0

theorem weightedPredicate_eq_projection (accept : (Fin k → Bool) → Bool)
    (weight : Projection R (Fin k) τ) :
    weight.hom (booleanPolynomial fun x => ((accept x).toNat : R)) =
      weightedPredicate accept weight := by
  classical
  simp only [Projection.hom, booleanPolynomial, weightedPredicate, map_sum, map_mul,
    map_prod, eval₂Hom_C, apply_ite, eval₂Hom_X', map_one]
  apply Finset.sum_congr rfl
  intro x _
  cases h : accept x <;> simp

/-- For a single weighted query program the source length is bounded explicitly
in its state count, query budget, and payload length. -/
theorem weightedQuery_projection {Q : Type*} [Fintype Q] (q : QueryProgram k Q)
    (fuel : ℕ) (weight : Projection R (Fin k) τ) :
    ∃ n, n ≤ 1000 * ((fuel + 1) * Fintype.card Q * (k + 1) + 1) ^ 2 + k ∧
      ∃ φ : Projection R (Fin n × Bool) τ,
        φ.hom (MvPolynomial.map (Int.castRingHom R) (P n)) =
          weightedPredicate (fun x => q.eval x fuel q.start) weight := by
  obtain ⟨l, bits, hsize, hcount⟩ := QueryMachine.exists_prefix q fuel
  let pin := pinVariables (R := R) bits (Equiv.refl (Fin k))
  have hp : pin.hom (MvPolynomial.map (Int.castRingHom R) (P (l + k))) =
      booleanPolynomial (fun x => ((q.eval x fuel q.start).toNat : R)) := by
    rw [map_P]
    apply pairedPolynomial_pin
    intro x
    exact congrArg (fun b : ℕ => (b : R)) (hcount x)
  refine ⟨l + k, Nat.add_le_add_right hsize k, weight.comp pin, ?_⟩
  rw [Projection.hom_comp, RingHom.comp_apply, hp, weightedPredicate_eq_projection]

/-- A polynomial-size family of query predicates gives one p-projection, including
all the finite initial lengths. Weights may be chosen independently at each length. -/
theorem weightedQuery_PProjects {F : Type*} [Field F] {τ : ℕ → Type}
    {k fuel : ℕ → ℕ} {Q : ℕ → Type} [∀ n, Fintype (Q n)]
    (q : ∀ n, QueryProgram (k n) (Q n)) (weights : ∀ n, Projection F (Fin (k n)) (τ n))
    (hk : PolynomiallyBounded k) (hf : PolynomiallyBounded fuel)
    (hq : PolynomiallyBounded fun n => Fintype.card (Q n)) :
    PProjects (fun n => weightedPredicate (fun x => (q n).eval x (fuel n) (q n).start) (weights n))
      (fun n => MvPolynomial.map (Int.castRingHom F) (P n)) := by
  choose r hr φ hφ using fun n => weightedQuery_projection (q n) (fuel n) (weights n)
  refine ⟨r, ?_, fun n => ⟨φ n, hφ n⟩⟩
  have hcontrols := ((hf.add (.const 1)).mul hq).mul (hk.add (.const 1))
  exact (((PolynomiallyBounded.const 1000).mul ((hcontrols.add (.const 1)).pow 2)).add hk).of_le hr

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/HardnessWeights.lean
section

/-!
# Generating polynomials of satisfying assignments

Weights may live in any commutative semiring. When each weight is a variable or
a scalar, the literal CNF test realizes this polynomial by a projection of the
universal integer family. Its source index is polynomial when the number of
Boolean variables and the total number of literals are polynomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

open MvPolynomial
open scoped Classical

/-- Sum of assignment weights over the satisfying assignments of a CNF. -/
noncomputable def weightedCNF {R : Type*} [CommSemiring R] {k : ℕ}
    (φ : CNF k) (weight : Fin k → R) : R :=
  ∑ x, if Satisfies φ x then ∏ i, if x i then weight i else 1 else 0

theorem weightedCNF_eq_query {R τ : Type*} [CommRing R] {k : ℕ}
    (φ : CNF k) (weight : Projection R (Fin k) τ) :
    weightedCNF φ (fun i => (weight i).elim X C) =
      weightedPredicate (fun x => (query φ).eval x (literalCount φ) (query φ).start) weight := by
  unfold weightedPredicate weightedCNF
  apply Finset.sum_congr rfl
  intro x _
  simp only [query_eval_iff φ x le_rfl]

theorem weightedCNF_PProjects {F : Type*} [Field F] {τ : ℕ → Type} {k : ℕ → ℕ}
    (φ : ∀ n, CNF (k n)) (weights : ∀ n, Projection F (Fin (k n)) (τ n))
    (hk : PolynomiallyBounded k) (hsize : PolynomiallyBounded fun n => literalCount (φ n)) :
    PProjects (fun n => weightedCNF (φ n) (fun i => (weights n i).elim X C))
      (fun n => MvPolynomial.map (Int.castRingHom F) (P n)) := by
  simp_rw [weightedCNF_eq_query]
  apply weightedQuery_PProjects (hk := hk) (hf := hsize)
  simpa only [card_state] using (PolynomiallyBounded.const 2).add hsize

end HardnessCNF

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SlotGraph.lean
section

/-!
# Indexed directed regular wire graphs

In Section 7 of *VP and VNP differ over every field* each vertex has `d`
outgoing and `d` incoming slots. A permutation sends each outgoing slot to
the unique incoming slot of its arc. The two numberings are independent.
An arc translates its source lane by its own displacement.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- A directed multigraph with separate incoming and outgoing slot numberings. -/
structure SlotGraph (V : Type*) (d : ℕ) where
  /-- The permutation matching each outgoing base slot to the incoming base slot at the other
  end of its directed arc. -/
  target : Equiv.Perm (V × Fin d)
  ends_ne : ∀ p, (target p).1 ≠ p.1

/-- A base slot graph equipped with its lane displacements. -/
structure LiftedSlots (V : Type*) (d : ℕ) (L : Type*) where
  /-- The directed slot graph whose arcs are lifted over the lane group. -/
  base : SlotGraph V d
  /-- The lane increment assigned to each outgoing base slot, added to the source lane to
  obtain the target lane. -/
  displacement : V × Fin d → L

namespace LiftedSlots

variable {V L : Type*} {d : ℕ} [AddCommGroup L] (G : LiftedSlots V d L)

/-- Match each actual outgoing slot to its actual incoming slot. The inverse
recovers the source base arc and subtracts its displacement. -/
def actualTarget : Equiv.Perm ((V × Fin d) × L) where
  toFun p := (G.base.target p.1, p.2 + G.displacement p.1)
  invFun q := (G.base.target.symm q.1, q.2 - G.displacement (G.base.target.symm q.1))
  left_inv := by rintro ⟨p, g⟩; simp
  right_inv := by rintro ⟨q, g⟩; simp

@[simp] theorem actualTarget_apply (p : V × Fin d) (g : L) :
    G.actualTarget (p, g) = (G.base.target p, g + G.displacement p) := rfl

@[simp] theorem actualTarget_symm_apply (q : V × Fin d) (g : L) :
    G.actualTarget.symm (q, g) =
      (G.base.target.symm q, g - G.displacement (G.base.target.symm q)) := rfl

/-- Slot endpoints move together when all lanes translate by a common offset. -/
theorem actualTarget_translate (p : V × Fin d) (g a : L) :
    G.actualTarget (p, g + a) = ((G.actualTarget (p,g)).1, (G.actualTarget (p,g)).2 + a) := by
  simp [add_right_comm]

/-- Forget the lane structure, retaining the full directed regular graph. -/
def actualGraph : SlotGraph (V × L) d where
  target :=
    let e := Equiv.prodAssoc V L (Fin d) |>.trans
      ((Equiv.refl V).prodCongr (Equiv.prodComm L (Fin d))) |>.trans
      (Equiv.prodAssoc V (Fin d) L).symm
    e.trans (G.actualTarget.trans e.symm)
  ends_ne := by
    rintro ⟨⟨x, g⟩, i⟩ h
    exact G.base.ends_ne (x,i) (congrArg (fun z : V × L => z.1) h)

@[simp] theorem actualGraph_target (x : V) (g : L) (i : Fin d) :
    G.actualGraph.target ((x,g),i) =
      (((G.base.target (x,i)).1, g + G.displacement (x,i)), (G.base.target (x,i)).2) := rfl

@[simp] theorem actualGraph_target_symm (y : V) (g : L) (i : Fin d) :
    G.actualGraph.target.symm ((y,g),i) =
      (((G.base.target.symm (y,i)).1, g - G.displacement (G.base.target.symm (y,i))),
        (G.base.target.symm (y,i)).2) := rfl

end LiftedSlots

end Compression

end VPVNP
end Computability
end OAI

end

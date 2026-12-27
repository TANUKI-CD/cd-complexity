-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.LinearNormalizationDirection
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import OAI.Computability.VPVNP.LinearNormalizationDimension
import OAI.Computability.VPVNP.RAMSortPulse
import OAI.Computability.BorderVNP.RoutingMessages
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing

-- OAI/Computability/BorderVNP/Model.lean
section

/-!
# Degree-component border circuits

Section 2.1 takes the Zariski closure over the algebraic closure of the scalar field.
The coordinates of the ambient affine space record only the prescribed degree. Circuit
outputs before this projection may have arbitrary degree. The circuit size counts binary
gates and permits the use of any earlier gate as an operand.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The exponent vectors indexing the coefficient space of a degree-`d` form. -/
def DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

instance {σ : Type*} [Finite σ] (d : ℕ) : Finite (DegreeMonomial σ d) :=
  Finsupp.finite_of_degree_eq d

/-- Projection from arbitrary formal polynomials to their degree-`d` coefficient vectors. -/
def coeffVector {σ K : Type*} [CommSemiring K] (d : ℕ) (p : MvPolynomial σ K) :
    DegreeMonomial σ d → K := fun i => p.coeff i.val

/-- Taking the homogeneous component first gives the same coefficient vector. -/
theorem coeffVector_homogeneousComponent {σ K : Type*} [CommSemiring K] (d : ℕ)
    (p : MvPolynomial σ K) : coeffVector d (homogeneousComponent d p) = coeffVector d p := by
  funext i
  simp only [coeffVector, coeff_homogeneousComponent, i.property, ite_true]

/-- Scalar extension on coefficient vectors is pointwise. -/
theorem coeffVector_map {σ K E : Type*} [CommSemiring K] [CommSemiring E] (d : ℕ)
    (h : K →+* E) (p : MvPolynomial σ K) :
    coeffVector d (map h p) = h ∘ coeffVector d p := by
  funext i
  exact coeff_map h _ _

/-- The affine Zariski closure, expressed as the common zero locus of all equations of a set. -/
def imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ q : MvPolynomial ι K, (∀ y ∈ S, eval y q = 0) → eval x q = 0}

/-- Agreement with the affine zero locus of the vanishing ideal. -/
theorem imageClosure_eq_zeroLocus {ι K : Type*} [Field K] (S : Set (ι → K)) :
    imageClosure S = zeroLocus K (vanishingIdeal K S) := rfl

/-- The set being approximated lies in its closure. -/
theorem subset_imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : S ⊆ imageClosure S :=
  fun _ hx _ hq => hq _ hx

/-- Enlarging the set of attainable outputs enlarges its closure. -/
theorem imageClosure_mono {ι K : Type*} [Field K] {S T : Set (ι → K)} (h : S ⊆ T) :
    imageClosure S ⊆ imageClosure T :=
  fun _ hx q hq => hx q fun y hy => hq y (h hy)

/-- Taking the closure twice has the same equations as taking it once. -/
theorem imageClosure_idem {ι K : Type*} [Field K] (S : Set (ι → K)) :
    imageClosure (imageClosure S) = imageClosure S :=
  Set.Subset.antisymm (fun _ hx q hq => hx q fun _ hy => hy q hq) (subset_imageClosure _)

/-- Polynomial maps send a point of a closure into the closure of the image. -/
theorem imageClosure_polynomial {ι κ K : Type*} [Field K] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ imageClosure S) (f : κ → MvPolynomial ι K) :
    (fun i => eval x (f i)) ∈ imageClosure ((fun y i => eval y (f i)) '' S) := by
  intro q hq
  have pullback (y : ι → K) : eval y (eval₂ C f q) = eval (fun i => eval y (f i)) q := by
    rw [eval_eval₂]
    have h : (eval y).comp C = RingHom.id K := by ext; simp
    rw [h, eval₂_id]
  rw [← pullback]
  exact hx _ fun y hy => (pullback y).trans (hq _ ⟨y, hy, rfl⟩)

/-- The set of degree-`d` vectors attained by circuits over `K` using at most `s` gates. -/
def circuitImage (K σ : Type*) [Field K] (d s : ℕ) : Set (DegreeMonomial σ d → K) :=
  {v | ∃ m ≤ s, ∃ c : VPVNP.Circuit K σ m, coeffVector d c.polynomial = v}

/-- Approximation in a given ambient field. For geometric border size the ambient field is
the algebraic closure of the original scalar field. -/
def geometricApprox {σ K : Type*} [Field K] (d s : ℕ) (p : MvPolynomial σ K) : Prop :=
  coeffVector d p ∈ imageClosure (circuitImage K σ d s)

/-- Section 2.1's approximation predicate over `F`. Both circuit labels and closure equations
are taken over `AlgebraicClosure F`. -/
def BorderApprox {σ F : Type*} [Field F] (d s : ℕ) (p : MvPolynomial σ F) : Prop :=
  geometricApprox d s (map (algebraMap F (AlgebraicClosure F)) p)

/-- More available gates preserve an approximation. -/
theorem geometricApprox_mono {σ K : Type*} [Field K] {d s t : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s p) (hst : s ≤ t) : geometricApprox d t p := by
  apply imageClosure_mono _ h
  rintro v ⟨m, hm, c, hc⟩
  exact ⟨m, hm.trans hst, c, hc⟩

/-- An exact formal output belongs to the geometric image at its circuit size. -/
theorem geometricApprox_circuitSize {σ K : Type*} [Field K] (d : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d (VPVNP.circuitSize p) p := by
  obtain ⟨c, hc⟩ := VPVNP.circuitSize_spec p
  exact subset_imageClosure _ ⟨_, le_rfl, c, congrArg (coeffVector d) hc⟩

/-- An exact circuit over the original field gives a geometric approximation at the same size. -/
theorem borderApprox_circuitSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (VPVNP.circuitSize p) p :=
  geometricApprox_mono (geometricApprox_circuitSize d _)
    (VPVNP.circuitSize_map_le (algebraMap F (AlgebraicClosure F)) p)

/-- The least gate count in the projected image closure of §2.1. For homogeneous inputs of
degree `d` this is the manuscript's degree-component border size. -/
noncomputable def borderSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) : ℕ := by
  classical
  exact Nat.find (show ∃ s, BorderApprox d s p from ⟨_, borderApprox_circuitSize d p⟩)

/-- A gate bound on the minimum is equivalent to the full image-closure condition. -/
theorem borderSize_le_iff {σ F : Type*} [Field F] {d s : ℕ} {p : MvPolynomial σ F} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => geometricApprox_mono h hm, fun h => ⟨s, le_rfl, h⟩⟩

/-- The minimum is attained as a closure condition. -/
theorem borderSize_spec {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (borderSize d p) p := borderSize_le_iff.mp le_rfl

/-- Degree-component border size is bounded above by exact circuit size. -/
theorem borderSize_le_circuitSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p ≤ VPVNP.circuitSize p :=
  borderSize_le_iff.mpr (borderApprox_circuitSize d p)

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseTable.lean
section

/-! # The integral coefficient map of Lemma 2.2

The same table describes every degree-`k + 1` coefficient, including monomials with
repeated variables. The number of states accommodates every shared circuit of size at
most the gate bound. Each coordinate is a sum of the parameter monomials of its parses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {V H : Type*} [Fintype V] [Fintype H]

/-- A full output coordinate of a universal integral grammar. -/
noncomputable def coordinate {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    MvPolynomial (GrammarLabel V H n) ℤ :=
  ((universalGrammar V H n).eval d h).coeff e

/-- Every coefficient polynomial has degree at most the number of nodes in its parses. -/
theorem coordinate_degree {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (coordinate d h e).totalDegree ≤ 2 * d.val + 1 :=
  (universalGrammar_coeff_isHomogeneous d h e).totalDegree_le

/-- Every parse with the requested leaf exponents contributes exactly its label monomial. -/
theorem coordinate_eq_sum {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    coordinate d h e =
      ∑ p : OrderedParse V H d.val,
        if (p.leaves.map (fun i => Finsupp.single i 1)).sum = e then
          monomial (histogram d h p) (1 : ℤ) else 0 := by
  classical
  rw [coordinate, eval_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul, list_prod_X_eq_monomial, coeff_monomial, universalGrammar_weight_eq_histogram]
  split_ifs <;> simp_all

/-- The coefficients count parses, so their absolute values sum to at most the number of
labelled parse trees. This gives the logarithmic coefficient norm bound in Lemma 2.2. -/
theorem coordinate_norm_le {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| ≤
      ((4 ^ d.val * Fintype.card H ^ (2 * d.val) * Fintype.card V ^ (d.val + 1) : ℕ) : ℤ) := by
  classical
  have hpos (a) : 0 ≤ (coordinate d h e).coeff a := by
    rw [coordinate_eq_sum, coeff_sum]
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> simp [coeff_monomial, apply_ite]
  have hval : (eval (fun _ => (1 : ℤ))) (coordinate d h e) =
      ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| := by
    simp [eval_eq, abs_of_nonneg (hpos _)]
  rw [← hval, coordinate_eq_sum, map_sum]
  calc
    _ ≤ ∑ _ : OrderedParse V H d.val, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs <;> simp [eval_monomial]
    _ ≤ _ := by simpa using (Int.ofNat_le.mpr (card_orderedParse_le V H d.val))

/-- Number of states for a table accepting circuits with at most `s` gates. -/
abbrev State (V : Type*) [Fintype V] (s : ℕ) := Fin (Fintype.card V + s + 1)

/-- The simultaneous polynomial map to all degree-`k + 1` coefficients. -/
noncomputable def table (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    MvPolynomial (GrammarLabel V (State V s) (k + 1)) ℤ :=
  coordinate (Fin.last k) (0 : State V s) e.val

/-- The table uses polynomially many parameters in the arity, size and output degree. -/
theorem parameter_count_le (V : Type*) [Fintype V] (k s : ℕ) :
    Fintype.card (GrammarLabel V (State V s) (k + 1)) ≤
      (Fintype.card V + s + 1) * Fintype.card V +
        (k + 1) ^ 2 * (Fintype.card V + s + 1) ^ 3 := by
  simpa only [State, Fintype.card_fin] using card_grammarLabel_le V (State V s) (k + 1)

/-- Every degree-component vector attainable with at most `s` gates has one simultaneous
parameter assignment to the universal table. This includes circuits with arbitrary constants. -/
theorem circuitImage_subset {K : Type*} [Field K] (V : Type*) [Fintype V] (k s : ℕ) :
    circuitImage K V (k + 1) s ⊆
      Set.range (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e)) := by
  rintro y ⟨m, hm, c, rfl⟩
  obtain ⟨g, hg⟩ := c.exists_parseGrammar_fin (k + 1) (Fintype.card V + s + 1) (by omega)
  refine ⟨g.labelValue, funext fun e => ?_⟩
  change g.specializeLabels (((universalGrammar V (State V s) (k+1)).eval (Fin.last k) 0).coeff e.val)
    = c.polynomial.coeff e.val
  rw [g.specialize_coefficient]
  have h : g.eval (Fin.last k) 0 = homogeneousComponent (k + 1) c.polynomial :=
    hg (Fin.last k)
  exact (congrArg (fun p : MvPolynomial V K => p.coeff e.val) h).trans
    (congrFun (coeffVector_homogeneousComponent (k + 1) c.polynomial) e)

/-- A border-size bound places the whole coefficient vector in the table's image closure. -/
theorem geometricApprox_mem_tableClosure {K : Type*} [Field K] (V : Type*) [Fintype V]
    {k s : ℕ} {p : MvPolynomial V K} (hp : geometricApprox (k + 1) s p) :
    coeffVector (k + 1) p ∈ imageClosure (Set.range
      (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e))) :=
  imageClosure_mono (circuitImage_subset V k s) hp

end ParseTable

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSubstitution.lean
section

/-!
# Substitution in the signed contraction

The two physical contractions in (11.1) have the same topology. A link has a
single summation index, a literal has its prescribed value, and a pin bit is
read at its prescribed processor position. The full degree-component table
is kept until the substitution into the query polynomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

/-- A physical bit position holds a literal, a bit from the extra pin field,
or a link shared with another processor. -/
inductive InputSlot (Pin Wire : Type*) where
  | literal (bit : Bool)
  | pin (index : Pin)
  | link (index : Wire)

/-- Read one physical input position for a fixed pin and link assignment. -/
def InputSlot.read {Pin Wire : Type*} (pins : Pin → Bool) (links : Wire → Bool) :
    InputSlot Pin Wire → Bool
  | .literal bit => bit
  | .pin i => pins i
  | .link i => links i

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] {n : ℕ}

/-- A link assignment and pin value address one coefficient of the full
degree-`n` table at each processor. -/
noncomputable def pairedQuery (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) (links : Wire → Bool) (proc : Proc) :
    DegreeMonomial (Fin n × Bool) n :=
  ⟨VPVNP.pairedExponent (fun j => (layout proc j).read pins links),
    by simp [VPVNP.pairedExponent, Finsupp.degree_single]⟩

/-- The integer live value `Z` includes the signs and the actual clock in
each processor's universal machine. -/
noncomputable def signedContraction (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) : ℤ :=
  ∑ links, ∏ proc, signedCount (fun j => (layout proc j).read pins links)

/-- Expanding each processor into its canonical choices recovers the signed
sum over the physical links and independent local machine paths. -/
theorem signedContraction_eq_paths (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) :
    signedContraction layout pins =
      ∑ links, ∑ w : Proc → Fin (n ^ 100) → Bool,
        ∏ proc, signedWitness (fun j => (layout proc j).read pins links) (w proc) := by
  simp only [signedContraction, signedCount_eq_sum_witnesses, Fintype.prod_sum]

/-- The live contraction is the evaluation of exactly the polynomial used
for substitution, at the coefficients of the signed universal family. -/
theorem live_eq_eval {K : Type*} [CommRing K]
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (Pstar n)))
        (queryPolynomial K (pairedQuery layout pins)) := by
  rw [eval_queryPolynomial]
  simp [signedContraction, coeffVector, pairedQuery, coeff_map]

/-- For each pin, compose its query polynomial with the universal integral
parse table and then take coefficients in the chosen characteristic. -/
noncomputable def substituted (K : Type*) [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    MvPolynomial
      (VPVNP.GrammarLabel (Fin (k + 1) × Bool) (ParseTable.State (Fin (k + 1) × Bool) s) (k + 1)) K :=
  ∑ links, ∏ proc,
    map (Int.castRingHom K) (ParseTable.table _ k s (pairedQuery layout pins links proc))

/-- Each processor contributes one coordinate of degree at most `2n−1`,
where `n=k+1`, before the links are summed. -/
theorem substituted_degree_le (K : Type*) [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    (substituted K k s layout pins).totalDegree ≤ Fintype.card Proc * (2*k+1) := by
  apply totalDegree_finsetSum_le
  intro links _
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _proc : Proc, (2*k+1) := by
      apply Finset.sum_le_sum
      intro proc _
      let f := ParseTable.table _ k s (pairedQuery layout pins links proc)
      have hmap : (map (Int.castRingHom K) f).totalDegree ≤ f.totalDegree :=
        Finset.sup_mono (support_map_subset _ _)
      exact hmap.trans (ParseTable.coordinate_degree ..)
    _ = _ := by simp

/-- The bound `L = R h (2^b−1)` chosen in Section 11 covers each full row
polynomial using the prescribed exponent width. -/
theorem substituted_degree_budget (K : Type*) [CommRing K] (k s r R h : ℕ) (hh : 1 ≤ h)
    (layout : (Fin R × Fin r) → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    (substituted K k s layout pins).totalDegree ≤
      R * h * (2 ^ Nat.clog 2 (r * (2*k+1) + 1) - 1) := by
  apply (substituted_degree_le ..).trans
  have hclog := Nat.le_pow_clog (by decide : 1 < 2) (r * (2*k+1) + 1)
  have hw : r * (2*k+1) ≤ 2 ^ Nat.clog 2 (r * (2*k+1) + 1) - 1 := by omega
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
  exact (Nat.mul_le_mul_left _ hw).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh))

/-- Evaluating a substituted contraction at one assignment of the table
parameters gives the evaluation of its query polynomial on the table output. -/
theorem eval_substituted {K : Type*} [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (v : VPVNP.GrammarLabel (Fin (k + 1) × Bool)
      (ParseTable.State (Fin (k + 1) × Bool) s) (k + 1) → K) :
    eval v (substituted K k s layout pins) =
      eval (fun e => eval₂ (Int.castRingHom K) v (ParseTable.table _ k s e))
        (queryPolynomial K (pairedQuery layout pins)) := by
  simp only [substituted, map_sum, map_prod, eval_map, eval_queryPolynomial]

/-- If the signed polynomial is in the border image, all live pin values
belong *jointly* to the closure of the substituted contractions. One common
parameter assignment supplies every coordinate of that image. -/
theorem live_mem_substitutedClosure {K : Type*} [Field K] {k s : ℕ}
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire)
    (h : geometricApprox (k + 1) s (map (Int.castRingHom K) (Pstar (k + 1)))) :
    (fun pins => (signedContraction layout pins : K)) ∈
      imageClosure (Set.range (fun v pins => eval v (substituted K k s layout pins))) := by
  have htable := ParseTable.geometricApprox_mem_tableClosure _ h
  have hjoint := imageClosure_polynomial htable
    (fun pins => queryPolynomial K (pairedQuery layout pins))
  simp_rw [← live_eq_eval] at hjoint
  apply imageClosure_mono _ hjoint
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨v, funext (eval_substituted k s layout · v)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingSpan.lean
section

/-!
# Tensor powers at a point in a Zariski closure

Lemma 3.3 expresses a power of a limiting tensor as an exact linear combination of
powers of attainable tensors. The bound on the number of terms counts multisets of
coordinates. It requires neither a division by a factorial nor an infinite base field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial
open scoped BigOperators

variable {ι K : Type*} [Field K]

/-- The coordinates of the ordered tensor power of a vector in a product basis. -/
def coordinatePower (t : ℕ) (x : ι → K) (w : Fin t → ι) : K :=
  ∏ i, x (w i)

/-- Each coordinate of the tensor-power map is a monomial. -/
theorem coordinatePower_eval (t : ℕ) (x : ι → K) (w : Fin t → ι) :
    eval x (∏ i, (X (w i) : MvPolynomial ι K)) = coordinatePower t x w := by
  simp [coordinatePower]

variable [Fintype ι]

/-- A linear functional on a finite coordinate space is represented by a linear polynomial. -/
private theorem polynomial_of_linear (f : (ι → K) →ₗ[K] K) :
    ∃ q : MvPolynomial ι K, ∀ x : ι → K, eval x q = f x := by
  classical
  refine ⟨∑ i, X i * C (f (Pi.single i 1)), fun x => ?_⟩
  simp only [map_sum, map_mul, eval_X, eval_C]
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul']
  simp

/-- Linear equations cut out the span of any subset of a finite coordinate space. -/
theorem imageClosure_subset_span (S : Set (ι → K)) :
    imageClosure S ⊆ (Submodule.span K S : Set (ι → K)) := by
  intro x hx
  by_contra h
  obtain ⟨f, hfx, hS⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨q, hq⟩ := polynomial_of_linear f
  exact hfx ((hq x).symm.trans (hx q fun y hy =>
    (hq y).trans (hS (Submodule.subset_span hy))))

/-- All powers of a point in the closure lie in the span of actual powers, even in
positive characteristic. -/
theorem coordinatePower_mem_span {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ imageClosure S) (t : ℕ) :
    coordinatePower t x ∈ Submodule.span K (coordinatePower t '' S) := by
  classical
  apply imageClosure_subset_span
  simpa only [coordinatePower_eval] using
    imageClosure_polynomial hx (fun w : Fin t → ι => ∏ i, X (w i))

/-- The dimension of the span of actual powers is bounded by the number of degree-`t`
monomials in the ambient coordinates. -/
theorem finrank_powerSpan_le (S : Set (ι → K)) (t : ℕ) :
    Module.finrank K (Submodule.span K (coordinatePower t '' S)) ≤
      (Fintype.card ι + t - 1).choose t := by
  classical
  let wordMultiset (w : Fin t → ι) : Sym ι t := ⟨List.ofFn w, by simp⟩
  let lift := LinearMap.funLeft K K wordMultiset
  have h : Submodule.span K (coordinatePower t '' S) ≤ LinearMap.range lift := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    refine ⟨fun m : Sym ι t => (m.val.map x).prod, ?_⟩
    funext w
    change ((↑(List.ofFn w) : Multiset ι).map x).prod = ∏ i, x (w i)
    simp [Function.comp_def, Fin.prod_ofFn]
  calc
    _ ≤ Module.finrank K (LinearMap.range lift) := Submodule.finrank_mono h
    _ ≤ Module.finrank K (Sym ι t → K) := lift.finrank_range_le
    _ = _ := (Module.finrank_pi K).trans (Sym.card_sym_eq_choose t)

/-- Choose a basis from the attainable powers, and express the limiting power in that basis. -/
theorem coordinatePower_interpolate {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ imageClosure S) (t : ℕ) :
    ∃ b ≤ (Fintype.card ι + t - 1).choose t, ∃ a : Fin b → ι → K, ∃ c : Fin b → K,
      (∀ i, a i ∈ S) ∧ coordinatePower t x = ∑ i, c i • coordinatePower t (a i) := by
  classical
  obtain ⟨f, hf, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (coordinatePower t '' S)
  choose a ha he using hf
  have h := coordinatePower_mem_span hx t
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun K] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨_, finrank_powerSpan_le S t, a, c, ha, ?_⟩
  simpa only [he] using hc.symm

/-- Expanding the attainable sums in Lemma 3.3 gives at most
`choose(v + t - 1, t) * L ^ t` ordinary product terms. Each outer index selects
an actual parameter assignment and each inner word selects its `t` network factors. -/
theorem interpolate_network_sums {α : Type*} {L : ℕ} (term : α → Fin L → ι → K)
    {x : ι → K} (hx : x ∈ imageClosure (Set.range fun p => ∑ i, term p i)) (t : ℕ) :
    ∃ b ≤ (Fintype.card ι + t - 1).choose t, ∃ p : Fin b → α, ∃ c : Fin b → K,
      ∀ w : Fin t → ι, coordinatePower t x w =
        ∑ i, ∑ word : Fin t → Fin L, c i * ∏ j, term (p i) (word j) (w j) := by
  classical
  obtain ⟨b, hb, a, c, ha, hsum⟩ := coordinatePower_interpolate hx t
  choose p hp using ha
  refine ⟨b, hb, p, c, fun w => ?_⟩
  have hw := congrFun hsum w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinatePower, ← hp] at hw
  simpa only [coordinatePower, Finset.sum_apply, Fintype.prod_sum, Finset.mul_sum] using hw

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchWeights.lean
section

/-! # Binary parameter factors for a batch of coefficient queries

In Lemma 2.3 each parameter has one unary factor per count bit for the entire
batch. Sorting and checking the records must preserve the multiplicities in the
sum below. No parameter value is copied once per occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

/-- The contribution of the low `w` bits of a natural number to its binary value. -/
private theorem low_sum (a w : ℕ) :
    (∑ j ∈ Finset.range w, if a.testBit j then 2 ^ j else 0) = a % 2^w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have expand := Nat.mod_add_div (a % (2^w * 2)) (2^w)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at expand
    have bound := Nat.mod_lt (a / 2^w) (by decide : 0 < 2)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases he : a / 2^w % 2 = 1
    · simpa [he] using expand
    · have hz : a / 2^w % 2 = 0 := by omega
      simpa [hz] using expand

/-- The product of unary weights for a fixed parameter reads exactly its count. -/
theorem prod_unary {R : Type*} [CommMonoid R] (z : R) {w a : ℕ} (ha : a < 2 ^ w) :
    (∏ j : Fin w, if a.testBit j.val then z ^ (2 ^ j.val) else 1) = z ^ a := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if a.testBit j then z ^ (2^j) else 1)]
  convert (Finset.prod_pow_eq_pow_sum (Finset.range w)
    (fun j => if a.testBit j then 2^j else 0) z) using 1
  · apply Finset.prod_congr rfl
    intro j _
    split <;> simp
  · rw [low_sum, Nat.mod_eq_of_lt ha]

variable {H : Type*} [Fintype H] {m n r : ℕ}

/-- Histogram of the parameter uses in the whole ordered batch. -/
noncomputable def counts (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) : GrammarLabel (Fin m × Bool) H n →₀ ℕ :=
  ∑ i, histogram d h (p i).1

/-- No count exceeds the total number of parse nodes in the batch. -/
theorem count_le (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) (j : GrammarLabel (Fin m × Bool) H n) :
    counts d h x p j ≤ r * (2*d.val + 1) := by
  classical
  rw [counts, Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ _ : Fin r, (2*d.val + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← histogram_sum d h (p i).1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = _ := by simp

/-- Multiplying full-batch query polynomials and expanding gives one monomial for each
ordered tuple of valid parses, with its original multiplicity. -/
theorem product_eq_sum (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), monomial (counts d h x p) (1 : ℤ) := by
  classical
  simp only [labelQuery_eq_sum_histogram, Fintype.prod_sum, counts, monomial_sum_one]

/-- Lemma 2.3's parameter weights: each pair of a parameter and count bit appears at a
single fixed position, irrespective of how many occurrences chose that parameter. -/
theorem product_eq_binary_weights (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    let w := Nat.clog 2 (r * (2*d.val + 1) + 1)
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), ∏ j : GrammarLabel (Fin m × Bool) H n, ∏ b : Fin w,
        if (counts d h x p j).testBit b.val then
          (X j : MvPolynomial _ ℤ) ^ (2 ^ b.val) else 1 := by
  classical
  dsimp only
  rw [product_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun j _ => (prod_unary _ ?_).symm
  exact (Nat.lt_succ_of_le (count_le d h x p j)).trans_le (Nat.le_pow_clog (by decide) _)

end ParseBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchSpecializationRelations.lean
section

/-!
# The finite matrix of polynomial relations

In Lemma 9.1 the rows record the coefficients of bounded-degree monomials after
substitution by a polynomial map. A point in the image closure gives a row
expression for its monomial evaluations over the field of definition. Conversely
a row expression after reduction kills every bounded-degree relation, including
relations whose coefficients belong to an extension of the residue field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- Exponent vectors of monomials of total degree at most `D`. -/
def BoundedMonomial (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}

noncomputable instance {σ : Type*} [Finite σ] (D : ℕ) : Fintype (BoundedMonomial σ D) :=
  (Finsupp.finite_of_degree_le (σ := σ) D).fintype

/-- The substitution matrix of Lemma 9.1 with every monomial of degree at most `D`
as a column and every parameter monomial of degree at most `d * D` as a row. -/
noncomputable def relationMatrix {ι σ R : Type*} [CommSemiring R]
    (Y : ι → MvPolynomial σ R) (d D : ℕ) :
    Matrix (BoundedMonomial σ (d * D)) (BoundedMonomial ι D) R :=
  fun a b => (b.val.prod fun i e => Y i ^ e).coeff a.val

/-- Monomial evaluations at the proposed point of the image closure. -/
noncomputable def pointRow {ι R : Type*} [CommSemiring R] (c : ι → R) (D : ℕ) :
    BoundedMonomial ι D → R := fun b => b.val.prod fun i e => c i ^ e

/-- The polynomial image as a set of points in affine space. -/
def polynomialImage {ι σ K : Type*} [CommSemiring K] (Y : ι → MvPolynomial σ K) :
    Set (ι → K) := Set.range fun x : σ → K => fun i => eval x (Y i)

/-- Row expressions commute with reduction of coefficients and with field extension. -/
theorem map_rowExpression {m n R S : Type*} [Fintype m] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {A : Matrix m n R} {w : m → R} {u : n → R}
    (hw : w ᵥ* A = u) : (f ∘ w) ᵥ* A.map f = f ∘ u := by
  funext j
  exact (f.map_vecMul A w j).symm.trans (congrArg f (congrFun hw j))

/-- Substitution followed by coefficient reduction gives the reduced matrix. -/
theorem relationMatrix_map {ι σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (Y : ι → MvPolynomial σ R) (d D : ℕ) :
    relationMatrix (fun i => map f (Y i)) d D = (relationMatrix Y d D).map f := by
  ext a b
  simp only [relationMatrix, Matrix.map_apply, Finsupp.prod]
  rw [← coeff_map, map_prod]
  simp only [map_pow]

/-- Reduction of the evaluation point gives the reduced row of monomial values. -/
theorem pointRow_map {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (c : ι → R) (D : ℕ) :
    pointRow (f ∘ c) D = f ∘ pointRow c D := by
  funext b
  simp [pointRow, Finsupp.prod, map_prod]

/-- The annihilator of the kernel is the row space, written using explicit row weights. -/
theorem rowExpression_iff {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    (A : Matrix m n K) (u : n → K) :
    (∃ w : m → K, w ᵥ* A = u) ↔ ∀ v : n → K, A *ᵥ v = 0 → u ⬝ᵥ v = 0 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ v hv
    rw [← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
  · intro h
    let φ : (n → K) →ₗ[K] K := ∑ i, u i • LinearMap.proj i
    have hφ (v : n → K) : φ v = u ⬝ᵥ v := by
      simp [φ, dotProduct, LinearMap.sum_apply]
    have hm : φ ∈ LinearMap.range A.mulVecLin.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun v hv => (hφ v).trans (h v hv)
    obtain ⟨ψ, hψ⟩ := hm
    let w (i : m) := ψ (fun j => if i = j then 1 else 0)
    refine ⟨w, ?_⟩
    funext j
    have he := DFunLike.congr_fun hψ (Pi.single j 1)
    change ψ (A *ᵥ Pi.single j 1) = φ (Pi.single j 1) at he
    rw [Matrix.mulVec_single_one, hφ, dotProduct_single_one] at he
    rw [LinearMap.pi_apply_eq_sum_univ] at he
    simpa only [Matrix.vecMul, dotProduct, w, smul_eq_mul, Matrix.col_apply, mul_comm] using he

private noncomputable def equation {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (v : BoundedMonomial ι D → K) : MvPolynomial ι K :=
  ∑ b, monomial b.val (v b)

private theorem equation_eval {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (c : ι → K) (v : BoundedMonomial ι D → K) :
    eval c (equation v) = pointRow c D ⬝ᵥ v := by
  simp only [equation, map_sum, eval_monomial, pointRow, dotProduct, mul_comm]

private theorem equation_aeval {ι σ K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (Y : ι → MvPolynomial σ K) (v : BoundedMonomial ι D → K) :
    aeval Y (equation v) = ∑ b, v b • (b.val.prod fun i e => Y i ^ e) := by
  simp only [equation, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]

private theorem equation_coeff {ι σ K : Type*} [Finite ι] [CommSemiring K] (d D : ℕ)
    (Y : ι → MvPolynomial σ K) (v : BoundedMonomial ι D → K) (a : BoundedMonomial σ (d * D)) :
    (aeval Y (equation v)).coeff a.val = (relationMatrix Y d D *ᵥ v) a := by
  simp only [equation_aeval, coeff_sum, coeff_smul, smul_eq_mul, relationMatrix, Matrix.mulVec,
    dotProduct, mul_comm]

private theorem equation_aeval_degree {ι σ K : Type*} [Finite ι] [CommSemiring K] {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (v : BoundedMonomial ι D → K) :
    (aeval Y (equation v)).totalDegree ≤ d * D := by
  rw [equation_aeval]
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_smul_le _ _).trans
  calc
    _ ≤ ∑ i ∈ b.val.support, (Y i ^ b.val i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ b.val.support, b.val i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hY i))
    _ ≤ d * D := by
      rw [← Finset.sum_mul, Nat.mul_comm d D]
      exact Nat.mul_le_mul_right _ b.property

private theorem substitution_eq_zero_iff {ι σ K : Type*} [Finite ι] [CommSemiring K] {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (v : BoundedMonomial ι D → K) :
    aeval Y (equation v) = 0 ↔ relationMatrix Y d D *ᵥ v = 0 := by
  constructor
  · intro he
    funext a
    rw [← equation_coeff, he]
    rfl
  · intro hm
    apply MvPolynomial.ext
    intro a
    by_cases h : a ∈ (aeval Y (equation v)).support
    · have ha := (le_totalDegree h).trans (equation_aeval_degree Y hY v)
      exact (equation_coeff d D Y v ⟨a, ha⟩).trans (congrFun hm ⟨a, ha⟩)
    · exact notMem_support_iff.mp h

private theorem equation_of_coeff {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (q : MvPolynomial ι K) (hq : q.totalDegree ≤ D) :
    equation (fun b : BoundedMonomial ι D => q.coeff b.val) = q := by
  classical
  apply MvPolynomial.ext
  intro a
  rw [equation, coeff_sum]
  by_cases h : a.degree ≤ D
  · let b : BoundedMonomial ι D := ⟨a, h⟩
    have he (i : BoundedMonomial ι D) : i.val = a ↔ i = b :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [coeff_monomial, he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · have he (i : BoundedMonomial ι D) : i.val ≠ a := fun hi => h (hi ▸ i.property)
    simp only [coeff_monomial, he, ite_false, Finset.sum_const_zero]
    exact (notMem_support_iff.mp (fun ha => h ((le_totalDegree ha).trans hq))).symm

private theorem eval_substitute {ι σ K : Type*} [CommSemiring K]
    (Y : ι → MvPolynomial σ K) (q : MvPolynomial ι K) (x : σ → K) :
    eval x (aeval Y q) = eval (fun i => eval x (Y i)) q := by
  change eval x (eval₂ C Y q) = _
  rw [eval_eval₂]
  have he : (eval x).comp C = RingHom.id K := by ext; simp
  rw [he, eval₂_id]

/-- Over an infinite field, equations on the image are exactly the kernel of
formal polynomial substitution. -/
theorem vanishes_on_polynomialImage_iff {ι σ K : Type*} [Field K] [Infinite K]
    (Y : ι → MvPolynomial σ K) (q : MvPolynomial ι K) :
    (∀ y ∈ polynomialImage Y, eval y q = 0) ↔ aeval Y q = 0 := by
  constructor
  · intro hv
    apply MvPolynomial.funext
    intro x
    rw [eval_substitute, hv _ ⟨x, rfl⟩, map_zero]
  · rintro hv _ ⟨x, rfl⟩
    rw [← eval_substitute, hv, map_zero]

/-- Relabeling the parameters of a polynomial map leaves its image fixed. -/
theorem polynomialImage_rename {ι σ τ K : Type*} [CommSemiring K]
    (e : σ ≃ τ) (Y : ι → MvPolynomial σ K) :
    polynomialImage (fun i => rename e (Y i)) = polynomialImage Y := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ∘ e, funext fun i => (eval_rename e x (Y i)).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x ∘ e.symm, funext fun i => ?_⟩
    change eval (x ∘ e.symm) (rename e (Y i)) = eval x (Y i)
    rw [eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- An actual affine image-closure point satisfies the row criterion at every degree cutoff. -/
theorem rowExpression_of_mem_imageClosure {ι σ K : Type*} [Finite ι] [Finite σ] [Field K]
    {d : ℕ} (D : ℕ) (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (c : ι → K) (hc : c ∈ imageClosure (polynomialImage Y)) :
    ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D := by
  apply (rowExpression_iff _ _).2
  intro v hv
  rw [← equation_eval]
  apply hc
  rintro _ ⟨x, rfl⟩
  rw [← eval_substitute, (substitution_eq_zero_iff Y hY v).2 hv, map_zero]

/-- Over an infinite field every bounded-degree equation vanishing on the polynomial
image vanishes at a point whose monomial values have a row expression. -/
theorem vanishes_of_rowExpression {ι σ K : Type*} [Finite ι] [Finite σ] [Field K] [Infinite K]
    {d D : ℕ} (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hr : ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D)
    (q : MvPolynomial ι K) (hq : q.totalDegree ≤ D)
    (hvan : ∀ y ∈ polynomialImage Y, eval y q = 0) : eval c q = 0 := by
  let v (b : BoundedMonomial ι D) := q.coeff b.val
  have he : equation v = q := equation_of_coeff q hq
  have hzero := (vanishes_on_polynomialImage_iff Y q).1 hvan
  rw [← he, equation_eval]
  apply (rowExpression_iff _ _).1 hr
  funext a
  rw [← equation_coeff, he, hzero]
  rfl

/-- The row expression can be chosen in the field of definition even when the
image-closure hypothesis is given over its algebraic closure or another field extension. -/
theorem rowExpression_of_mem_imageClosure_extension {ι σ K E : Type*}
    [Finite ι] [Finite σ] [Field K] [Field E] (f : K →+* E) {d : ℕ} (D : ℕ)
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (c : ι → K)
    (hc : f ∘ c ∈ imageClosure (polynomialImage (fun i => map f (Y i)))) :
    ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D := by
  have hg (i : ι) : (map f (Y i)).totalDegree ≤ d :=
    (Finset.sup_mono (support_map_subset f (Y i))).trans (hY i)
  have he := rowExpression_of_mem_imageClosure D _ hg _ hc
  rw [relationMatrix_map, pointRow_map] at he
  apply (rowExpression_iff _ _).2
  intro v hv
  have hm : (relationMatrix Y d D).map f *ᵥ (f ∘ v) = 0 := by
    funext a
    rw [← f.map_mulVec, hv]
    exact f.map_zero
  apply f.injective
  rw [f.map_dotProduct, f.map_zero]
  exact (rowExpression_iff _ _).1 he _ hm

/-- A residue-field row expression implies vanishing of every bounded-degree
image equation over any infinite extension, including the algebraic closure. -/
theorem vanishes_of_rowExpression_extension {ι σ K E : Type*}
    [Finite ι] [Finite σ] [Field K] [Field E] [Infinite E] (f : K →+* E) {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hr : ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D)
    (q : MvPolynomial ι E) (hq : q.totalDegree ≤ D)
    (hvan : ∀ y ∈ polynomialImage (fun i => map f (Y i)), eval y q = 0) :
    eval (f ∘ c) q = 0 := by
  obtain ⟨w, hw⟩ := hr
  apply vanishes_of_rowExpression (d := d) (D := D) _ _ _ q hq hvan
  rw [relationMatrix_map, pointRow_map]
  exact ⟨f ∘ w, map_rowExpression f hw⟩

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchSpecializationHeight.lean
section

/-!
# Size of the coefficient matrix in characteristic-zero specialization

For Lemma 9.1 the number of columns may be enormous. The number of parameter
monomials and the coefficient height of each substituted monomial control the
maximal minor, independently of the number of columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial

variable {σ ι : Type*}

/-- Sum of the absolute values of all integer coefficients. -/
noncomputable def coefficientNorm (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ p.support, (p.coeff a).natAbs

/-- Compatibility with the integer coefficient sum in the universal parse table. -/
theorem intCast_coefficientNorm (p : MvPolynomial σ ℤ) :
    (coefficientNorm p : ℤ) = ∑ a ∈ p.support, |p.coeff a| := by
  simp [coefficientNorm]

private theorem partial_norm_le (s : Finset (σ →₀ ℕ)) (p : MvPolynomial σ ℤ) :
    ∑ a ∈ s, (p.coeff a).natAbs ≤ coefficientNorm p := by
  classical
  calc
    _ = ∑ a ∈ s ∩ p.support, (p.coeff a).natAbs := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro a ha hn
      have h : a ∉ p.support := fun hs => hn (Finset.mem_inter.mpr ⟨ha, hs⟩)
      simp [notMem_support_iff.mp h]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.inter_subset_right)

/-- Each coefficient is bounded by the coefficient norm, including exponents
outside the support. -/
theorem natAbs_coeff_le_norm (p : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ coefficientNorm p := by
  classical
  simpa only [Finset.sum_singleton] using partial_norm_le {a} p

private theorem norm_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coefficientNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficientNorm (f i) := by
  let t := (∑ i ∈ s, f i).support
  calc
    coefficientNorm (∑ i ∈ s, f i) = ∑ a ∈ t, (∑ i ∈ s, (f i).coeff a).natAbs := by
      simp only [coefficientNorm, t, coeff_sum]
    _ ≤ ∑ a ∈ t, ∑ i ∈ s, ((f i).coeff a).natAbs :=
      Finset.sum_le_sum fun _ _ => Int.natAbs_sum_le _ _
    _ = ∑ i ∈ s, ∑ a ∈ t, ((f i).coeff a).natAbs := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun _ _ => partial_norm_le _ _

private theorem norm_monomial (a : σ →₀ ℕ) (z : ℤ) :
    coefficientNorm (monomial a z) = z.natAbs := by
  classical
  by_cases h : z = 0 <;> simp [coefficientNorm, support_monomial, coeff_monomial, h]

/-- Submultiplicativity of the integral coefficient norm. Each pair of source
monomials contributes at most its product of absolute coefficients. -/
theorem coefficientNorm_mul_le (p q : MvPolynomial σ ℤ) :
    coefficientNorm (p * q) ≤ coefficientNorm p * coefficientNorm q := by
  classical
  have hex : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    exact Finset.sum_comm
  rw [hex]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
        coefficientNorm (monomial (a + b) (p.coeff a * q.coeff b)) :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = _ := by
      simp only [norm_monomial, Int.natAbs_mul]
      simp only [coefficientNorm, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem norm_one : coefficientNorm (1 : MvPolynomial σ ℤ) = 1 :=
  norm_monomial (0 : σ →₀ ℕ) 1

private theorem norm_pow_le (p : MvPolynomial σ ℤ) (e : ℕ) :
    coefficientNorm (p ^ e) ≤ coefficientNorm p ^ e := by
  induction e with
  | zero => simp [norm_one]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (coefficientNorm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem norm_prod_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coefficientNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coefficientNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_one]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (coefficientNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- An entry of the substitution matrix needs at most the degree bound times
the number of bits bounding the coefficient norm of a coordinate. -/
theorem relationMatrix_entry_bound (Y : ι → MvPolynomial σ ℤ) (d D b : ℕ)
    (hY : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (a : BoundedMonomial σ (d * D)) (u : BoundedMonomial ι D) :
    ((relationMatrix Y d D) a u).natAbs ≤ 2 ^ (b * D) := by
  calc
    _ ≤ _ := natAbs_coeff_le_norm _ _
    _ ≤ _ := norm_prod_le u.val.support _
    _ ≤ ∏ i ∈ u.val.support, (2 ^ b) ^ u.val i :=
      Finset.prod_le_prod fun i _ =>
        (norm_pow_le _ _).trans (Nat.pow_le_pow_left (hY i) _)
    _ = 2 ^ (b * u.val.degree) := by
      rw [pow_mul, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b u.property)

/-- Exact count by grouping exponent vectors by total degree and applying
stars and bars in each degree. -/
theorem card_boundedMonomial (σ : Type*) [Fintype σ] (D : ℕ) :
    Fintype.card (BoundedMonomial σ D) = (D + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let deg (a : BoundedMonomial σ D) : Fin (D + 1) := ⟨a.val.degree, Nat.lt_succ_of_le a.property⟩
  have fiber (i : Fin (D + 1)) :
      Fintype.card {a : BoundedMonomial σ D // deg a = i} =
        (Fintype.card σ).multichoose i.val := by
    let eqv : {a : BoundedMonomial σ D // deg a = i} ≃
        ((Finset.univ : Finset σ).finsuppAntidiag i.val) :=
      { toFun := fun a => ⟨a.val.val, Finset.mem_finsuppAntidiag.mpr
          ⟨(Finsupp.degree_eq_sum _).symm.trans (congrArg Fin.val a.property), Finset.subset_univ _⟩⟩
        invFun := fun a => by
          have hd : a.val.degree = i.val :=
            (Finsupp.degree_eq_sum _).trans (Finset.mem_finsuppAntidiag.mp a.property).1
          exact ⟨⟨a.val, hd.le.trans (Nat.le_of_lt_succ i.isLt)⟩, Fin.ext hd⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
      using Fintype.card_congr eqv
  calc
    _ = ∑ i, Fintype.card {a : BoundedMonomial σ D // deg a = i} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv deg).symm
    _ = ∑ i : Fin (D + 1), (Fintype.card σ).multichoose i.val :=
      Finset.sum_congr rfl fun i _ => fiber i
    _ = _ := by rw [Fin.sum_univ_eq_sum_range ((Fintype.card σ).multichoose), Nat.sum_range_multichoose]

/-- The row index injects into the box of exponents in `0,…,D`. -/
theorem card_boundedMonomial_le (σ : Type*) [Fintype σ] (D : ℕ) :
    Fintype.card (BoundedMonomial σ D) ≤ (D + 1) ^ Fintype.card σ := by
  classical
  let f (a : BoundedMonomial σ D) (i : σ) : Fin (D + 1) :=
    ⟨a.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i a.val).trans a.property)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- A single-exponential bound for the number of rows, with an explicit binary
exponent. The target coordinate count does not enter this estimate. -/
theorem relationMatrix_row_bound (σ : Type*) [Fintype σ] (d D : ℕ) :
    Fintype.card (BoundedMonomial σ (d * D)) ≤
      2 ^ (Nat.clog 2 (d * D + 1) * Fintype.card σ) := by
  rw [pow_mul]
  exact (card_boundedMonomial_le _ _).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurvePlace.lean
section

/-!
# Simultaneous specialization of all output coefficients

For a polynomial table over an infinite field, membership in its affine image
closure is equivalent to simultaneous specialization in one valuation ring of
the field of rational functions in the parameters. The valuation is allowed to
have arbitrary rank. Section 9.2 additionally needs a one-dimensional branch
of bounded degree for the residue algorithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A point satisfying all relations on a subring of a field has a valuation
ring in that field taking its vanishing ideal into the maximal ideal. -/
theorem valuationRing_of_kernel_le {R K L : Type*} [CommRing R] [Field K] [Field L]
    (f : R →+* L) (g : R →+* K) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ V : ValuationSubring L, f.range ≤ V.toSubring ∧
      ∀ r : R, g r = 0 → f r ∈ V.nonunits := by
  let specialization : f.range →+* K :=
    (Ideal.Quotient.lift (RingHom.ker f) g (fun r hr => h hr)).comp
      f.quotientKerEquivRange.symm.toRingHom
  have apply_specialization (r : R) : specialization (f.rangeRestrict r) = g r := by
    change (Ideal.Quotient.lift (RingHom.ker f) g (fun _ hr => h hr))
      (f.quotientKerEquivRange.symm (f.rangeRestrict r)) = g r
    have he : f.quotientKerEquivRange (Ideal.Quotient.mk (RingHom.ker f) r) = f.rangeRestrict r :=
      rfl
    rw [← he, RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker specialization) (RingHom.ker_ne_top specialization)
  refine ⟨V, hV, fun r hr => hm ⟨f.rangeRestrict r, ?_, rfl⟩⟩
  exact (apply_specialization r).trans hr

/-- Generic parameters in their rational function field. -/
abbrev ParameterField (σ K : Type*) [Field K] := FractionRing (MvPolynomial σ K)

/-- Inclusion of the polynomial table entries into the parameter field. -/
noncomputable def genericTable {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K) :
    MvPolynomial ι K →+* ParameterField σ K :=
  (algebraMap _ _).comp (eval₂Hom C Y)

private theorem eval_table {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (a : σ → K) (q : MvPolynomial ι K) :
    eval a (eval₂Hom C Y q) = eval (fun i => eval a (Y i)) q := by
  change eval a (eval₂ C Y q) = _
  rw [eval_eval₂]
  have h : (eval a).comp C = RingHom.id K := by ext; simp
  rw [h, eval₂_id]

/-- The valuative characterization of polynomial image closure. All polynomials
in the outputs are regular at the same place, with the residue given by their
evaluation at the prescribed coefficient vector. -/
theorem mem_imageClosure_iff_valuation {σ ι K : Type*} [Field K] [Infinite K]
    (Y : ι → MvPolynomial σ K) (c : ι → K) :
    c ∈ imageClosure (Set.range (fun a : σ → K => fun i => eval a (Y i))) ↔
      ∃ V : ValuationSubring (ParameterField σ K), (genericTable Y).range ≤ V.toSubring ∧
        ∀ q : MvPolynomial ι K,
          genericTable Y q - genericTable Y (C (eval c q)) ∈ V.nonunits := by
  let inc := algebraMap (MvPolynomial σ K) (ParameterField σ K)
  have hi : Function.Injective inc := IsFractionRing.injective _ _
  constructor
  · intro hc
    have hker : RingHom.ker (genericTable Y) ≤ RingHom.ker (eval c) := by
      intro q hq
      change eval c q = 0
      apply hc q
      rintro _ ⟨a, rfl⟩
      rw [← eval_table]
      change inc (eval₂Hom C Y q) = 0 at hq
      have h : eval₂Hom C Y q = 0 := hi (hq.trans (map_zero inc).symm)
      rw [h, map_zero]
    obtain ⟨V, hV, hres⟩ := valuationRing_of_kernel_le (genericTable Y) (eval c) hker
    refine ⟨V, hV, fun q => ?_⟩
    rw [← map_sub]
    exact hres (q - C (eval c q)) (by simp)
  · rintro ⟨V, _, hres⟩ q hq
    have hz : eval₂Hom C Y q = 0 := MvPolynomial.funext fun a => by
      rw [map_zero, eval_table]
      exact hq _ ⟨a, rfl⟩
    by_contra h
    let u := C (eval c q)⁻¹ * q
    have hu : eval c u = 1 := by simp [u, h]
    have hgu : genericTable Y u = 0 := by
      change inc (eval₂Hom C Y (C (eval c q)⁻¹ * q)) = 0
      rw [map_mul, hz, mul_zero, map_zero]
    have hm := hres u
    rw [hu, map_one, hgu, zero_sub] at hm
    have h1 : (1 : ParameterField σ K) ∈ V.nonunits := by simpa using V.nonunits.neg_mem hm
    simp [ValuationSubring.mem_nonunits_iff] at h1

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchGraph.lean
section

/-!
# A finite parameter chart above each boundary value

Proposition 9.2 closes the graph of the coefficient map in projective parameter space
times affine output space. The valuative description yields its nonempty fiber over a
boundary value directly. Choose a largest homogeneous parameter in the valuation and
divide all homogeneous coordinates by it. The resulting chart entries and all outputs
lie in the same valuation ring. The residue point gives a proper ideal of the graph,
and the Nullstellensatz supplies a point of this fiber over the original closed field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Homogeneous coordinates of the generic point of parameter space. -/
noncomputable def homogeneousParameters (σ K : Type*) [Field K] :
    Option σ → ParameterField σ K :=
  fun j => j.elim 1 (fun i => algebraMap _ _ (X i : MvPolynomial σ K))

/-- The chart of the graph is defined by all relations on the ratios of homogeneous
parameters and the generic coefficient outputs. One chart coordinate is identically one. -/
noncomputable def graphChartMap {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : MvPolynomial (Option σ ⊕ ι) K →+* ParameterField σ K :=
  eval₂Hom ((genericTable Y).comp C)
    (Sum.elim (fun j => homogeneousParameters σ K j / homogeneousParameters σ K k)
      (fun i => genericTable Y (X i)))

/-- A valuation chooses a standard projective chart in which all parameters are regular. -/
theorem exists_chart_in_valuation {σ L : Type*} [Finite σ] [Field L] (V : ValuationSubring L)
    (u : Option σ → L) (hu : u none = 1) :
    ∃ k, u k ≠ 0 ∧ ∀ j, u j / u k ∈ V := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (V.valuation ∘ u) Finset.univ_nonempty
  have h : 1 ≤ V.valuation (u k) := by simpa [hu] using hk none (Finset.mem_univ _)
  have hp : 0 < V.valuation (u k) := zero_lt_one.trans_le h
  refine ⟨k, fun hz => ?_, fun j => ?_⟩
  · simp [hz] at hp
  · rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ hp]
    exact hk j (Finset.mem_univ _)

/-- Above a boundary output there is a point on the closed graph in some standard
projective chart. The point solves every relation on that chart, has its chosen
chart coordinate equal to one, and has precisely the prescribed output coordinates. -/
theorem exists_graphChart_point {σ ι K : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hc : c ∈ imageClosure (Set.range (fun a : σ → K => fun i => eval a (Y i)))) :
    ∃ (k : Option σ) (z : Option σ → K), homogeneousParameters σ K k ≠ 0 ∧ z k = 1 ∧
      Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) := by
  classical
  obtain ⟨V, hV, hm⟩ := (mem_imageClosure_iff_valuation Y c).mp hc
  let u := homogeneousParameters σ K
  obtain ⟨k, hk, hu⟩ := exists_chart_in_valuation V u rfl
  let f := genericTable Y
  let scalar : K →+* V := (f.comp C).codRestrict V.toSubring fun a => hV ⟨C a, rfl⟩
  let zy : Option σ ⊕ ι → V :=
    Sum.elim (fun j => ⟨u j / u k, hu j⟩) (fun i => ⟨f (X i), hV ⟨X i, rfl⟩⟩)
  let lift := eval₂Hom scalar zy
  have hh : V.subtype.comp lift = graphChartMap Y k := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lift, graphChartMap, eval₂Hom_C]
      rfl
    · intro a
      simp only [RingHom.comp_apply, lift, graphChartMap, eval₂Hom_X']
      cases a <;> rfl
  let res := (IsLocalRing.residue V).comp lift
  obtain ⟨M, hM, hRM⟩ := (RingHom.ker res).exists_le_maximal (RingHom.ker_ne_top res)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hex (P : MvPolynomial (Option σ ⊕ ι) K) (hP : res P = 0) : aeval x P = 0 := by
    apply (mem_vanishingIdeal_singleton_iff x P).mp
    rw [← hx]
    exact hRM hP
  have kernel (P : MvPolynomial (Option σ ⊕ ι) K) (hP : graphChartMap Y k P = 0) :
      res P = 0 := by
    have hz : lift P = 0 := Subtype.ext (by change (V.subtype.comp lift) P = 0; rwa [hh])
    simp [res, hz]
  have hfirst : x (.inl k) = 1 := by
    have h := hex (X (.inl k) - 1) (kernel _ (by
      rw [map_sub, map_one]; unfold graphChartMap; rw [eval₂Hom_X'];
      exact sub_eq_zero.mpr (div_self hk)))
    simpa [sub_eq_zero] using h
  have hy (i : ι) : x (.inr i) = c i := by
    have h := hex (X (.inr i) - C (c i)) (by
      change IsLocalRing.residue V (lift _) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      apply V.coe_mem_nonunits_iff.mp
      change V.subtype.comp lift _ ∈ V.nonunits
      rw [hh]
      rw [map_sub]; unfold graphChartMap; rw [eval₂Hom_X', eval₂Hom_C]
      simpa only [eval_X, Sum.elim_inr, RingHom.comp_apply] using hm (X i))
    simpa [sub_eq_zero] using h
  refine ⟨k, x ∘ Sum.inl, hk, hfirst, ?_⟩
  have hxzc : Sum.elim (x ∘ Sum.inl) c = x := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact (hy i).symm
  rw [hxzc]
  exact fun P hP => hex P (kernel P hP)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCone.lean
section

/-!
# Clearing a common denominator in a rational image

Adjoining one homogeneous coordinate turns a rational chart parametrization into a
polynomial parametrization of its affine cone. The equations used below involve only
one extra parameter, independently of the number of outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Homogenize an equation to its total degree in a new coordinate. -/
noncomputable def coneEquation {ι K : Type*} [Field K] (p : MvPolynomial ι K) :
    MvPolynomial (Option ι) K :=
  ∑ m ∈ p.support, X none ^ (p.totalDegree - m.sum (fun _ e => e)) *
    rename some (monomial m (p.coeff m))

/-- Homogenization recovers the equation on the affine chart over any extension field. -/
theorem eval_coneEquation {ι K L : Type*} [Field K] [Field L] (f : K →+* L)
    (p : MvPolynomial ι K) (a : L) (b : ι → L) (ha : a ≠ 0) :
    eval₂ f (fun j : Option ι => j.elim a b) (coneEquation p) =
      a ^ p.totalDegree * eval₂ f (fun i => b i / a) p := by
  classical
  conv_rhs => rhs; rw [p.as_sum]
  simp only [coneEquation, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename,
    eval₂_monomial, Function.comp_apply, Option.elim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.prod, Finsupp.sum, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hm' := le_totalDegree hm
  change ∑ i ∈ m.support, m i ≤ p.totalDegree at hm'
  rw [← Nat.sub_add_cancel hm', pow_add]
  field_simp
  rw [Nat.add_sub_cancel]
  ring

/-- Scaling every homogeneous coordinate scales the value by the power of the
total degree, including at scale zero. -/
theorem eval_coneEquation_scale {ι K L : Type*} [Field K] [CommRing L] (f : K →+* L)
    (p : MvPolynomial ι K) (t : L) (x : Option ι → L) :
    eval₂ f (fun j => t * x j) (coneEquation p) =
      t ^ p.totalDegree * eval₂ f x (coneEquation p) := by
  classical
  simp only [coneEquation, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename,
    eval₂_monomial, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hm' := le_totalDegree hm
  change ∑ i ∈ m.support, m i ≤ p.totalDegree at hm'
  have e := congrArg (t ^ ·) (Nat.sub_add_cancel hm')
  rw [pow_add] at e
  rw [← e]
  ring

/-- Substituting polynomials of degree at most one cannot increase total degree. -/
theorem totalDegree_affine_substitution {ι κ K : Type*} [Field K]
    (p : MvPolynomial ι K) (u : ι → MvPolynomial κ K) (hu : ∀ i, (u i).totalDegree ≤ 1) :
    (aeval u p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => arg 1; rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans ?_
  refine (Finset.sum_le_sum (fun i (_ : i ∈ m.support) => (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left (m i) (hu i)).trans_eq (Nat.mul_one _)))).trans ?_
  exact le_totalDegree hm

/-- A polynomial map from the affine cone with parameters `(s,x)`, sending these
parameters to `(s b(x), s a₁(x), …)`. -/
noncomputable def coneTable {ι K : Type*} [Field K] {h : ℕ} (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) : Option ι → MvPolynomial (Fin (h+1)) K :=
  fun i => X 0 * rename Fin.succ (i.elim b a)

/-- The cone chart has only one more parameter and its coordinate degrees rise by at most one. -/
theorem coneTable_degree {ι K : Type*} [Field K] {h d : ℕ} (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (hb : b.totalDegree ≤ d) (ha : ∀ i, (a i).totalDegree ≤ d)
    (i : Option ι) : (coneTable b a i).totalDegree ≤ d + 1 := by
  have hi : (i.elim b a).totalDegree ≤ d := by cases i <;> simp [*, Option.elim]
  exact (totalDegree_mul ..).trans (by
    rw [totalDegree_X]; have := (totalDegree_rename_le Fin.succ _).trans hi; omega)

/-- Substitution into the cone table followed by evaluation at `(s,x)` evaluates the
homogeneous output variables at their indicated values. -/
theorem eval_coneTable {ι K L : Type*} [Field K] [Field L] {h : ℕ} (f : K →+* L)
    (b : MvPolynomial (Fin h) K) (a : ι → MvPolynomial (Fin h) K)
    (p : MvPolynomial (Option ι) K) (s : L) (x : Fin h → L) :
    eval₂ f (Fin.cons s x) (aeval (coneTable b a) p) =
      eval₂ f (fun j => s * eval₂ f x (j.elim b a)) p := by
  have hom : (eval₂Hom f (Fin.cons s x)).comp (aeval (coneTable b a)).toRingHom =
      eval₂Hom f (fun j => s * eval₂ f x (j.elim b a)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [RingHom.comp_apply]
    · intro j
      simp [RingHom.comp_apply, coneTable, eval₂_rename]
  exact RingHom.congr_fun hom p

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelExtension.lean
section

/-!
# Extending the scalar field of an image closure

Section 2.1 uses equations with coefficients in the chosen ambient field. At points
whose coordinates belong to the base field, each linear functional on the extension
transforms an extension-field equation into a base-field polynomial equation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Taking a linear functional of a polynomial value at ground-field coordinates
is the same as applying the functional to each coefficient before evaluation. -/
private theorem eval_coefficientFunctional (f : E →ₗ[K] K) (p : MvPolynomial ι E)
    (y : ι → K) :
    eval y (∑ d ∈ p.support, monomial d (f (p.coeff d))) =
      f (eval (algebraMap K E ∘ y) p) := by
  classical
  rw [eval_eq (algebraMap K E ∘ y) p]
  simp only [map_sum, eval_monomial, Finsupp.prod, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro d _
  let a := ∏ i ∈ d.support, y i ^ d i
  have ha : algebraMap K E a = ∏ i ∈ d.support, (algebraMap K E (y i)) ^ d i := by
    simp [a]
  rw [← ha, mul_comm (p.coeff d), ← Algebra.smul_def, f.map_smul, smul_eq_mul, mul_comm]

/-- A ground-field point in the polynomial-vanishing closure of a set stays
in the closure after scalar extension. -/
theorem map_mem_imageClosure {S : Set (ι → K)} {T : Set (ι → E)} {x : ι → K}
    (hST : ∀ y ∈ S, algebraMap K E ∘ y ∈ T) (hx : x ∈ imageClosure S) :
    algebraMap K E ∘ x ∈ imageClosure T := by
  intro p hp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [← eval_coefficientFunctional]
  apply hx
  intro y hy
  rw [eval_coefficientFunctional, hp _ (hST y hy), map_zero]

end BorderVNP
end Computability
end OAI

end

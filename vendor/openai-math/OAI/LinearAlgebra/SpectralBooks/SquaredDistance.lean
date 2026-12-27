-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.GroupedSlices
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.RationalSpan
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus

-- OAI/LinearAlgebra/SpectralBooks/BalancedWords.lean
section

/-! # Counting balanced words

Numbering the positions of each letter shows that the number of words with
constant multiplicity `k` is `(R * k)! / (k!)^R`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Balanced words of length `R * k` on `R` letters. -/
abbrev BalancedWords (R k : ℕ) := WordsOfContent (Fin (R * k)) (Fin R) (fun _ => k)

/-- Label the positions in each fiber of a word by the second coordinate of a bijection. -/
private def labelFiber {ι α β : Type*} (w : ι → α) (e : ι ≃ α × β)
    (h : ∀ i, (e i).1 = w i) (a : α) : {i // w i = a} ≃ β where
  toFun i := (e i.1).2
  invFun b := ⟨e.symm (a, b), by rw [← h, e.apply_symm_apply]⟩
  left_inv i := by
    apply Subtype.ext
    apply e.injective
    change e (e.symm (a, (e i.1).2)) = e i.1
    rw [e.apply_symm_apply]
    exact Prod.ext ((h i.1).trans i.2).symm rfl
  right_inv b := by simp

private def joinLabels {ι α β : Type*} (w : ι → α) (label : ∀ a, {i // w i = a} ≃ β) :
    ι ≃ α × β :=
  (Equiv.sigmaFiberEquiv w).symm.trans
    ((Equiv.sigmaCongrRight label).trans (Equiv.sigmaEquivProd _ _))

private def firstWord {R k : ℕ} (e : Fin (R * k) ≃ Fin R × Fin k) :
    BalancedWords R k :=
  ⟨fun i => (e i).1, fun a => (Fintype.card_congr (labelFiber _ e (fun _ => rfl) a)).trans
    (Fintype.card_fin _)⟩

private def firstWordFiberEquiv {R k : ℕ}
    (w : BalancedWords R k) :
    {e // firstWord e = w} ≃ ((a : Fin R) → {i // w.1 i = a} ≃ Fin k) where
  toFun e := labelFiber w.1 e.1 fun i => congrArg (fun w => w.1 i) e.2
  invFun label := ⟨joinLabels w.1 label, Subtype.ext rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Prod.ext (congrArg (fun w => w.1 i) e.2).symm rfl
  right_inv label := by
    funext a
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

/-- The multinomial formula for the type with all letter counts equal to `k`. -/
theorem card_balancedWords_mul_factorial (R k : ℕ) :
    Fintype.card (BalancedWords R k) * k.factorial ^ R =
      (R * k).factorial := by
  classical
  let E := Fin (R * k) ≃ Fin R × Fin k
  have hfiber (w : BalancedWords R k) : Fintype.card {e : E // firstWord e = w} = k.factorial ^ R := by
    rw [Fintype.card_congr (firstWordFiberEquiv w), Fintype.card_pi]
    have he (a : Fin R) : Fintype.card ({i // w.1 i = a} ≃ Fin k) = k.factorial := by
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (w.2 a)), w.2 a]
    simp [he]
  calc
    _ = ∑ _w : BalancedWords R k, k.factorial ^ R := by simp
    _ = ∑ w : BalancedWords R k, Fintype.card {e : E // firstWord e = w} := Finset.sum_congr rfl fun w _ =>
      (hfiber w).symm
    _ = Fintype.card E := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv firstWord)
    _ = _ := by
      rw [Fintype.card_equiv finProdFinEquiv.symm, Fintype.card_fin]

theorem card_balancedWords_le (R k : ℕ) :
    Fintype.card (BalancedWords R k) ≤ R ^ (R * k) := by
  simpa using Fintype.card_le_of_injective (fun w : BalancedWords R k => w.1) (fun _ _ h => Subtype.ext h)

/-- Explicit two-sided form of the balanced-word count in the permutation stretch. -/
theorem logb_card_balancedWords_bounds {R k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    (R : ℝ) * k * Real.logb 2 R - R * (1 / Real.log 2 + Real.logb 2 k / 2) ≤
        Real.logb 2 (Fintype.card (BalancedWords R k)) ∧
      Real.logb 2 (Fintype.card (BalancedWords R k)) ≤ (R : ℝ) * k * Real.logb 2 R := by
  refine ⟨balanced_logb_lower hR hk (card_balancedWords_mul_factorial R k), ?_⟩
  have hpos : 0 < Fintype.card (BalancedWords R k) := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  have hupper : (Fintype.card (BalancedWords R k) : ℝ) ≤ (R : ℝ) ^ (R * k) := by
    exact_mod_cast card_balancedWords_le R k
  simpa only [Real.logb_pow, Nat.cast_mul] using
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hpos) hupper

open Filter in
open scoped Topology in
/-- Along multiples of the alphabet size, balanced words have the same exponential
growth rate as all words. -/
theorem tendsto_logb_card_balancedWords_div_length {R : ℕ} (hR : 0 < R) :
    Tendsto (fun k : ℕ ↦ Real.logb 2 (Fintype.card (BalancedWords R k)) / ((R : ℝ) * k))
      atTop (𝓝 (Real.logb 2 R)) :=
  tendsto_balanced_logb_div_length hR _ (fun k _ => card_balancedWords_mul_factorial R k)
    (fun k _ => card_balancedWords_le R k)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FacetCube.lean
section

/-! # Coordinate cubes and their upper facets

At a relative interior point of a facet, each tangent line stays in that facet
for all sufficiently small positive and negative parameters.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology InnerProductSpace

section

variable {ι : Type*} [Fintype ι]

/-- The cube `[-a,a]^ι` in Euclidean coordinates. -/
def coordinateCube (ι : Type*) (a : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ j, x j ∈ Icc (-a) a}

/-- The upper facet of the unit cube perpendicular to the indicated axis. -/
def upperUnitCubeFacet (i : ι) : Set (EuclideanSpace ℝ ι) :=
  {x | x ∈ coordinateCube ι 1 ∧ x i = 1}

/-- The common unit cube sits in the interior of the doubled cube. -/
theorem coordinateCube_one_subset_interior_two :
    coordinateCube ι 1 ⊆ interior (coordinateCube ι 2) := by
  intro p hp
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ x in 𝓝 p, ∀ j, x j ∈ Icc (-2 : ℝ) 2
  apply eventually_all.mpr
  intro j
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt (x := p)
  have hj := hp j
  have hmem : p j ∈ Ioo (-2 : ℝ) 2 :=
    ⟨lt_of_lt_of_le (by norm_num) hj.1, lt_of_le_of_lt hj.2 (by norm_num)⟩
  have hnear : ∀ᶠ x in 𝓝 p, x j ∈ Ioo (-2 : ℝ) 2 := hc (Ioo_mem_nhds hmem.1 hmem.2)
  exact hnear.mono fun _ hx ↦ Ioo_subset_Icc_self hx

variable [DecidableEq ι]

/-- If the charts agree on the unit facet, the distance in either chart
has the Euclidean value along each small tangent segment in that facet. -/
theorem eventually_tangent_line_facet_distance
    {C : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    {p : EuclideanSpace ℝ ι} {r : ℝ} {i : ι}
    (hC : coordinateCube ι 1 ⊆ C) (hn : p i = 1)
    (ht : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1)
    (hf : ∀ x ∈ upperUnitCubeFacet i, f x = ‖x - (p + r • EuclideanSpace.single i 1)‖) :
    ∀ v : EuclideanSpace ℝ ι, ⟪v, EuclideanSpace.single i 1⟫_ℝ = 0 →
      ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
        f (p + t • v) = ‖(p + t • v) - (p + r • EuclideanSpace.single i 1)‖ := by
  intro v hv
  have hvi : v i = 0 := by simpa [EuclideanSpace.inner_single_right] using hv
  have normal (t : ℝ) : (p + t • v) i = 1 := by
    simp [PiLp.add_apply, PiLp.smul_apply, hvi, hn]
  have hcube : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ coordinateCube ι 1 := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · subst j
      exact Eventually.of_forall fun t ↦ by simp [normal]
    · have hc : ContinuousAt (fun t : ℝ ↦ p j + t * v j) 0 :=
        continuous_const.continuousAt.add (continuousAt_id.mul continuousAt_const)
      have h0 : p j + 0 * v j ∈ Ioo (-1 : ℝ) 1 := by simpa using ht j h
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, p j + t * v j ∈ Ioo (-1 : ℝ) 1 :=
        hc (Ioo_mem_nhds h0.1 h0.2)
      exact hnear.mono fun _ hx ↦ Ioo_subset_Icc_self hx
  filter_upwards [hcube] with t ht
  exact ⟨hC ht, hf _ ⟨ht, normal t⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A coordinate cube is compact in its Euclidean metric. -/
theorem isCompact_coordinateCube (a : ℝ) : IsCompact (coordinateCube ι a) := by
  have hc : IsCompact {x : ι → ℝ | ∀ j, x j ∈ Icc (-a) a} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have h := hc.image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))
  convert! h using 1
  ext x
  exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hx, h⟩ ↦ h ▸ hx⟩

omit [Fintype ι] in
/-- Extending any point of the upper facet upwards by at most one stays in the
doubled cube. -/
theorem outward_tip_mem_coordinateCube_two {i : ι} {p : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) {r : ℝ} (hr : r ∈ Icc 0 1) :
    p + r • EuclideanSpace.single i 1 ∈ coordinateCube ι 2 := by
  intro j
  have hj := hp.1 j
  by_cases heq : j = i
  · subst j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one, hp.2, mem_Icc]
    constructor <;> linarith [hr.1, hr.2]
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ (heq h).elim),
      smul_zero, add_zero]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hj

/-- Approximate a boundary foot by feet in the relative interior of its facet. -/
theorem exists_seq_in_facet_relative_interior {i : ι} {p : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) :
    ∃ u : ℕ → EuclideanSpace ℝ ι, Tendsto u atTop (𝓝 p) ∧
      ∀ n, u n ∈ upperUnitCubeFacet i ∧ ∀ j, j ≠ i → u n j ∈ Ioo (-1 : ℝ) 1 := by
  let a (n : ℕ) : ℝ := 1 / (n + 1)
  let e := EuclideanSpace.single i (1 : ℝ)
  let u (n : ℕ) := a n • e + (1 - a n) • p
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, ?_, fun n ↦ ?_⟩
  · simpa [u] using (ha.smul (tendsto_const_nhds (x := e))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ha |>.smul (tendsto_const_nhds (x := p)))
  · have ha0 : 0 < a n := by dsimp [a]; positivity
    have ha1 : a n ≤ 1 := by dsimp [a]; rw [div_le_one (by positivity)]; norm_cast; omega
    have normal : u n i = 1 := by
      simp [u, e, PiLp.add_apply, PiLp.smul_apply, hp.2]
    have ht j (hj : j ≠ i) : u n j ∈ Ioo (-1 : ℝ) 1 := by
      have h := hp.1 j
      simp only [u, e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), smul_eq_mul, mem_Ioo]
      constructor
      · linarith [mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ha1)]
      · linarith [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr ha1)]
    refine ⟨⟨fun j ↦ ?_, normal⟩, ht⟩
    by_cases hj : j = i
    · simp [hj, normal]
    · exact Ioo_subset_Icc_self (ht j hj)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SliceRestriction.lean
section

/-!
# Restriction from the two private slice tensors

Let `U`, `B`, and `C` index coordinates of the common site and the two groups
of private sites. A basis vector of either slice space can have arbitrary
coefficients across all sites of that group. The restriction below acts only
on the common site, so it respects each private site individually.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {K U B C I J : Type*} [Field K]

/-- The span of the coordinate slices, hence of all contractions on the other sites. -/
def sliceSpace {A D : Type*} (rows : A → D → K) : Submodule K (D → K) :=
  Submodule.span K (Set.range rows)

/-- The private slice space on the group `B`. -/
def leftSliceSpace (T : Tensor K U B C) : Submodule K (B → K) :=
  sliceSpace (fun p : U × C => fun b => T p.1 b p.2)

/-- The private slice space on the group `C`. -/
def rightSliceSpace (T : Tensor K U B C) : Submodule K (C → K) :=
  sliceSpace (fun p : U × B => T p.1 p.2)

private def leftSlice (T : Tensor K U B C) (u : U) (c : C) : leftSliceSpace T :=
  ⟨fun b => T u b c, Submodule.subset_span ⟨(u, c), rfl⟩⟩

/-- Contracting the `B`-coordinates at fixed `u` yields a vector in the
`C` slice space. -/
private theorem dualSlice_mem [Fintype B] (T : Tensor K U B C) (u : U)
    (f : (B → K) →ₗ[K] K) :
    (fun c => f (fun b => T u b c)) ∈ rightSliceSpace T := by
  classical
  have h : (fun c => f (fun b => T u b c)) =
      ∑ b, f (Pi.single b 1) • T u b := by
    funext c
    conv_lhs => rw [pi_eq_sum_univ' (fun b => T u b c)]
    simp [mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u, b), rfl⟩)

private theorem basisExpansion {D : Type*} {W : Submodule K (D → K)}
    [Fintype I] (basis : Module.Basis I K W) (v : W) (d : D) :
    ∑ i, basis.repr v i * (basis i).val d = v.val d := by
  have h := congrArg (fun w : W => w.val d) (basis.sum_repr v)
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using h

/-- Coordinate form of the local map from the product of the slice tensors.
The two basis indices are both input labels at the common site. -/
theorem sliceProduct_coefficients [Fintype B] [Fintype I] [Fintype J]
    (T : Tensor K U B C)
    (left : Module.Basis I K (leftSliceSpace T))
    (right : Module.Basis J K (rightSliceSpace T)) :
    ∃ A : U → I × J → K, ∀ u b c,
      ∑ i, ∑ j, A u (i, j) * ((left i).val b * (right j).val c) = T u b c := by
  classical
  choose f hf using fun i => (left.coord i).exists_extend
  let v (u : U) (i : I) : rightSliceSpace T :=
    ⟨fun c => f i (fun b => T u b c), dualSlice_mem T u (f i)⟩
  refine ⟨fun u p => right.repr (v u p.1) p.2, ?_⟩
  intro u b c
  calc
    _ = ∑ i, (∑ j, right.repr (v u i) j * (right j).val c) * (left i).val b := by
      simp only [Finset.sum_mul]
      congr 1
      funext i
      congr 1
      funext j
      ring
    _ = ∑ i, left.repr (leftSlice T u c) i * (left i).val b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [basisExpansion]
      have he := DFunLike.congr_fun (hf i) (leftSlice T u c)
      exact congrArg (· * (left i).val b) he
    _ = T u b c := basisExpansion left (leftSlice T u c) b

/-- Multiplying the private tensors and applying a matrix at the common site
restricts their product to `T`. The maps on `B` and `C` are the canonical
identifications with the products with one-dimensional auxiliary legs. -/
theorem restrict_private_slice_product [Fintype B] [Fintype C] [Fintype I] [Fintype J]
    [DecidableEq B] [DecidableEq C]
    (T : Tensor K U B C)
    (left : Module.Basis I K (leftSliceSpace T))
    (right : Module.Basis J K (rightSliceSpace T)) :
    ∃ A : U → I × J → K,
      Tensor.restrict A
        (fun b (x : B × Unit) => if x.1 = b then (1 : K) else 0)
        (fun c (y : Unit × C) => if y.2 = c then (1 : K) else 0)
        (Tensor.product (fun i b (_ : Unit) => (left i).val b)
          (fun j (_ : Unit) c => (right j).val c)) = T := by
  obtain ⟨A, hA⟩ := sliceProduct_coefficients T left right
  refine ⟨A, ?_⟩
  funext u b c
  simpa [Tensor.restrict, Tensor.product, Fintype.sum_prod_type, mul_ite, ite_mul]
    using hA u b c

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteSliceRestriction.lean
section

/-!
# Private slice restrictions with individual sites

The common site receives the pair of basis labels. Every matrix at a private
site is an identity, including when its basis indices are multidimensional.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

variable {K S R U I J : Type*} [Field K] [Fintype S] [Fintype R]
  {X : S → Type*} {Y : R → Type*}
  [∀ s, Fintype (X s)] [∀ r, Fintype (Y r)] [Fintype I] [Fintype J]

/-- A matrix at the common site is an ordinary restriction at the full site set. -/
theorem siteRestriction_central_map {V : Type*} [Fintype V]
    (T : Tensor K U (∀ s, X s) (∀ r, Y r))
    (P : Tensor K V (∀ s, X s) (∀ r, Y r)) (A : U → V → K)
    (hA : ∀ u x y, ∑ v, A u v * P v x y = T u x y) : SiteRestriction T P := by
  classical
  refine ⟨A, fun _ x' x => if x = x' then 1 else 0,
    fun _ y' y => if y = y' then 1 else 0, ?_⟩
  funext u x y
  simp only [Tensor.restrict]
  simp_rw [Fintype.prod_boole, ← funext_iff]
  simpa [mul_ite, ite_mul] using (hA u x y).symm

/-- The private slice product restricts to the original tensor by maps at the
individual sites of `S` and `R` and one arbitrary matrix at their common site. -/
theorem siteRestriction_private_slice_product
    (T : Tensor K U (∀ s, X s) (∀ r, Y r))
    (left : Module.Basis I K (leftSliceSpace T))
    (right : Module.Basis J K (rightSliceSpace T)) :
    SiteRestriction T
      (fun (p : I × J) x y => (left p.1).val x * (right p.2).val y) := by
  obtain ⟨A, hA⟩ := sliceProduct_coefficients T left right
  apply siteRestriction_central_map _ _ A
  simpa only [Fintype.sum_prod_type] using hA

/-- Every tensor is a local restriction of the product of two copies: one
with all `R` indices at the common site, the other with all `S` indices there.
This uses the literal coordinate slices as the two private tensors. -/
theorem siteRestriction_grouped_product [Fintype U]
    (T : Tensor K U (∀ s, X s) (∀ r, Y r)) :
    SiteRestriction T
      (fun (p : (U × (∀ r, Y r)) × (U × (∀ s, X s))) x y =>
        T p.1.1 x p.1.2 * T p.2.1 p.2.2 y) := by
  classical
  let L : (U × (∀ r, Y r)) → (∀ s, X s) → K := fun p x => T p.1 x p.2
  let Rw : (U × (∀ s, X s)) → (∀ r, Y r) → K := fun p => T p.1 p.2
  let left := Module.finBasis K (leftSliceSpace T)
  let right := Module.finBasis K (rightSliceSpace T)
  obtain ⟨core, hcore⟩ := sliceProduct_coefficients T left right
  obtain ⟨P, hP⟩ := (groupedSliceBasis_mutualRestriction L left).2
  obtain ⟨Q, hQ⟩ := (groupedSliceBasis_mutualRestriction Rw right).2
  let A (u : U) (p : (U × (∀ r, Y r)) × (U × (∀ s, X s))) :=
    ∑ ij, core u ij * (P ij.1 p.1 * Q ij.2 p.2)
  apply siteRestriction_central_map _ _ A
  intro u x y
  change ∑ p, A u p * (L p.1 x * Rw p.2 y) = T u x y
  calc
    _ = ∑ ij, ∑ p : (U × (∀ r, Y r)) × (U × (∀ s, X s)),
        (core u ij * (P ij.1 p.1 * Q ij.2 p.2)) * (L p.1 x * Rw p.2 y) := by
      simp only [A, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ ij, core u ij * ((∑ s, P ij.1 s * L s x) * ∑ r, Q ij.2 r * Rw r y) := by
      apply Finset.sum_congr rfl
      intro ij _
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = T u x y := by
      simp_rw [hP, hQ]
      rw [Fintype.sum_prod_type]
      apply hcore

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Book/BookNormal.lean
section

/-!
# The outward increment in the three-page construction

Section `sec:book` compares two sphere integrals at an exterior differentiability
point. A strict violation at a test normal persists on a neighborhood of
positive sphere measure. Testing the entire ray of lifted normals then forces
the gradient to have norm one and nonnegative outward component.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-- Removing the region where `h > 0` cannot preserve the integral of a
nonnegative continuous weight at an interior point where that weight is positive. -/
private theorem le_zero_of_integral_comparison {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [μ.IsOpenPosMeasure] {A : Set S} {w h : S → ℝ}
    (hw : Continuous w) (hh : Continuous h) (hw0 : ∀ n, 0 ≤ w n)
    (hI : IntegrableOn w A μ)
    (hcmp : ∫ n in A, w n ∂μ ≤ ∫ n in A ∩ {n | h n ≤ 0}, w n ∂μ)
    {n : S} (hn : A ∈ 𝓝 n) (hnw : 0 < w n) : h n ≤ 0 := by
  by_contra! hn'
  have hnear : Function.support w ∩ (A \ {n | h n ≤ 0}) ∈ 𝓝 n := by
    filter_upwards [hn, continuousAt_const.eventually_lt hw.continuousAt hnw,
      continuousAt_const.eventually_lt hh.continuousAt hn'] with x hx hxw hxh
    exact ⟨hxw.ne', hx, not_le.mpr hxh⟩
  have hpos : 0 < ∫ n in A \ {n | h n ≤ 0}, w n ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hw0)
      (hI.mono_set sdiff_subset)).mpr (μ.measure_pos_of_mem_nhds hnear)
  have hsplit := integral_inter_add_sdiff (μ := μ) (s := A)
    (t := {n | h n ≤ 0}) (measurableSet_le hh.measurable measurable_const) hI
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean space of the tangent construction, with one extra coordinate. -/
abbrev Lift (E : Type*) := WithLp 2 (E × ℝ)

/-- The sphere on which the normal cones are measured. -/
abbrev LiftSphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : Lift E) 1

/-- Embed the page in the first coordinates of the tangent construction. -/
def horizontal (v : E) : Lift E := WithLp.toLp 2 (v, 0)

/-- The Euclidean representative of the tangent direction toward the other page. -/
noncomputable def liftedDirection (g : E) (r : ℝ) : Lift E :=
  r • WithLp.toLp 2 (-g, Real.sqrt (1 - ‖g‖ ^ 2))

/-- The Euclidean side of equation `eq:book-tangent`. -/
theorem liftedDirection_dist_sq (g v : E) (r M : ℝ) (hg : ‖g‖ ≤ 1) :
    dist (M • liftedDirection g r) (horizontal v) ^ 2 =
      M ^ 2 * r ^ 2 + ‖v‖ ^ 2 + 2 * M * r * ⟪g, v⟫_ℝ := by
  have hsq : 0 ≤ 1 - ‖g‖ ^ 2 := by nlinarith [norm_nonneg g]
  let u : Lift E := WithLp.toLp 2 (-g, Real.sqrt (1 - ‖g‖ ^ 2))
  have hu : ‖u‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [u, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsq]
  have hhor : ‖horizontal v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [horizontal]
  change dist (M • r • u) (horizontal v) ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_left, mul_pow, mul_pow, hu, hhor]
  simp [u, horizontal, Real.norm_eq_abs, sq_abs]
  ring

/-- The sphere directions in which `y` dominates the common inner cube `K`. -/
def normalCone (K : Set E) (y : E) : Set (LiftSphere E) :=
  {n | ∀ z ∈ K, ⟪(n : Lift E), horizontal (z - y)⟫_ℝ ≤ 0}

/-- The outward width increment per test normal. -/
noncomputable def outwardWeight (e : E) (n : LiftSphere E) : ℝ :=
  max 0 ⟪(n : Lift E), horizontal e⟫_ℝ

/-- The sphere integral comparison in the outward-increment argument forces a
unit gradient with nonnegative component in the outward direction `e`.
Here `r` is the positive distance `f(y)` and `K` can be any compact set
lying strictly below `y` in the `e` direction. -/
theorem unit_gradient_of_outward_integral
    [FiniteDimensional ℝ E] [MeasurableSpace (LiftSphere E)] [BorelSpace (LiftSphere E)]
    (σ : Measure (LiftSphere E)) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {K : Set E} (hK : IsCompact K) {y e g : E} {r : ℝ}
    (he : ‖e‖ = 1) (hr : 0 < r) (hg : ‖g‖ ≤ 1)
    (hbelow : ∀ z ∈ K, ⟪e, z - y⟫_ℝ < 0)
    (hcmp : ∫ n in normalCone K y, outwardWeight e n ∂σ ≤
      ∫ n in normalCone K y ∩ {n | ⟪(n : Lift E), liftedDirection g r⟫_ℝ ≤ 0},
        outwardWeight e n ∂σ) :
    ‖g‖ = 1 ∧ 0 ≤ ⟪e, g⟫_ℝ := by
  have hweight : Continuous (outwardWeight e) :=
    continuous_const.max (continuous_subtype_val.inner continuous_const)
  have hI := hweight.integrable_of_hasCompactSupport (μ := σ)
    (HasCompactSupport.of_compactSpace _)
  have hray (s : ℝ) :
      -⟪e, g⟫_ℝ + s * Real.sqrt (1 - ‖g‖ ^ 2) ≤ 0 := by
    let v : Lift E := WithLp.toLp 2 (e, s)
    have hv : v ≠ 0 := by
      intro hv
      have he0 : e = 0 := by simpa [v] using congrArg WithLp.fst hv
      simp [he0] at he
    let n : LiftSphere E :=
      ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)⟩
    have hsc : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
    have htest (z : E) :
        ⟪(n : Lift E), horizontal z⟫_ℝ = ‖v‖⁻¹ * ⟪e, z⟫_ℝ := by
      simp [n, v, horizontal, real_inner_smul_left]
    have hnK : normalCone K y ∈ 𝓝 n := by
      have hnear := hK.eventually_forall_of_forall_eventually
        (x₀ := n) (P := fun a z => ⟪(a : Lift E), horizontal (z - y)⟫_ℝ < 0)
        (fun z hz => by
          have hc : Continuous (fun p : LiftSphere E × E =>
              ⟪(p.1 : Lift E), horizontal (p.2 - y)⟫_ℝ) := by
            unfold horizontal
            fun_prop
          apply hc.continuousAt.eventually_lt continuousAt_const
          exact (htest (z - y)) ▸ mul_neg_of_pos_of_neg hsc (hbelow z hz))
      exact hnear.mono fun a ha z hz => (ha z hz).le
    have hw : 0 < outwardWeight e n := by
      apply lt_of_lt_of_le _ (le_max_right _ _)
      rw [htest, real_inner_self_eq_norm_sq, he]
      simpa using hsc
    have ht := le_zero_of_integral_comparison σ hweight
      (continuous_subtype_val.inner (continuous_const (y := liftedDirection g r)))
      (fun a => le_max_left _ _) hI.integrableOn hcmp hnK hw
    change ⟪‖v‖⁻¹ • v, r • WithLp.toLp 2 (-g, Real.sqrt (1 - ‖g‖ ^ 2))⟫_ℝ ≤ 0 at ht
    rw [real_inner_smul_left, real_inner_smul_right] at ht
    simpa [v, real_inner_comm, mul_comm] using
      (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right ht hsc) hr)
  have hcomponent : 0 ≤ ⟪e, g⟫_ℝ := by simpa using hray 0
  refine ⟨le_antisymm hg ?_, hcomponent⟩
  by_contra! hsmall
  have hsq : 0 < 1 - ‖g‖ ^ 2 := by nlinarith [norm_nonneg g]
  have hroot := Real.sqrt_pos.mpr hsq
  have hlarge := hray ((⟪e, g⟫_ℝ + 1) / Real.sqrt (1 - ‖g‖ ^ 2))
  rw [div_mul_cancel₀ _ hroot.ne'] at hlarge
  linarith

end Book

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FacetApproach.lean
section

/-! # Approaching a facet through differentiability points

In the proof of the three-page book theorem the inner cube's facet is inside the
larger cube. Rademacher's theorem can thus be applied on a neighborhood on its
outward side.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set MeasureTheory Module
open scoped Topology InnerProductSpace NNReal

section

/-- A Lipschitz distance function positive at an interior point of the larger
cube has differentiability points tending to that point from the specified side
of a hyperplane. The larger cube can be replaced by any neighborhood of the point. -/
theorem exists_differentiable_seq_above_facet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f C)
    {p e : E} (hp : p ∈ interior C) (hfp : 0 < f p) (he : ‖e‖ = 1) :
    ∃ y : ℕ → E, Tendsto y atTop (𝓝 p) ∧
      ∀ j, y j ∈ interior C ∧ 0 < ⟪y j - p, e⟫_ℝ ∧
        0 < f (y j) ∧ DifferentiableAt ℝ f (y j) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  let D := {x : E | DifferentiableAt ℝ g x}
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hd : Dense D := Measure.dense_of_ae
    (hg.ae_differentiableAt (μ := (Basis.ofVectorSpace ℝ E).addHaar))
  let H := {x : E | 0 < ⟪x - p, e⟫_ℝ}
  have ho : IsOpen H := isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)
  have hc : p ∈ closure H := by
    let ray : ℝ → E := fun t ↦ p + t • e
    have hcont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
    have hr : ray '' Ioi 0 ⊆ H := by
      rintro _ ⟨t, ht, rfl⟩
      simpa [ray, H, real_inner_smul_left, real_inner_self_eq_norm_sq, he] using ht
    have := closure_mono hr (image_closure_subset_closure_image hcont (mem_image_of_mem ray h0))
    simpa [ray] using this
  let U := interior C ∩ {x : E | 0 < g x}
  have hu : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hg.continuous)
  have hpu : p ∈ U := ⟨hp, show 0 < g p from hfg (interior_subset hp) ▸ hfp⟩
  have hcl : p ∈ closure ((U ∩ H) ∩ D) :=
    closure_minimal (hd.open_subset_closure_inter (hu.inter ho)) isClosed_closure
      (hu.inter_closure ⟨hpu, hc⟩)
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  refine ⟨y, hlim, fun j ↦ ?_⟩
  obtain ⟨⟨⟨hj, hpos⟩, hh⟩, hdiff⟩ := hy j
  refine ⟨hj, hh, (hfg (interior_subset hj)) ▸ hpos, hdiff.congr_of_eventuallyEq ?_⟩
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hj) hfg

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SquaredDistance.lean
section

/-!
# Squared distances on a Euclidean page

The CAT(0) squared-distance inequality in Euclidean coordinates says that the
square of the distance function is strongly convex with Mathlib parameter two.
These lemmas pass its first-order bound to a limiting gradient at a facet.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : Set E} {f : E → ℝ} {x z p : E}

/-- Subtracting the Euclidean squared distance from the CAT(0) squared distance
leaves a convex function on the page, for every choice of origin. -/
theorem convexOn_sq_distance_sub_norm_sq
    (hcat : StrongConvexOn C 2 (fun v ↦ f v ^ 2)) (p : E) :
    ConvexOn ℝ C (fun v ↦ f v ^ 2 - ‖v - p‖ ^ 2) := by
  have h₀ : ConvexOn ℝ C (fun v ↦ f v ^ 2 - ‖v‖ ^ 2) := by
    simpa using strongConvexOn_iff_convex.mp hcat
  refine ⟨h₀.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := h₀.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h
  simp only [smul_eq_mul, norm_sub_sq_real, inner_add_left, real_inner_smul_left]
  nlinarith [congrArg (fun t : ℝ ↦ t * ‖p‖ ^ 2) hab]

variable [CompleteSpace E] {g : E}

/-- The support inequality for a differentiable convex function on a Euclidean page. -/
theorem convex_support_of_hasGradientAt
    (hf : ConvexOn ℝ C f) (hx : x ∈ C) (hg : HasGradientAt f g x) (hz : z ∈ C) :
    f x + ⟪g, z - x⟫ ≤ f z := by
  let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x z
  have hγ : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (γ 0) := by
    simpa [γ] using hg.hasFDerivAt
  have hline : HasDerivAt (f ∘ γ) ⟪g, z - x⟫ 0 :=
    hγ.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have h := (hf.comp_affineMap γ).le_slope_of_hasDerivAt
    (show (0 : ℝ) ∈ γ ⁻¹' C by simpa [γ] using hx)
    (show (1 : ℝ) ∈ γ ⁻¹' C by simpa [γ] using hz) zero_lt_one hline
  simp [slope, γ] at h
  linarith

/-- The gradient of the convex correction to the squared distance. -/
theorem hasGradientAt_sq_distance_sub_norm_sq (hg : HasGradientAt f g x) (p : E) :
    HasGradientAt (fun v ↦ f v ^ 2 - ‖v - p‖ ^ 2)
      ((2 * f x) • g - (2 : ℝ) • (x - p)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hg.hasFDerivAt.pow 2).sub (((hasFDerivAt_id x).sub_const p).norm_sq)
  convert! h using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- First-order CAT(0) lower bound at a differentiability point in the page. -/
theorem sq_distance_support_of_hasGradientAt
    (hcat : StrongConvexOn C 2 (fun v ↦ f v ^ 2)) (hx : x ∈ C)
    (hg : HasGradientAt f g x) (hz : z ∈ C) :
    f x ^ 2 + 2 * f x * ⟪g, z - x⟫ + ‖z - x‖ ^ 2 ≤ f z ^ 2 := by
  have h := convex_support_of_hasGradientAt (convexOn_sq_distance_sub_norm_sq hcat x) hx
    (hasGradientAt_sq_distance_sub_norm_sq hg x) hz
  simpa [real_inner_smul_left, ← le_sub_iff_add_le] using h

/-- The squared cross-distance inequality at a facet, obtained by passing to
the limit in the support inequalities. Here `e` is the limiting gradient and
`r` the distance from the fixed point on the other page. -/
theorem sq_distance_support_of_tendsto_gradient
    (hcat : StrongConvexOn C 2 (fun v ↦ f v ^ 2)) {y g : ℕ → E} {e : E} {r : ℝ}
    (hy : ∀ n, y n ∈ C) (hd : ∀ n, HasGradientAt f (g n) (y n))
    (hyp : Tendsto y atTop (𝓝 p)) (hfr : Tendsto (fun n ↦ f (y n)) atTop (𝓝 r))
    (hge : Tendsto g atTop (𝓝 e)) (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  have hzsub : Tendsto (fun n ↦ z - y n) atTop (𝓝 (z - p)) := tendsto_const_nhds.sub hyp
  exact le_of_tendsto (((hfr.pow 2).add
    ((tendsto_const_nhds.mul hfr).mul (hge.inner hzsub))).add (hzsub.norm.pow 2))
    (Eventually.of_forall fun n ↦ sq_distance_support_of_hasGradientAt hcat (hy n) (hd n) hz)

end SpectralBooks
end LinearAlgebra
end OAI

end

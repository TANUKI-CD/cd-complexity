-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CrossingProfileValue
import OAI.Computability.VPVNP.FlatteningBlockRank
import OAI.Computability.VPVNP.SpectralPolynomialBound
import OAI.Computability.BorderVNP.GeneratorNormalization
import OAI.Computability.BorderVNP.ParseBatchBitSum
import OAI.Computability.BorderVNP.PackedCuts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords
import OAI.Computability.BorderVNP.ShortenEpochLocality
import OAI.Computability.BorderVNP.ResidueJetChange
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros

-- OAI/Computability/BorderVNP/BranchFiberPins.lean
section

/-! # Small-field hyperplanes cutting a fiber over its algebraic closure

The equations of a fiber chart may have arbitrary geometric coefficients. Only the
additional hyperplane constants have to be in the small field of advice. A one-parameter
Macaulay pencil over the geometric field controls each partially pinned projection,
uniformly in the number of equations. We apply the effective weak Nullstellensatz in
that field before restricting the available constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

/-- Number of exceptional constants to avoid when pinning a single coordinate in dimension
`t`. The degree cutoff `d ≥ 3` can be a singly exponential bound. -/
def fiberPinBound (t d : ℕ) : ℕ :=
  projectionBound t ((2 * d) ^ (4 * (t + 2))) d

/-- Geometric equations of bounded degree can be cut to a nonempty finite set using
coordinate hyperplanes with constants in any sufficiently large subfield. -/
theorem finite_fiber_by_subfield_pins {K E I : Type*} [Field K] [Fintype K] [Field E]
    [IsAlgClosed E] [Algebra K E] [Fintype I] {t d : ℕ} (hd : 3 ≤ d)
    (F : I → MvPolynomial (Fin t) E) (hF : ∀ j, (F j).totalDegree ≤ d)
    (hsol : ∃ x : Fin t → E, ∀ j, eval x (F j) = 0) (hK : fiberPinBound t d < Fintype.card K) :
    ∃ (s : Finset (Fin t)) (a : Fin t → K),
      let V := pinnedPoints {y : Fin t → E | ∀ j, eval y (F j) = 0} s a
      V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound t d ^ t := by
  let W := {y : Fin t → E | ∀ j, eval y (F j) = 0}
  let H := (2 * d) ^ (4 * (t + 2))
  have hbound : 2 * Fintype.card (BoundedMonomial t (H + d)) ≤ fiberPinBound t d :=
    Nat.mul_le_mul_left _ (card_boundedMonomial_le t (H + d))
  apply exists_finite_pinned_slice W hsol _ (by unfold fiberPinBound projectionBound; positivity) hK
  intro s a i
  let A : Fin t → E := fun j ↦ algebraMap K E (a j)
  have hpin : pinnedPoints W s a =
      pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s A := by
    ext x
    simp only [pinnedPoints, W, A, aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply]
  let G := geometricPinnedEquations (E := E) F s A
  let M := coordinatePencil G i H (H + d)
  let N := augmentedCoordinatePencil G i H (H + d)
  have he : coordinateImage (pinnedPoints W s a) i =
      {c | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank} := by
    rw [hpin]
    exact Set.ext fun c ↦ mem_pinnedCoordinateImage_iff_rank_lt F s A i c hF (by omega)
      (effective_weakCertificateBound E _ hd)
  rw [he]
  exact (boundedOrCobounded_rank_lt M N (coordinatePencil_degree_le G i H (H + d))
    (augmentedCoordinatePencil_degree_le G i H (H + d))).imp
    (fun ⟨hf, hc⟩ ↦ ⟨hf, hc.trans hbound⟩) (fun ⟨hf, hc⟩ ↦ ⟨hf, hc.trans hbound⟩)

/-- Both the grid-side requirement and the finite-slice point count have polynomially
many bits when `d` has polynomially many bits. This bound does not involve the number
of coordinates of the original coefficient vector. -/
theorem fiberPinBound_pow_le {t d L : ℕ} (hd : d ≤ 2 ^ L) :
    fiberPinBound t d ^ t ≤ 2 ^ ((((L + 1) * (4 * (t + 2)) + 2) * t + 1) * t) := by
  apply projectionBound_pow_le
  let m := 4 * (t + 2)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h₂ : 2 * d ≤ 2 ^ (L + 1) := by simpa [pow_succ', Nat.mul_comm] using Nat.mul_le_mul_left 2 hd
  have hpow : (2 * d) ^ m ≤ 2 ^ ((L + 1) * m) := by
    rw [pow_mul 2 (L + 1) m]
    exact Nat.pow_le_pow_left h₂ _
  have hbase : d ≤ 2 ^ ((L + 1) * m) := hd.trans (Nat.pow_le_pow_right (by decide)
    (by nlinarith only [hm]))
  change (2 * d) ^ m + d + 1 ≤ 2 ^ ((L + 1) * m + 2)
  rw [pow_add]
  have hp := Nat.two_pow_pos ((L + 1) * m)
  omega

/-- Choose the subfield for all coordinate cuts inside the prescribed algebraic closure. -/
theorem exists_small_fiber_pins (E₀ E : Type*) [Field E₀] [Fintype E₀] [Field E]
    [IsAlgClosed E] [Algebra E₀ E] {I : Type*} [Fintype I] {t d : ℕ} (hd : 3 ≤ d)
    (F : I → MvPolynomial (Fin t) E) (hF : ∀ j, (F j).totalDegree ≤ d)
    (hsol : ∃ x : Fin t → E, ∀ j, eval x (F j) = 0) :
    ∃ K : IntermediateField E₀ E, Finite K ∧
      Nat.card K ≤ Fintype.card E₀ * max (fiberPinBound t d) 1 ∧
      ∃ (s : Finset (Fin t)) (a : Fin t → K),
        let V := pinnedPoints {y : Fin t → E | ∀ j, eval y (F j) = 0} s a
        V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound t d ^ t := by
  obtain ⟨K, hfin, hcard, hupper⟩ := exists_gridExtension E₀ E (fiberPinBound t d)
  let := Fintype.ofFinite K
  exact ⟨K, hfin, hupper, finite_fiber_by_subfield_pins hd F hF hsol
    (by simpa only [Nat.card_eq_fintype_card] using hcard)⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchGraphFiber.lean
section

/-!
# A finite cut of the graph fiber with short coefficients

The rational graph chart has a common denominator of degree one. Effective separation
therefore defines its fiber above the prescribed coefficients by equations of bounded
degree in the homogeneous parameter coordinates alone. Noetherianity lets us use a finite
subset of these equations without increasing their degree. Short coordinate pins in a
finite subfield then give a finite, nonempty fiber by the one-parameter Macaulay test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

variable {h : ℕ} {ι K : Type*} [Field K] [IsAlgClosed K] [Fintype ι]

/-- An effective degree cutoff for all graph fiber equations. -/
def graphFiberDegree (h d : ℕ) : ℕ := max 3 (2 * perronSimplexBound (h + 2) (d + 3))

/-- The fiber in standard chart `k`, listing the homogeneous parameters in finite order. -/
def graphFiber (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (k : Option (Fin h)) :
    Set (Fin (h+1) → K) :=
  {z | Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))}

private theorem bounded_chart_equations (Y : ι → MvPolynomial (Fin h) K) (d : ℕ)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0) (w : Option (Fin h) ⊕ ι → K)
    (hw : w ∉ zeroLocus K (RingHom.ker (graphChartMap Y k))) :
    ∃ p : MvPolynomial (Option (Fin h) ⊕ ι) K, p.totalDegree ≤ graphFiberDegree h d ∧
      graphChartMap Y k p = 0 ∧ eval w p = 1 := by
  let inc := algebraMap (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)
  let u : Option (Fin h) → MvPolynomial (Fin h) K := fun i => i.elim 1 X
  have ui (j : Option (Fin h)) : inc (u j) = homogeneousParameters (Fin h) K j := by
    cases j <;> simp [u, homogeneousParameters, inc]
  let b := u k
  let a : Option (Fin h) ⊕ ι → MvPolynomial (Fin h) K := Sum.elim u (fun i => Y i * b)
  have hden : inc b ≠ 0 := (ui k) ▸ hk
  have hb : b ≠ 0 := fun e => hden (by rw [e, map_zero])
  have hud (j : Option (Fin h)) : (u j).totalDegree ≤ 1 := by cases j <;> simp [u]
  have had (j) : (a j).totalDegree ≤ d+1 := by
    cases j with
    | inl j => exact (hud j).trans (by omega)
    | inr i => exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) (hud k))
  have eq (p : MvPolynomial (Option (Fin h) ⊕ ι) K) :
      aeval (fun j => inc (a j) / inc b) p = graphChartMap Y k p := by
    rw [← graphChartAlgHom_toRingHom]
    change aeval _ p = aeval _ p
    congr 2
    funext j
    cases j with
    | inl j => exact congrArg₂ (· / ·) (ui j) (ui k)
    | inr i =>
      change inc (Y i * b) / inc b = inc (eval₂Hom C Y (X i))
      rw [map_mul, mul_div_cancel_right₀ _ hden, eval₂Hom_X']
  rw [mem_zeroLocus_iff] at hw
  push Not at hw
  obtain ⟨q, hq, hqw⟩ := hw
  obtain ⟨p, hp, hz, he⟩ := bounded_rational_separator b a w hb ((hud k).trans (by omega)) had q
    (by rw [eq]; exact hq) (by simpa using hqw)
  exact ⟨p, hp.trans (le_max_right ..), (eq p) ▸ hz, he⟩

/-- The geometric fiber has bounded-degree defining equations in the chart coordinates
only. The number of outputs affects neither the degree cutoff nor the number of
variables in the returned polynomials. -/
theorem graphFiber_equations (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (d : ℕ)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0) :
    ∃ S : Finset (MvPolynomial (Fin (h+1)) K),
      (∀ q ∈ S, q.totalDegree ≤ graphFiberDegree h d) ∧
      graphFiber Y c k = {z | ∀ q ∈ S, eval z q = 0} := by
  classical
  let g : Option (Fin h) ⊕ ι → MvPolynomial (Fin (h+1)) K :=
    Sum.elim (fun j => X ((_root_.finSuccEquiv h).symm j)) (fun i => C (c i))
  let P := {p : MvPolynomial (Option (Fin h) ⊕ ι) K |
    p.totalDegree ≤ graphFiberDegree h d ∧ graphChartMap Y k p = 0}
  let U := aeval g '' P
  have evalg (z : Fin (h+1) → K) (p : MvPolynomial (Option (Fin h) ⊕ ι) K) :
      eval z (aeval g p) = eval (Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c) p := by
    rw [map_aeval]
    have idc : (eval z).comp (algebraMap K (MvPolynomial (Fin (h+1)) K)) = RingHom.id K := by
      ext x; simp
    rw [idc]
    change eval₂Hom (RingHom.id K) _ p = eval₂Hom (RingHom.id K) _ p
    congr 2
    funext j; cases j <;> simp [g]
  have hu : graphFiber Y c k = zeroLocus K (Ideal.span U) := by
    ext z
    rw [zeroLocus_span]
    change (_ ∈ zeroLocus K _) ↔ ∀ q ∈ U, aeval z q = 0
    constructor
    · intro hz q hq
      obtain ⟨p, hp, rfl⟩ := hq
      simpa only [aeval_eq_eval, evalg] using hz p hp.2
    · intro hall
      by_contra hz
      obtain ⟨p, hp, he, h1⟩ := bounded_chart_equations Y d hY k hk _ hz
      have := hall (aeval g p) ⟨p, ⟨hp, he⟩, rfl⟩
      rw [aeval_eq_eval, evalg, h1] at this
      exact one_ne_zero this
  obtain ⟨S, hsub, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset U).mp
    (IsNoetherian.noetherian (Ideal.span U))
  refine ⟨S, fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hsub hq
    exact (totalDegree_affine_substitution p g (fun i => by cases i <;> simp [g])).trans hp.1
  · rw [hu, show Ideal.span U = Ideal.span (↑S : Set _) from hs, zeroLocus_span]
    simp [aeval_eq_eval]

/-- A genuine image-closure point has a finite nonempty chart fiber after coordinate
pinning. All added hyperplane constants belong to a finite extension of the displayed
size, even when the output vector has exponentially many coordinates. -/
theorem exists_short_pinned_graphFiber (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K]
    (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (d : ℕ) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (hc : c ∈ imageClosure (Set.range (fun a : Fin h → K => fun i => eval a (Y i)))) :
    ∃ (k : Option (Fin h)) (E : IntermediateField E₀ K),
      homogeneousParameters (Fin h) K k ≠ 0 ∧ Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (fiberPinBound (h+1) (graphFiberDegree h d)) 1 ∧
      ∃ (s : Finset (Fin (h+1))) (a : Fin (h+1) → E),
        let V := pinnedPoints (graphFiber Y c k) s a
        V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound (h+1) (graphFiberDegree h d) ^ (h+1) := by
  classical
  obtain ⟨k, z, hk, _, hz⟩ := exists_graphChart_point Y c hc
  obtain ⟨S, hS, he⟩ := graphFiber_equations Y c d hY k hk
  have hmem : z ∘ (_root_.finSuccEquiv h) ∈ graphFiber Y c k := by
    change Sum.elim ((z ∘ (_root_.finSuccEquiv h)) ∘ (_root_.finSuccEquiv h).symm) c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))
    simpa [Function.comp_assoc] using hz
  have hv : graphFiber Y c k = {x | ∀ q : S, eval x q.val = 0} := by simp [he]
  rw [hv] at hmem
  obtain ⟨E, hf, hbound, hcut⟩ := exists_small_fiber_pins E₀ K (d := graphFiberDegree h d)
    (le_max_left ..) (fun q : S => q.val) (fun q => hS _ q.property) ⟨_, hmem⟩
  exact ⟨k, E, hk, hf, hbound, hv ▸ hcut⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchWeightedGraph.lean
section

/-!
# Weighted graph equations and their base locus

On the graph chart the slice polynomial has one coefficient for each output residual
and each short coordinate pin. Its zero polynomial therefore cuts out exactly the
retained finite fiber. This remains true in positive characteristic, because the
digit exponents are distinct.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I J K : Type*} [Field K] [Fintype J]

/-- A polynomial in the slice scalar with graph equations as its coefficients. -/
noncomputable def weightedGraph (e : J → ℕ) (f : J → MvPolynomial I K) :
    Polynomial (MvPolynomial I K) := ∑ j, Polynomial.monomial (e j) (f j)

/-- Evaluating the graph point gives the weighted sum of all equations at that point. -/
theorem eval_weightedGraph (e : J → ℕ) (f : J → MvPolynomial I K) (v : I → K) (a : K) :
    ((weightedGraph e f).map (eval v)).eval a = ∑ j, eval v (f j) * a^(e j) := by
  simp [weightedGraph, Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- Each original equation is recovered from its designated coefficient. -/
theorem weightedGraph_coeff (e : J → ℕ) (he : Function.Injective e) (f : J → MvPolynomial I K)
    (j : J) : (weightedGraph e f).coeff (e j) = f j := by
  classical
  simp [weightedGraph, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, he.eq_iff]

/-- The weighted polynomial is zero precisely on the common zero locus of the residuals. -/
theorem map_weightedGraph_eq_zero_iff (e : J → ℕ) (he : Function.Injective e)
    (f : J → MvPolynomial I K) (v : I → K) :
    (weightedGraph e f).map (eval v) = 0 ↔ ∀ j, eval v (f j) = 0 := by
  constructor
  · intro hz j
    have h := congrArg (Polynomial.coeff · (e j)) hz
    simpa only [Polynomial.coeff_map, weightedGraph_coeff e he, Polynomial.coeff_zero] using h
  · intro h
    simp [weightedGraph, Polynomial.map_sum, h]

/-- Uniform degree bounds for the univariate weighting and each of its graph coefficients. -/
theorem weightedGraph_bounds (e : J → ℕ) (he : Function.Injective e) (B : ℕ) (hB : ∀ j, e j ≤ B)
    (f : J → MvPolynomial I K) (hf : ∀ j, (f j).totalDegree ≤ 1) :
    (weightedGraph e f).natDegree ≤ B ∧ ∀ i, ((weightedGraph e f).coeff i).totalDegree ≤ 1 := by
  classical
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
    (Polynomial.natDegree_monomial_le _).trans (hB j)), fun i => ?_⟩
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [weightedGraph_coeff e he]
    exact hf _
  · have hn (j) : e j ≠ i := fun h' => h ⟨j,h'⟩
    simp [weightedGraph, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn]

variable {ι : Type*} {h : ℕ} [Fintype ι]

/-- The graph equations enforce both the output coefficients and the selected coordinate pins. -/
noncomputable def fiberResiduals (c : ι → K) (s : Finset (Fin (h+1))) (a : Fin (h+1) → K) :
    ι ⊕ s → MvPolynomial (Option (Fin h) ⊕ ι) K :=
  Sum.elim (fun j => X (.inr j) - C (c j))
    (fun i => X (.inl ((_root_.finSuccEquiv h) i.val)) - C (a i.val))

omit [Fintype ι] in
/-- The full graph base locus of these residuals is a finite set whenever the pinned
fiber in the parameter chart is finite. -/
theorem finite_residual_base {E : Type*} [Field E] [Algebra E K]
    (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (k : Option (Fin h))
    (s : Finset (Fin (h+1))) (a : Fin (h+1) → E)
    (hpin : (VPVNP.SliceGeometry.pinnedPoints (graphFiber Y c k) s a).Finite) :
    {w ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ j, eval w (fiberResiduals c s (algebraMap E K ∘ a) j) = 0}.Finite := by
  let expand (z : Fin (h+1) → K) := Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c
  apply (hpin.image expand).subset
  intro w hw
  let z := fun i : Fin (h+1) => w (.inl ((_root_.finSuccEquiv h) i))
  have he : expand z = w := by
    funext j
    cases j with
    | inl i => simp [expand, z]
    | inr i =>
      change c i = w (.inr i)
      exact (sub_eq_zero.mp (by simpa [fiberResiduals] using hw.2 (.inl i))).symm
  refine ⟨z, ⟨?_, ?_⟩, he⟩
  · change expand z ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))
    rw [he]; exact hw.1
  · intro i hi
    exact sub_eq_zero.mp (by simpa [z, fiberResiduals] using hw.2 (.inr ⟨i,hi⟩))

omit [Fintype ι] in
/-- All fiber residuals are affine-linear, so no output degree is incurred in the
incidence algebra before composing with the parametrization. -/
theorem fiberResiduals_degree (c : ι → K) (s : Finset (Fin (h+1))) (a : Fin (h+1) → K)
    (j : ι ⊕ s) : (fiberResiduals c s a j).totalDegree ≤ 1 := by
  cases j with
  | inl j => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le
  | inr i => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchMixture.lean
section

/-!
# Finite intersection by a short tuple of weighted slices

For the actual graph chart, a bounded tuple of affine residuals is encoded in one
univariate polynomial. After adjoining its roots to the generic parameter algebra,
each graph coordinate obeys a bounded relation with the roots. A common finite
constant grid keeps one coefficient of every relation nonzero. Thus the entire
intersection is finite, including all retained points of the original graph fiber.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Incidence

variable {I K : Type*} [Field K] [IsAlgClosed K] [Fintype I] {h : ℕ}

/-- Side length sufficient for the simultaneous incidence coefficient exclusions. -/
def mixtureBound (h B n d : ℕ) : ℕ := B * n * ((h+1) * radius h B d)

omit [IsAlgClosed K] in
/-- Over a sufficiently large finite grid, the weighted equations admit exactly `h`
scalar specializations with a finite intersection on the graph. -/
theorem finite_weighted_graph_slice {E : Type*} [Field E] [Fintype E] (embed : E →+* K)
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h)) {d B : ℕ}
    (hY : ∀ i, (Y i).totalDegree ≤ d) (hh : 0 < h)
    (F : Polynomial (MvPolynomial (Option (Fin h) ⊕ I) K)) (hF : F.natDegree ≤ B)
    (hFc : ∀ j, (F.coeff j).totalDegree ≤ 1)
    (base : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite)
    (hsize : mixtureBound h B (Fintype.card (Option (Fin h) ⊕ I)) (d+1) < Fintype.card E) :
    ∃ a : Fin h → E, {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ j, (F.map (eval v)).eval (embed (a j)) = 0}.Finite := by
  classical
  obtain ⟨den, num, hden, hd, hn, hg⟩ := graphValues_rational Y k hY
  let rrel (r : Fin B) (i : Option (Fin h) ⊕ I) :=
    exists_root_relation (affineParameter h K) (graphValues Y k) den num hden
      (hd.trans (by omega : 1 ≤ d+1)) hn hg (X i) (F.coeff (r.val+1))
      (fun j : Fin (r.val+1) => F.coeff j.val) (by simp) (hFc _) (fun _ => hFc _)
  choose W hw hdeg hspec using rrel
  have hD (r : Fin B) (i : Option (Fin h) ⊕ I) :
      (W r i).totalDegree ≤ (h+1)*radius h B (d+1) := by
    apply (hdeg r i).trans
    unfold radius
    gcongr
    exact r.isLt
  obtain ⟨a, ha⟩ := finite_coordinate_strata embed W _ hw hD (by simpa [mixtureBound] using hsize)
  refine ⟨a, (base.union ha).subset ?_⟩
  intro v hv
  by_cases he : F.map (eval v) = 0
  · exact Or.inl ⟨hv.1, he⟩
  obtain ⟨r, hr, hroots⟩ := top_stratum_of_roots F v (embed ∘ a) hh hF he hv.2
  apply Or.inr
  apply Set.mem_iUnion.mpr
  refine ⟨r, fun i => ?_⟩
  have hgraph (p : MvPolynomial (Option (Fin h) ⊕ I) K) (hp : aeval (graphValues Y k) p = 0) :
      eval v p = 0 := by
    rw [← aeval_eq_eval]
    apply hv.1 p
    rw [← graphChartAlgHom_toRingHom]
    exact hp
  simpa only [eval_X] using hspec r i v (embed ∘ a) hgraph hr hroots

/-- Choose the entire tuple in an extension of singly exponential cardinality.
Every retained point survives all the cuts. -/
theorem exists_short_weighted_slice (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K]
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h)) {d B : ℕ}
    (hY : ∀ i, (Y i).totalDegree ≤ d) (hh : 0 < h)
    (F : Polynomial (MvPolynomial (Option (Fin h) ⊕ I) K)) (hF : F.natDegree ≤ B)
    (hFc : ∀ j, (F.coeff j).totalDegree ≤ 1)
    (base : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧ Nat.card E ≤ Fintype.card E₀ *
        max (mixtureBound h B (Fintype.card (Option (Fin h) ⊕ I)) (d+1)) 1 ∧
      ∃ a : Fin h → E,
        let cut := {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
          ∀ j, (F.map (eval v)).eval (a j : K) = 0}
        cut.Finite ∧ {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0} ⊆ cut := by
  obtain ⟨E, hf, hlo, hhi⟩ := exists_gridExtension E₀ K (mixtureBound h B _ (d+1))
  let := Fintype.ofFinite E
  obtain ⟨a, ha⟩ := finite_weighted_graph_slice E.subtype Y k hY hh F hF hFc base
    (by simpa only [Nat.card_eq_fintype_card] using hlo)
  exact ⟨E, hf, hhi, a, ha, fun _ hv => ⟨hv.1, by simp [hv.2]⟩⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchFiniteCuts.lean
section

/-!
# The retained point and the short weighted slices of Proposition 9.2

The same finite grid supplies the hyperplane constants and all weighted-slice scalars.
The field of definition of the original coefficients is preserved. The point on the
graph and the bounded equations used to prove the existence of the cuts need not be
encoded in the advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.SliceGeometry

variable {E₀ K I : Type*} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K] [Algebra E₀ K]
  [Fintype I] {h : ℕ}

/-- Each output has its assigned digit exponent. The extra coordinate equations use the
successive larger powers, as in the second sum of the manuscript's `Dₐ`. -/
noncomputable def residualExponent (e : I → ℕ) (B : ℕ) (s : Finset (Fin (h+1))) : I ⊕ s → ℕ :=
  Sum.elim e (fun j => B + ((Fintype.equivFin s) j).val + 1)

omit [Fintype I] in
private theorem exponent_inj (e : I → ℕ) (B : ℕ) (he : Function.Injective e) (hB : ∀ j, e j < B)
    (s : Finset (Fin (h+1))) : Function.Injective (residualExponent e B s) := by
  intro x y eq
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (he eq)
    | inr j => change e i = B + _ + 1 at eq; have := hB i; omega
  | inr i =>
    cases y with
    | inl j => change B + _ + 1 = e j at eq; have := hB j; omega
    | inr j =>
      apply congrArg Sum.inr
      apply (Fintype.equivFin s).injective
      apply Fin.ext
      change B + _ + 1 = B + _ + 1 at eq
      omega

/-- The actual slice on graph coordinates, with scalar `a` and coordinate pins `p`. -/
noncomputable def graphSliceRow {E : Type*} [Field E] (c : I → E) (s : Finset (Fin (h+1)))
    (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) : MvPolynomial (Option (Fin h) ⊕ I) E :=
  ∑ j, fiberResiduals c s p j * C (a ^ residualExponent e B s j)

/-- Every actual weighted row is affine in the graph coordinates. -/
theorem graphSliceRow_degree {E : Type*} [Field E] (c : I → E) (s : Finset (Fin (h+1)))
    (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) :
    (graphSliceRow c s p e B a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  simpa only [totalDegree_C, add_zero] using
    (totalDegree_mul (fiberResiduals c s p j) (C (a ^ residualExponent e B s j))).trans
      (Nat.add_le_add_right (fiberResiduals_degree c s p j) _)

omit [IsAlgClosed K] in
private theorem eval_row_map {E : Type*} [Field E] (i : E →+* K) (c : I → E)
    (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E)
    (z : Option (Fin h) ⊕ I → K) :
    eval z (map i (graphSliceRow c s p e B a)) =
      ((weightedGraph (residualExponent e B s) (fiberResiduals (i ∘ c) s (i ∘ p))).map (eval z)).eval (i a) := by
  rw [eval_weightedGraph]
  simp only [graphSliceRow, map_sum, map_mul, map_C, eval_C, map_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j <;> simp [fiberResiduals]

/-- Cardinality budget for the single field used for the hyperplanes and weighted rows. -/
def sliceGridBound (h d B n : ℕ) : ℕ :=
  max (fiberPinBound (h+1) (graphFiberDegree h d))
    (mixtureBound h (B+h+1) ((h+1)+n) (d+1))

/-- One finite extension, at most `h+1` coordinate pins and exactly `h` weighted rows
give a finite nonempty special fiber containing a point with the required outputs. -/
theorem exists_finite_slices (Y : I → MvPolynomial (Fin h) K) (c : I → E₀) (e : I → ℕ)
    (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : (algebraMap E₀ K) ∘ c ∈ imageClosure (Set.range (fun x : Fin h → K => fun i => eval x (Y i)))) :
    ∃ (k : Option (Fin h)) (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 ∧
      homogeneousParameters (Fin h) K k ≠ 0 ∧
      ∃ (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (a : Fin h → E),
        let D := fun i => map E.subtype (graphSliceRow ((algebraMap E₀ E) ∘ c) s p e B (a i))
        let cut := {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | ∀ i, eval v (D i) = 0}
        cut.Finite ∧ ∃ z, Sum.elim z ((algebraMap E₀ K) ∘ c) ∈ cut := by
  classical
  let ck := (algebraMap E₀ K) ∘ c
  obtain ⟨k, z, hk, _, hz⟩ := exists_graphChart_point Y ck hc
  obtain ⟨S, hS, hs⟩ := graphFiber_equations Y ck d hY k hk
  have hm : z ∘ (_root_.finSuccEquiv h) ∈ graphFiber Y ck k := by
    change Sum.elim ((z ∘ (_root_.finSuccEquiv h)) ∘ (_root_.finSuccEquiv h).symm) ck ∈ zeroLocus K _
    simpa [Function.comp_assoc] using hz
  have hv : graphFiber Y ck k = {x | ∀ q : S, eval x q.val = 0} := by simp [hs]
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (sliceGridBound h d B (Fintype.card I))
  let := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card] at hlo
  have hgrid : fiberPinBound (h+1) (graphFiberDegree h d) < Fintype.card E := (le_max_left ..).trans_lt hlo
  rw [hv] at hm
  obtain ⟨s,p,hp0,hp,_⟩ := finite_fiber_by_subfield_pins (K := E) (le_max_left ..)
    (fun q : S => q.val) (fun q => hS _ q.property) ⟨_,hm⟩ hgrid
  rw [← hv] at hp0 hp
  let idx := residualExponent e B s
  let residual := fiberResiduals ck s (E.subtype ∘ p)
  let F := weightedGraph idx residual
  have hidx : Function.Injective idx := exponent_inj e B he hB s
  have hbound (j) : idx j ≤ B+h+1 := by
    cases j with
    | inl i => exact (hB i).le.trans (by omega)
    | inr i =>
      have hj := ((Fintype.equivFin s) i).isLt
      have hcard := s.card_le_univ
      simp only [Fintype.card_coe, Fintype.card_fin] at *
      change B + _ + 1 ≤ B+h+1; omega
  obtain ⟨hFd,hFc⟩ := weightedGraph_bounds idx hidx _ hbound residual (fun j => fiberResiduals_degree ck s _ j)
  have hbase : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite := by
    simp only [F, map_weightedGraph_eq_zero_iff idx hidx]
    exact finite_residual_base Y ck k s p hp
  have hsize : mixtureBound h (B+h+1) (Fintype.card (Option (Fin h) ⊕ I)) (d+1) < Fintype.card E :=
    by simpa [Fintype.card_sum] using
      lt_of_le_of_lt (le_max_right _ _ : mixtureBound h (B+h+1) ((h+1)+Fintype.card I) (d+1) ≤
        sliceGridBound h d B (Fintype.card I)) hlo
  obtain ⟨a,ha⟩ := finite_weighted_graph_slice E.subtype Y k hY hh F hFd hFc hbase hsize
  have evalRow (w : Option (Fin h) ⊕ I → K) (j : Fin h) :
      eval w (map E.subtype (graphSliceRow ((algebraMap E₀ E) ∘ c) s p e B (a j))) =
        (F.map (eval w)).eval (E.subtype (a j)) :=
    eval_row_map (E := E) E.subtype _ s p e B (a j) w
  refine ⟨k,E,hE,hhi,hk,s,p,a,?_,?_⟩
  · apply ha.subset
    intro w hw
    exact ⟨hw.1, fun j => (evalRow w j).symm.trans (hw.2 j)⟩
  · obtain ⟨z',hz'⟩ := hp0
    let w := Sum.elim (z' ∘ (_root_.finSuccEquiv h).symm) ck
    have hzero : ∀ j, eval w (residual j) = 0 := by
      intro j
      cases j with
      | inl i => simp [residual, w, fiberResiduals]
      | inr i =>
        simp only [residual, w, fiberResiduals, Sum.elim_inr, eval_sub, eval_X, eval_C,
          Sum.elim_inl, Function.comp_apply, Equiv.symm_apply_apply, sub_eq_zero]
        exact hz'.2 i.val i.property
    refine ⟨_,hz'.1,fun j => ?_⟩
    have h0 := (map_weightedGraph_eq_zero_iff idx hidx residual w).mpr hzero
    exact (evalRow w j).trans (by simp only [F, h0, Polynomial.eval_zero])

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchParseFamily.lean
section

/-!
# The actual degree-component coefficient table for the branch construction

The graph chart uses a finite numbering of the grammar labels. Its output coordinates
remain the entire degree component, including nonsquarefree monomials. The weighted
equations use the exponents in base `n+1` specified in Section 9.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable BranchSpecialization

/-- Label dimension of the universal table on `v` variables and degree `k+1`. -/
abbrev parameterCount (v k s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin v) (State (Fin v) s) (k+1))

/-- Actual coefficient map over any specified field, with the grammar labels numbered. -/
noncomputable def numberedTable (K : Type*) [Field K] (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) : MvPolynomial (Fin (parameterCount v k s)) K :=
  rename (Fintype.equivFin _) (map (Int.castRingHom K) (table (Fin v) k s ν))

/-- Numbering the parameters and casting the coefficients preserves the parse-degree bound. -/
theorem numberedTable_degree (K : Type*) [Field K] (v k s : ℕ) (ν : DegreeMonomial (Fin v) (k+1)) :
    (numberedTable K v k s ν).totalDegree ≤ 2*k+1 :=
  (totalDegree_rename_le ..).trans ((Finset.sup_mono (support_map_subset _ _)).trans (table_degree_le _ _ _ _))

/-- A nonempty variable set supplies a terminal label and a nonempty parameter chart. -/
theorem parameterCount_pos {v : ℕ} (hv : 0 < v) (k s : ℕ) : 0 < parameterCount v k s := by
  let : Nonempty (GrammarLabel (Fin v) (State (Fin v) s) (k+1)) := ⟨Sum.inl (0,⟨0,hv⟩)⟩
  exact Fintype.card_pos

/-- The genuine digit exponents distinguish the entire degree component. -/
theorem degreeMonomial_digits (v k : ℕ) :
    Function.Injective (fun ν : DegreeMonomial (Fin v) (k+1) => digitExponent (k+2) ν.val) ∧
      ∀ ν : DegreeMonomial (Fin v) (k+1), digitExponent (k+2) ν.val < (k+2)^v := by
  have hd (ν : DegreeMonomial (Fin v) (k+1)) (j) : ν.val j < k+2 :=
    (Finsupp.le_degree j ν.val).trans_lt (by rw [ν.property]; omega)
  refine ⟨fun p q hp => Subtype.ext (DFunLike.ext' (digitExponent_inj (by omega) (hd p) (hd q) hp)),
    fun p => digitExponent_lt (by omega) (hd p)⟩

/-- Renaming the label parameters by their enumeration preserves the actual image set. -/
theorem numberedTable_image (K : Type*) [Field K] (v k s : ℕ) :
    polynomialImage (numberedTable K v k s) =
      polynomialImage (fun i => map (Int.castRingHom K) (table (Fin v) k s i)) :=
  polynomialImage_rename (Fintype.equivFin _) _

/-- The field change of the numbered table is the coefficientwise extension of the table. -/
theorem numberedTable_map {E K : Type*} [Field E] [Field K] (i : E →+* K) (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) :
    map i (numberedTable E v k s ν) = numberedTable K v k s ν := by
  rw [numberedTable, numberedTable, map_rename, map_map]
  exact congrArg (rename _) (congrArg (fun f : ℤ →+* K => map f (table (Fin v) k s ν))
    (Subsingleton.elim ..))

/-- The §9 input for every integral polynomial supplied by a genuine degree-component
border approximation, over the algebraic closure of the original field. -/
theorem numbered_table_closure_of_borderApprox {F : Type*} [Field F] (v k s : ℕ)
    (p : MvPolynomial (Fin v) ℤ)
    (hp : BorderApprox (k+1) s (map (Int.castRingHom F) p)) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) p ∈ imageClosure
      (polynomialImage (numberedTable (AlgebraicClosure F) v k s)) := by
  rw [numberedTable_image]
  exact tableClosure_of_borderApprox_int p k s hp

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueParseReindex.lean
section

/-!
# Numbering the variables and states of the residue coefficient table

The integral table in the branch argument has numbered input variables. The diagonal
queries use paired variables. Relabeling all terminal and binary productions transports
the entire table, including every nonsquarefree degree-component query.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar

variable {V W H J : Type*}

/-- Relabel the variables of a degree-component monomial without changing its degree. -/
noncomputable def degreeEquiv (e : V ≃ W) (d : ℕ) : DegreeMonomial V d ≃ DegreeMonomial W d :=
  (Finsupp.equivCongrLeft e).subtypeEquiv fun a => by
    change a.degree = d ↔ (Finsupp.equivCongrLeft e a).degree = d
    rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- The underlying exponent vector is transported by the same variable map. -/
theorem degreeEquiv_val (e : V ≃ W) {d : ℕ} (μ : DegreeMonomial V d) :
    (degreeEquiv e d μ).val = μ.val.mapDomain e := Finsupp.equivMapDomain_eq_mapDomain e μ.val

/-- Renaming a formal polynomial transports every full degree-component coefficient. -/
theorem coefficient_reindex {K : Type*} [CommSemiring K] (e : V ≃ W) {d : ℕ}
    (P : MvPolynomial V K) (μ : DegreeMonomial V d) :
    (rename e P).coeff (degreeEquiv e d μ).val = P.coeff μ.val := by
  rw [degreeEquiv_val, coeff_rename_mapDomain e e.injective]

/-- Relabel a terminal's variable and state, and the three states of a binary production.
The degree layer and ordered split index are fixed. -/
def labelEquiv (e : V ≃ W) (h : H ≃ J) (n : ℕ) :
    GrammarLabel V H n ≃ GrammarLabel W J n :=
  (h.prodCongr e).sumCongr (Equiv.sigmaCongrRight fun d =>
    h.prodCongr ((Equiv.refl (Fin d.val)).prodCongr (h.prodCongr h)))

variable [Fintype V] [Fintype W] [Fintype H] [Fintype J]

/-- The layer polynomial of the universal grammar is equivariant in the variables and states.
Its coefficient ring is renamed by the induced equivalence of grammar labels. -/
theorem eval_reindex (e : V ≃ W) (h : H ≃ J) {n : ℕ} (d : Fin n) (i : H) :
    (universalGrammar W J n).eval d (h i) = rename e
      (map (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).eval d i)) := by
  have ht (i : H) (v : V) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).terminal i v) =
      (universalGrammar W J n).terminal (h i) (e v) := rename_X _ _
  have hb (d : Fin n) (i : H) (b : Fin d.val) (j k : H) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).binary d i b j k) =
      (universalGrammar W J n).binary d (h i) b (h j) (h k) := rename_X _ _
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing i with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [(universalGrammar W J n).eval_terminal hd, (universalGrammar V H n).eval_terminal hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, rename_C, rename_X, ht]
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    · rw [(universalGrammar W J n).eval_binary hd, (universalGrammar V H n).eval_binary hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, rename_C, hb]
      symm
      apply Finset.sum_congr rfl
      intro b _
      apply Fintype.sum_equiv h
      intro j
      apply Fintype.sum_equiv h
      intro k
      rw [← ih (leftDegree d b) (leftDegree_lt d b) j, ← ih (rightDegree d b) (rightDegree_lt d b) k]

/-- The state cast preserves the numerical index of every shared-circuit grammar state. -/
def stateEquiv (e : V ≃ W) (s : ℕ) : State V s ≃ State W s :=
  finCongr (by rw [Fintype.card_congr e])

/-- The state read by the universal coefficient table is preserved. -/
theorem stateEquiv_zero (e : V ≃ W) (s : ℕ) : stateEquiv e s 0 = 0 := rfl

/-- Transport the full degree-component table between any two enumerations of the input
variables, preserving each coefficient as a formal integer polynomial in the production labels. -/
theorem table_reindex (e : V ≃ W) (k s : ℕ) (μ : DegreeMonomial V (k + 1)) :
    table W k s (degreeEquiv e (k + 1) μ) =
      rename (labelEquiv e (stateEquiv e s) (k + 1)) (table V k s μ) := by
  unfold table coordinate
  rw [← stateEquiv_zero e s, eval_reindex e (stateEquiv e s), coefficient_reindex, coeff_map]
  rfl

/-- Row-major numbering of the two variables at each input position. -/
def pairedNumbering (n : ℕ) : (Fin n × Bool) ≃ Fin (2 * n) :=
  ((Equiv.refl (Fin n)).prodCongr finTwoEquiv.symm).trans (finProdFinEquiv.trans
    (finCongr (Nat.mul_comm n 2)))

/-- Carry production labels to the precise numbered chart coordinates used in §9. -/
noncomputable def numberedLabelEquiv {v : ℕ} (e : V ≃ Fin v) (k s : ℕ) :
    GrammarLabel V (State V s) (k + 1) ≃ Fin (Branch.parameterCount v k s) :=
  (labelEquiv e (stateEquiv e s) (k + 1)).trans (Fintype.equivFin _)

/-- The branch's numbered coefficient map is the label renaming of the unnumbered
integral parse table, after extension of its coefficients to the selected field. -/
theorem numberedTable_reindex (K : Type*) [Field K] {v : ℕ} (e : V ≃ Fin v)
    (k s : ℕ) (μ : DegreeMonomial V (k+1)) :
    Branch.numberedTable K v k s (degreeEquiv e (k+1) μ) =
      rename (numberedLabelEquiv e k s) (map (Int.castRingHom K) (table V k s μ)) := by
  rw [Branch.numberedTable, table_reindex e, map_rename, rename_rename]
  rfl

end ParseTable

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochConcentration.lean
section

/-!
# Concentration of independent pack motions

In §6 a single motion moves a whole pack, so bins inside a pack may be perfectly
correlated. Independence is needed only across packs. Here the distribution of
each motion is any finite distribution, including the finite frame list followed
by a uniform deck translation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped BigOperators

variable {I M B : Type*} [Fintype I] [Fintype M] [Fintype B]

/-- The mean count in one bin of one pack. -/
noncomputable def motionMean (p : I → M → ℝ) (x : I → M → B → ℝ) (i : I) (b : B) : ℝ :=
  ∑ m, p i m * x i m b

/-- The squared Euclidean norm of a bin array. -/
noncomputable def binEnergy (x : B → ℝ) : ℝ := ∑ b, (x b) ^ 2

private theorem product_moment [DecidableEq I] (p f : I → M → ℝ) :
    (∑ ω : I → M, (∏ i, p i (ω i)) * ∏ i, f i (ω i)) =
      ∏ i, ∑ m, p i m * f i m := by
  simp only [← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- The expectation of a function of one coordinate in the finite product law is its marginal mean. -/
theorem single_moment [DecidableEq I] (p : I → M → ℝ) (hp : ∀ i, ∑ m, p i m = 1)
    (i : I) (f : M → ℝ) :
    (∑ ω : I → M, (∏ k, p k (ω k)) * f (ω i)) = ∑ m, p i m * f m := by
  have h (j : I) : (∑ m, p j m * (if j = i then f m else 1)) =
      if j = i then ∑ m, p j m * f m else 1 := by
    by_cases he : j = i <;> simp [he, hp]
  simpa only [Fintype.prod_ite_eq', h] using
    product_moment p (fun j m => if j = i then f m else 1)

private theorem mixed_moment [DecidableEq I] (p : I → M → ℝ)
    {i j : I} (hij : i ≠ j) (f g : M → ℝ) (hf : ∑ m, p i m * f m = 0) :
    (∑ ω : I → M, (∏ k, p k (ω k)) * (f (ω i) * g (ω j))) = 0 := by
  have h := product_moment p (fun k m =>
    (if k = i then f m else 1) * (if k = j then g m else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  rw [h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hij] using hf)

/-- Under the product distribution, the squared deviations of independent
centered pack counts add exactly, even if the bins within each pack are correlated. -/
theorem independent_bin_variance [DecidableEq I] (p : I → M → ℝ)
    (hp : ∀ i, ∑ m, p i m = 1) (z : I → M → B → ℝ)
    (hz : ∀ i b, ∑ m, p i m * z i m b = 0) :
    (∑ ω : I → M, (∏ i, p i (ω i)) * binEnergy (fun b => ∑ i, z i (ω i) b)) =
      ∑ i, ∑ m, p i m * binEnergy (z i m) := by
  have point (b : B) :
      (∑ ω : I → M, (∏ i, p i (ω i)) * (∑ i, z i (ω i) b) ^ 2) =
        ∑ i, ∑ m, p i m * (z i m b) ^ 2 := by
    simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · exact single_moment p hp i (fun m => z i m b * z i m b)
    · intro j _ hji
      exact mixed_moment p (Ne.symm hji) _ (fun m => z j m b) (hz i b)
    · simp
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [point]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem weighted_energy_center (p : M → ℝ) (hp : ∑ m, p m = 1)
    (x : M → B → ℝ) :
    (∑ m, p m * binEnergy (fun b => x m b - ∑ a, p a * x a b)) =
      (∑ m, p m * binEnergy (x m)) - binEnergy (fun b => ∑ a, p a * x a b) := by
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun m b => p m * (x m b)^2), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  let u := ∑ a, p a * x a b
  change (∑ m, p m * (x m b - u)^2) = (∑ m, p m * (x m b)^2) - u^2
  calc
    _ = ∑ m, (p m * (x m b)^2 - (p m * x m b) * (2 * u) + p m * u^2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul, hp]; change _ - u * (2 * u) + 1 * u^2 = _; ring

/-- A positive-weight sample attains at most the mean of any observable on the finite law. -/
theorem exists_le_weighted (p f : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    (h1 : ∑ m, p m = 1) :
    ∃ m, 0 < p m ∧ f m ≤ ∑ a, p a * f a := by
  have hpos : 0 < ∑ m, p m := by rw [h1]; norm_num
  obtain ⟨k, hk, hkpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun m _ => hp m)).mp hpos
  by_contra! hn
  let v := ∑ a, p a * f a
  have hlt : (∑ a, p a * v) < ∑ a, p a * f a :=
    Finset.sum_lt_sum (fun a _ => by
      by_cases h : p a = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hn a (lt_of_le_of_ne (hp a) (Ne.symm h))).le (hp a))
      ⟨k, hk, mul_lt_mul_of_pos_left (hn k hkpos) hkpos⟩
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  exact lt_irrefl v hlt

/-- Conditional-expectation step used to find the motions on p. 21. Given the
sum `prior` of previously selected centered arrays, a supported motion for the
next pack incurs at most its unconditional squared-deviation budget. -/
theorem choose_next_motion (p : M → ℝ) (hp : ∀ m, 0 ≤ p m) (hp1 : ∑ m, p m = 1)
    (prior : B → ℝ) (z : M → B → ℝ) (hz : ∀ b, ∑ m, p m * z m b = 0) :
    ∃ m, 0 < p m ∧ binEnergy (fun b => prior b + z m b) ≤
      binEnergy prior + ∑ a, p a * binEnergy (z a) := by
  have h (b : B) : (∑ m, p m * (prior b + z m b)^2) =
      (prior b)^2 + ∑ m, p m * (z m b)^2 := calc
    _ = ∑ m, (p m * (prior b)^2 + (p m * z m b) * (2 * prior b) + p m * (z m b)^2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul, hp1, hz]; ring
  obtain ⟨m, hm, hv⟩ := exists_le_weighted p (fun m => binEnergy (fun b => prior b + z m b)) hp hp1
  refine ⟨m, hm, hv.trans_eq ?_⟩
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun b m => p m * (z m b)^2)]

/-- Equation (6.2). A single joint placement controls all bin errors together.
Here `tiles` is the number of output tiles and `radius` is the uniform bound
on the tile-normalized norm of one moved pack (the manuscript's `C Xmax`). -/
theorem exists_concentrated_motions [Nonempty I]
    (p : I → M → ℝ) (hp : ∀ i m, 0 ≤ p i m) (hp1 : ∀ i, ∑ m, p i m = 1)
    (x : I → M → B → ℝ) {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i m, tiles * binEnergy (x i m) ≤ radius ^ 2) :
    ∃ ω : I → M, Real.sqrt tiles *
        Real.sqrt (binEnergy (fun b =>
          (∑ i, x i (ω i) b) / Fintype.card I -
          (∑ i, motionMean p x i b) / Fintype.card I)) ≤ radius / Real.sqrt (Fintype.card I) := by
  classical
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast (Fintype.card_pos (α := I))
  let z := fun i m b => x i m b - motionMean p x i b
  have hz i b : ∑ m, p i m * z i m b = 0 := by
    simp [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, motionMean]
  let w := fun ω : I → M => ∏ i, p i (ω i)
  have hw : ∑ ω, w ω = 1 := by simp [w, ← Fintype.prod_sum, hp1]
  obtain ⟨ω, _, hω⟩ := exists_le_weighted w (fun ω => binEnergy (fun b => ∑ i, z i (ω i) b))
    (fun _ => Finset.prod_nonneg fun _ _ => hp _ _) hw
  change binEnergy _ ≤ ∑ ω : I → M, (∏ i, p i (ω i)) * binEnergy _ at hω
  rw [independent_bin_variance p hp1 z hz] at hω
  have hi (i : I) : tiles * (∑ m, p i m * binEnergy (z i m)) ≤ radius^2 := by
    have hc : (∑ m, p i m * binEnergy (z i m)) ≤ ∑ m, p i m * binEnergy (x i m) := by
      rw [show (∑ m, p i m * binEnergy (z i m)) = _ from
        weighted_energy_center (p i) (hp1 i) (x i)]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      _ ≤ tiles * (∑ m, p i m * binEnergy (x i m)) := mul_le_mul_of_nonneg_left hc ht
      _ = ∑ m, p i m * (tiles * binEnergy (x i m)) := by simp only [Finset.mul_sum, mul_left_comm]
      _ ≤ ∑ m, p i m * radius ^ 2 :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hbound i m) (hp i m)
      _ = radius ^ 2 := by rw [← Finset.sum_mul, hp1, one_mul]
  let e := binEnergy (fun b => ∑ i, z i (ω i) b)
  have he : tiles * e ≤ k * radius ^ 2 := calc
    _ ≤ tiles * (∑ i, ∑ m, p i m * binEnergy (z i m)) := mul_le_mul_of_nonneg_left hω ht
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ _i : I, radius ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp [k]
  refine ⟨ω, ?_⟩
  have hn : binEnergy (fun b => (∑ i, x i (ω i) b) / k - (∑ i, motionMean p x i b) / k) =
      e / k ^ 2 := by
    unfold e binEnergy
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [z]
    rw [← sub_div, div_pow, Finset.sum_sub_distrib]
  have he0 : 0 ≤ e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hn, Real.sqrt_div he0, Real.sqrt_sq hk.le,
    ← mul_div_assoc, ← Real.sqrt_mul ht, div_le_div_iff₀ hk (Real.sqrt_pos.2 hk)]
  have hroot := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul hk.le, Real.sqrt_sq hr] at hroot
  calc
    _ ≤ (Real.sqrt k * radius) * Real.sqrt k := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = radius * k := by rw [mul_comm (Real.sqrt k) radius, mul_assoc, Real.mul_self_sqrt hk.le]

/-- Distributing tile counts to bins with at most `degree` predecessor tiles
in each bin increases the squared norm by at most that factor. An input tile
may distribute its bits across several output bins. -/
theorem binEnergy_of_local_placement {A : Type*} [Fintype A] (source : A → ℝ)
    (neighbors : B → Finset A) (flow : A → B → ℝ) {degree : ℝ}
    (hdeg : ∀ b, ((neighbors b).card : ℝ) ≤ degree) (hd : 0 ≤ degree)
    (hf : ∀ a b, 0 ≤ flow a b) (hm : ∀ a, ∑ b, flow a b ≤ source a) :
    binEnergy (fun b => ∑ a ∈ neighbors b, flow a b) ≤ degree * binEnergy source := by
  classical
  have hb (b : B) : (∑ a ∈ neighbors b, flow a b)^2 ≤ degree * (∑ a, (flow a b)^2) := calc
    _ ≤ ((neighbors b).card : ℝ) * (∑ a ∈ neighbors b, (flow a b)^2) :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ degree * (∑ a, (flow a b)^2) :=
      mul_le_mul (hdeg b) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd
  have ha (a : A) : (∑ b, (flow a b)^2) ≤ (source a)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => hf a b)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun b _ => hf a b)) (hm a) 2)
  calc
    _ ≤ ∑ b, degree * (∑ a, (flow a b)^2) := Finset.sum_le_sum fun b _ => hb b
    _ = degree * (∑ a, ∑ b, (flow a b)^2) := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha a) hd

/-- A mean count array with uniformly bounded mass per tile has normalized
Euclidean norm at most its total mass bound. -/
theorem uniform_tile_mean_norm {T : Type*} [Fintype T] [Nonempty T]
    (g : T × B → ℝ) (hg : ∀ t b, 0 ≤ g (t, b)) {mass : ℝ} (hm : 0 ≤ mass)
    (hu : ∀ t, ∑ b, g (t,b) ≤ mass / Fintype.card T) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ mass := by
  let k : ℝ := Fintype.card T
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos (α := T))
  have hb t : ∑ b, (g (t,b))^2 ≤ (mass / k)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => hg t b).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => hg t b) (hu t) 2)
  have he : binEnergy g ≤ k * (mass / k)^2 := calc
    _ = ∑ t, ∑ b, (g (t,b))^2 := Fintype.sum_prod_type _
    _ ≤ ∑ _ : T, (mass / k)^2 := Finset.sum_le_sum fun t _ => hb t
    _ = _ := by simp [k]
  rw [← Real.sqrt_mul hk.le, Real.sqrt_le_iff]
  refine ⟨hm, (mul_le_mul_of_nonneg_left he hk.le).trans_eq ?_⟩
  field_simp

/-- Cauchy–Schwarz turns the tile-normalized Euclidean estimate into a bound
on the total absolute error, with a constant depending only on the number of
relative addresses per tile. -/
theorem tile_l1_le {T : Type*} [Fintype T] (x : T × B → ℝ) :
    (∑ a, |x a|) ≤ Real.sqrt (Fintype.card B) *
      (Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x)) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |x a|)
  rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] at h
  simp only [sq_abs] at h
  have hs := Real.le_sqrt_of_sq_le h
  simpa only [binEnergy, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc, mul_left_comm] using hs

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochStep.lean
section

/-!
# Quantitative estimates for one combining step

These are the two estimates in (6.3). Their inputs separate the profile's
geometric saving, the finite-motion mean estimate, and the deviations bounded
in (6.2). In particular the error from integer pooling is divided by the
number of packs. The concentration estimate allows new incidences to be
duplicated among boundedly many neighboring tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {T B J : Type*} [Fintype T] [Fintype B] [Fintype J] [Nonempty J]

/-- The length estimate in (6.3), retaining the precise pooling cost and the
weighted variation constant for the actual bin arrays. -/
theorem normalized_length_saving (A : J → Equiv.Perm (T × B)) (length : T × B → ℝ)
    {h : ℝ} (hlen : ∀ b, 0 ≤ length b ∧ length b ≤ h) (hh : 0 ≤ h)
    (hpres : ∀ j b, length (A j b) = length b)
    (counts : T × B → ℕ) (mean : T × B → ℝ) {K ν W out err : ℝ} (hK : 0 < K) (hν : 0 ≤ ν)
    {m : ℕ} (hm : 0 < m)
    (hmean : W / 2 ≤ matchedLength A length mean)
    (hdev : Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun b => counts b / K - mean b)) ≤ err)
    (hsave : out / K ≤ W - ν * ((∑ b, length b * pooledBits m (fun j => counts (A j b))) / K)) :
    out / K ≤ (1 - ν / 2) * W +
        ν * (Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err))) +
        ν * ((∑ b, length b * (Fintype.card J * m : ℕ)) / K) := by
  let s : T × B → ℝ := fun b => counts b / K
  let error := fun b => s b - mean b
  let pooled := ∑ b, length b * pooledBits m (fun j => counts (A j b))
  let loss := ∑ b, length b * (Fintype.card J * m : ℕ)
  have herr : (∑ b, |error b|) ≤ Real.sqrt (Fintype.card B) * err :=
    (tile_l1_le error).trans (mul_le_mul_of_nonneg_left hdev (Real.sqrt_nonneg _))
  have htotal : (∑ b, length b * |error b|) ≤ h * (Real.sqrt (Fintype.card B) * err) := by
    calc
      _ ≤ ∑ b, h * |error b| := sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hlen b).2 (abs_nonneg _)
      _ = h * ∑ b, |error b| := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left herr hh
  have hlip := matchedLength_lipschitz A length s mean (fun b => (hlen b).1) hpres
  have hdiff := (abs_le.mp hlip).1
  have hweight := mul_le_mul_of_nonneg_left htotal
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
  have hmatch : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) ≤
      matchedLength A length s := by
    change _ ≤ Fintype.card J * ∑ b, length b * |s b - mean b| at hlip
    dsimp [error] at hweight
    linarith
  have hpool := pooledLength_loss_le A length counts hm (fun b => (hlen b).1)
  change matchedLength A length (fun b => counts b) - pooled ≤ loss at hpool
  have hscaled := div_le_div_of_nonneg_right hpool hK.le
  rw [sub_div, ← matchedLength_div A length (fun b => (counts b : ℝ)) hK.le] at hscaled
  have hcombined : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) -
      loss / K ≤ pooled / K := by
    change matchedLength A length s - pooled / K ≤ loss / K at hscaled
    linarith
  have hweighted := mul_le_mul_of_nonneg_left hcombined hν
  change out / K ≤ W - ν * (pooled / K) at hsave
  change out / K ≤ (1 - ν / 2) * W + _ + ν * (loss / K)
  linarith

private theorem sqrt_binEnergy_triangle {α : Type*} [Fintype α] (x y : α → ℝ) :
    Real.sqrt (binEnergy (fun a => x a + y a)) ≤
      Real.sqrt (binEnergy x) + Real.sqrt (binEnergy y) := by
  have hx : 0 ≤ binEnergy x := sum_nonneg fun a _ => sq_nonneg (x a)
  have hy : 0 ≤ binEnergy y := sum_nonneg fun a _ => sq_nonneg (y a)
  have hid : binEnergy (fun a => x a + y a) = binEnergy x + binEnergy y + 2 * ∑ a, x a * y a := by
    simp only [binEnergy, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    ring
  have hxy := Real.sum_mul_le_sqrt_mul_sqrt univ x y
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hid]
  change _ ≤ Real.sqrt (binEnergy x) * Real.sqrt (binEnergy y) at hxy
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The concentration estimate in (6.3) for profile replacements with
bounded neighboring source and output tiles. -/
theorem normalized_concentration [DecidableEq (T × B)]
    (near : T → Finset (T × B)) (s g : T × B → ℝ) (new : T → ℝ)
    (fanIn fanOut : ℕ) {W err : ℝ} (hnew : ∀ t, 0 ≤ new t)
    (hload : ∀ t, new t ≤ ∑ b ∈ near t, s b)
    (hIn : ∀ t, (near t).card ≤ fanIn)
    (hOut : ∀ b, (univ.filter fun t => b ∈ near t).card ≤ fanOut)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun b => s b - g b)) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy new) ≤
      Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  have hloc := sum_sq_locality near s new fanIn fanOut hnew hload hIn hOut
  change binEnergy new ≤ _ * binEnergy s at hloc
  have hs := Real.sqrt_le_sqrt hloc
  rw [Real.sqrt_mul (by positivity)] at hs
  have htri := sqrt_binEnergy_triangle g (fun b => s b - g b)
  simp only [add_sub_cancel] at htri
  calc
    _ ≤ Real.sqrt (Fintype.card T) * (Real.sqrt ((fanIn : ℝ) * fanOut) * Real.sqrt (binEnergy s)) :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((fanIn : ℝ) * fanOut) * (Real.sqrt (Fintype.card T) *
        (Real.sqrt (binEnergy g) + Real.sqrt (binEnergy (fun b => s b - g b)))) := by
      rw [mul_left_comm]
      gcongr
    _ ≤ _ := by rw [mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add hmean hdev) (Real.sqrt_nonneg _)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDeckEnergy.lean
section

/-! # The true score increment controls the next pack's contribution to (6.2)

The candidate selector and the deck refinement together give an increment no
larger than the full one-pack expectation. Averaging the cross term cancels it
against the actual pack mean, even though all cable bits of the pack move
together. The squared norm of the mean is then subtracted from the raw budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J]

/-- Squared norm on the tile and relative-bin arrays, in exact rational arithmetic. -/
def energy (f : B → G → ℚ) : ℚ := ∑ b, ∑ g, (f b g)^2

/-- Squared norm of the current centered counts in the physical bank. -/
def bankEnergy (A : B → G → ℕ) (base : B → ℚ) := energy (fun b g => (A b g : ℚ) - base b)

/-- One pack's raw second-moment budget, using only the finite candidates. Deck translation
preserves each candidate's raw squared norm. -/
def rawBudget (prob : J → ℚ) (C : J → B → G → ℕ) : ℚ :=
  ∑ j, prob j * energy (fun b g => (C j b g : ℚ))

private def sampleWeight (prob : J → ℚ) (s : J × G) : ℚ := prob s.1 / Fintype.card G

private theorem mass (prob : J → ℚ) (hp : ∑ j, prob j = 1) : ∑ s : J × G, sampleWeight prob s = 1 := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [sampleWeight, Fintype.sum_prod_type, nsmul_eq_mul, mul_div_cancel₀ _ hn, hn] using hp

omit [Fintype B] in
private theorem firstMoment (prob : J → ℚ) (C : J → B → G → ℕ) (b : B) (x : G) :
    (∑ s : J × G, sampleWeight prob s * C s.1 b (s.2*x)) = PackedDeckMean.mean prob C b 1 := by
  rw [PackedDeckMean.mean_eq prob C b 1, ← PackedDeckMean.mean_eq prob C b x]
  simp only [sampleWeight, Fintype.sum_prod_type, ← Finset.mul_sum, div_eq_mul_inv, PackedDeckMean.mean]
  apply sum_congr rfl
  intro j _
  ring

private theorem scalarVariance {S : Type*} [Fintype S] (p f : S → ℚ) (μ z : ℚ)
    (hp : ∑ s, p s = 1) (hf : ∑ s, p s*f s = μ) :
    (∑ s, p s*((f s-μ)^2 + 2*z*(f s-μ))) = (∑ s, p s*(f s)^2) - μ^2 := by
  have ht (s : S) : p s*((f s-μ)^2+2*z*(f s-μ)) =
      p s*(f s)^2 + (p s*f s)*(2*z-2*μ) + p s*(μ^2-2*z*μ) := by ring
  simp only [ht, sum_add_distrib, ← sum_mul, hf, hp, one_mul]
  ring

private theorem translate_energy (C : B → G → ℕ) (h : G) :
    energy (fun b g => (C b (h*g) : ℚ)) = energy (fun b g => (C b g : ℚ)) := by
  unfold energy
  apply sum_congr rfl
  intro b _
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => (C b g : ℚ)^2)

/-- The expected rational increment is the raw budget minus exactly the squared pack mean.
In particular, prior centered counts make no contribution to this expectation. -/
theorem average_increment (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) :
    let μ := fun b => PackedDeckMean.mean prob C b 1
    (∑ j, prob j * uniformScore A (C j) base μ) = rawBudget prob C - energy (fun (b : B) (_ : G) => μ b) := by
  intro μ
  let p := sampleWeight (G := G) prob
  let f (s : J × G) (b : B) (x : G) : ℚ := C s.1 b (s.2*x)
  let z (b : B) (x : G) : ℚ := (A b x : ℚ) - base b
  have average (g : J × G → ℚ) :
      (∑ j, prob j*((∑ h, g (j,h)) / Fintype.card G)) = ∑ s, p s*g s := by
    simp only [Fintype.sum_prod_type, p, sampleWeight, ← mul_sum, div_eq_mul_inv]
    apply sum_congr rfl
    intro j _
    ring
  let inc (s : J × G) := increment z (fun b g => (C s.1 b g : ℚ)) μ s.2
  change (∑ j, prob j*((∑ h, inc (j,h)) / Fintype.card G)) = _
  rw [average inc]
  change (∑ s, p s * ∑ b, ∑ x, ((f s b x-μ b)^2+2*z b x*(f s b x-μ b))) = _
  have cent (b : B) (x : G) := scalarVariance p (fun s => f s b x) (μ b) (z b x)
    (mass prob hp) (firstMoment prob C b x)
  calc
    _ = ∑ b, ∑ x, ∑ s, p s*((f s b x-μ b)^2 + 2*z b x*(f s b x-μ b)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b, ∑ x, ((∑ s, p s*(f s b x)^2) - μ b^2) := by simp only [cent]
    _ = (∑ s, p s*energy (f s)) - energy (fun (b : B) (_ : G) => μ b) := by
      simp only [energy, sum_sub_distrib, mul_sum]
      congr 1
      rw [sum_comm (f := fun s : J × G => fun b : B => ∑ x : G, p s * f s b x ^ 2)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [f, translate_energy, Fintype.sum_prod_type, p, sampleWeight, sum_const, card_univ,
        nsmul_eq_mul, rawBudget]
      have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      congr 1
      apply sum_congr rfl
      intro j _
      field_simp

/-- Applying a selected candidate and translation to the physical count bank changes its squared
deviation by the exact score increment. -/
theorem bank_step (A C : B → G → ℕ) (base μ : B → ℚ) (h : G) :
    bankEnergy (fun b x => A b x + C b (h*x)) (fun b => base b+μ b) =
      bankEnergy A base + increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C b g : ℚ)) μ h := by
  simp only [bankEnergy, energy, increment, Nat.cast_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun _ _ => by ring

/-- The actual motion chosen by the finite-list and digit circuits spends at most this pack's
raw energy budget. The hypothesis is their verified one-pack score comparison. -/
theorem bank_step_le (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) (j : J) (h : G)
    (picked : increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C j b g : ℚ))
        (fun b => PackedDeckMean.mean prob C b 1) h ≤
      ∑ u, prob u * uniformScore A (C u) base (fun b => PackedDeckMean.mean prob C b 1)) :
    bankEnergy (fun b x => A b x+C j b (h*x)) (fun b => base b+PackedDeckMean.mean prob C b 1) ≤
      bankEnergy A base + rawBudget prob C := by
  rw [bank_step]
  apply add_le_add_right
  exact picked.trans ((average_increment prob hp A C base).le.trans (sub_le_self _
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDeckEnergyRun.lean
section

/-! # Telescoping the chosen motions over the actual sequence of count banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

/-- Successive updated banks contain the chosen translated raw counts and exact accumulated
means. The final squared deviation is bounded by the sum of the one-pack raw budgets. -/
theorem run_energy (prob : Fin K → J → ℚ) (hp : ∀ i, ∑ j, prob i j = 1)
    (C : Fin K → J → B → G → ℕ) (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ)
    (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (picked : ∀ (i : Fin K), increment (fun b g => (bank i.val b g : ℚ)-base i.val b)
        (fun b g => (C i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean (prob i) (C i) b 1) (deck i) ≤
      ∑ j, prob i j * uniformScore (bank i.val) (C i j) (base i.val)
        (fun b => PackedDeckMean.mean (prob i) (C i) b 1)) :
    bankEnergy (bank K) (base K) ≤ ∑ i, rawBudget (prob i) (C i) := by
  let budget (j : ℕ) := if h : j < K then rawBudget (prob ⟨j,h⟩) (C ⟨j,h⟩) else 0
  have cumulative (t : ℕ) (ht : t ≤ K) : bankEnergy (bank t) (base t) ≤ ∑ j ∈ range t, budget j := by
    induction t with
    | zero => simp [bankEnergy, energy, start]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have hb : bank (t+1) = fun b g => bank t b g + C i (choice i) b (deck i*g) :=
        funext fun b => funext (update i b)
      have hμ : base (t+1) = fun b => base t b + PackedDeckMean.mean (prob i) (C i) b 1 :=
        funext (means i)
      rw [hb,hμ,sum_range_succ]
      have hc : budget t = rawBudget (prob i) (C i) := by simp [budget, i, show t < K from ht]
      rw [hc]
      exact (bank_step_le (prob i) (hp i) (bank t) (C i) (base t) (choice i) (deck i) (picked i)).trans
        (add_le_add (ih (Nat.le_of_lt ht)) le_rfl)
  have full : (∑ i : Fin K, rawBudget (prob i) (C i)) = ∑ j ∈ range K, budget j := by
    rw [← Fin.sum_univ_eq_sum_range budget]
    exact sum_congr rfl fun i _ => by simp [budget, i.isLt]
  rw [full]
  exact cumulative K le_rfl

omit [Group G] in
/-- A one-pack uniform bound on translated raw energies controls its full probability-weighted
budget. Multiplying by the tile count is exactly the normalization of §6. -/
theorem rawBudget_le {tiles radius : ℝ} (prob : J → ℚ)
    (hpos : ∀ j, 0 ≤ prob j) (hp : ∑ j, prob j = 1) (C : J → B → G → ℕ)
    (bound : ∀ j, tiles * ((energy (fun b g => (C j b g : ℚ)) : ℚ) : ℝ) ≤ radius^2) :
    tiles * (rawBudget prob C : ℝ) ≤ radius^2 := by
  have mass : ∑ j, ((prob j : ℚ) : ℝ) = 1 := by exact_mod_cast hp
  simp only [rawBudget, Rat.cast_sum, Rat.cast_mul, mul_sum]
  calc
    _ = ∑ j, (prob j : ℝ) * (tiles * (energy (fun b g => (C j b g : ℚ)) : ℝ)) :=
      sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j, (prob j : ℝ) * radius^2 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound j) (by exact_mod_cast hpos j)
    _ = _ := by rw [← sum_mul, mass, one_mul]

omit [Group G] in
/-- Equation (6.2) for the chosen final bank, rather than merely for some outcome of independent
pack sampling. The bank and mean are divided by the number of original packs. -/
theorem normalized_bound (hK : 0 < K) {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (A : B → G → ℕ) (base : B → ℚ) (cost : Fin K → ℚ)
    (hbank : bankEnergy A base ≤ ∑ i, cost i) (hcost : ∀ i, tiles * (cost i : ℝ) ≤ radius^2) :
    Real.sqrt tiles * Real.sqrt (binEnergy (fun z : G × B =>
      (A z.2 z.1 : ℝ)/K - (base z.2 : ℝ)/K)) ≤ radius / Real.sqrt K := by
  let k : ℝ := K
  let E : ℝ := bankEnergy A base
  have hk : 0 < k := by dsimp [k]; exact_mod_cast hK
  have hE : 0 ≤ E := by
    change 0 ≤ ((∑ b, ∑ g, ((A b g : ℚ)-base b)^2 : ℚ) : ℝ)
    exact_mod_cast (sum_nonneg (s := univ) fun (b : B) _ => sum_nonneg (s := univ) fun (g : G) _ => sq_nonneg ((A b g : ℚ)-base b))
  have hcast : E ≤ ∑ i, (cost i : ℝ) := by dsimp [E]; exact_mod_cast hbank
  have hnorm : tiles * E ≤ k * radius^2 := calc
    _ ≤ tiles * ∑ i, (cost i : ℝ) := mul_le_mul_of_nonneg_left hcast ht
    _ = ∑ i, tiles*(cost i : ℝ) := mul_sum ..
    _ ≤ ∑ _ : Fin K, radius^2 := sum_le_sum fun i _ => hcost i
    _ = _ := by simp [k]
  have hscale : binEnergy (fun z : G × B => (A z.2 z.1 : ℝ)/k - (base z.2 : ℝ)/k) = E/k^2 := by
    simp only [binEnergy, Fintype.sum_prod_type, ← sub_div, div_pow, ← sum_div, E, bankEnergy, energy, Rat.cast_sum,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast]
    rw [sum_comm]
  change Real.sqrt tiles * Real.sqrt (binEnergy (fun z : G × B => (A z.2 z.1 : ℝ)/k - (base z.2 : ℝ)/k)) ≤ radius / Real.sqrt k
  rw [hscale, Real.sqrt_div hE, Real.sqrt_sq hk.le, ← mul_div_assoc, ← Real.sqrt_mul ht,
    div_le_div_iff₀ hk (Real.sqrt_pos.2 hk)]
  have hroot := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_mul hk.le, Real.sqrt_sq hr] at hroot
  calc
    _ ≤ (Real.sqrt k * radius)*Real.sqrt k := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_comm (Real.sqrt k) radius, mul_assoc, Real.mul_self_sqrt hk.le]

/-- The complete (6.2) estimate for the actual sequentially updated count bank on the
product deck group. The raw one-pack bound is the geometric concentration bound applied
to the fixed candidate before its final translation. -/
theorem run_concentrated (hK : 0 < K) {radius : ℝ} (hr : 0 ≤ radius)
    (prob : Fin K → J → ℚ) (hn : ∀ i j, 0 ≤ prob i j) (hp : ∀ i, ∑ j, prob i j = 1)
    (C : Fin K → J → B → G → ℕ) (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ)
    (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (picked : ∀ (i : Fin K), increment (fun b g => (bank i.val b g : ℚ)-base i.val b)
        (fun b g => (C i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean (prob i) (C i) b 1) (deck i) ≤
      ∑ j, prob i j * uniformScore (bank i.val) (C i j) (base i.val)
        (fun b => PackedDeckMean.mean (prob i) (C i) b 1))
    (bound : ∀ i j, (Fintype.card G : ℝ) * ((energy (fun b g => (C i j b g : ℚ)) : ℚ) : ℝ) ≤ radius^2) :
    Real.sqrt (Fintype.card G) * Real.sqrt (binEnergy (fun z : G × B =>
      (bank K z.2 z.1 : ℝ)/K - (base K z.2 : ℝ)/K)) ≤ radius / Real.sqrt K :=
  normalized_bound hK (Nat.cast_nonneg _) hr (bank K) (base K) _
    (run_energy prob hp C bank base choice deck start update means picked)
    (fun i => rawBudget_le (prob i) (hn i) (hp i) (C i) (bound i))

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

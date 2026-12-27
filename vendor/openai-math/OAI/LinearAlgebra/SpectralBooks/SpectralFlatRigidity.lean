-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import OAI.LinearAlgebra.SpectralBooks.PlanarSlotIntervals
import OAI.LinearAlgebra.SpectralBooks.AffinePatch
import OAI.LinearAlgebra.SpectralBooks.StudentHeight
import OAI.LinearAlgebra.SpectralBooks.NonTreePlane
import OAI.LinearAlgebra.SpectralBooks.PriceBlowup

-- OAI/LinearAlgebra/SpectralBooks/DualExponent.lean
section

/-! # The dual exponent of formal arithmetic matrix multiplication -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

/-- The supremum of `t ∈ [0, 1]` such that the formal arithmetic exponent of
the rectangular weights `(1,1,t)` is two. -/
noncomputable def formalAlpha (F : Type*) [Field F] : ℝ := dualExponent (formalOmega F 1 1)

theorem formalOmega_one_one_zero (F : Type*) [Field F] : formalOmega F 1 1 0 = 2 := by
  let S := {τ : ℝ | FormalAdmissibleExponent F 1 1 0 τ}
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  have hmem := formalAdmissibleExponent_naive F h1 h1 h0
  norm_num at hmem
  have hbound : ∀ τ ∈ S, (2 : ℝ) ≤ τ := by
    intro τ hτ
    have h := FormalAdmissibleExponent.load_le (F := F) (w12 := 1) (w23 := 1) (w31 := 0) hτ 1
    norm_num [loads] at h
    exact h
  exact le_antisymm (csInf_le (s := S) ⟨2, hbound⟩ hmem) (le_csInf ⟨2, hmem⟩ hbound)

/-- The exponent-two rectangular weights contain zero. An upper bound for
each admissible weight therefore bounds their supremum. -/
theorem formalAlpha_le {F : Type*} [Field F] {b : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, formalOmega F 1 1 t = 2 → t ≤ b) :
    formalAlpha F ≤ b := by
  apply csSup_le (s := {t : ℝ | t ∈ Set.Icc 0 1 ∧ formalOmega F 1 1 t = 2})
    ⟨0, ⟨le_rfl, zero_le_one⟩, formalOmega_one_one_zero F⟩
  rintro t ⟨ht, hω⟩
  exact h t ht hω

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GaussianExponent.lean
section

/-! # The Gaussian rectangular bound on arithmetic exponents -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter
open scoped Topology

section

/-- Pass the finite Gaussian tests to a polynomial exponent by applying them
at powers of two. The log of the multiplicative constant vanishes after
division by the dyadic scale. -/
theorem gaussianBound_of_polynomial_bound {w12 w23 w31 τ : ℝ}
    (hτ : ∀ i, loads w12 w23 w31 i ≤ τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      GaussianBound (scaledLoads N w12 w23 w31) (Real.logb 2 (C * (N : ℝ) ^ (τ + ε)))) :
    GaussianBound (loads w12 w23 w31) τ := by
  by_cases hpos : ∃ i, 0 < loads w12 w23 w31 i
  swap
  · push Not at hpos
    simp [GaussianBound, hpos, not_lt.mpr]
  obtain ⟨i, hi⟩ := hpos
  have hτpos := hi.trans_le (hτ i)
  apply gaussianBound_of_tendsto hτpos.ne' (f := 𝓝[>] (0 : ℝ))
    (v := fun ε => τ + ε) (by simpa using (continuousWithinAt_id (s := Set.Ioi 0)
      (x := (0 : ℝ))).tendsto.const_add τ)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  obtain ⟨C, hC, hN⟩ := h ε hε'
  have hCpos := zero_lt_one.trans_le hC
  have hlog : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC
  have hu : 0 < τ + ε := add_pos hτpos hε'
  let p (k : ℕ) := Real.logb 2 C / k + (τ + ε)
  have hp : Tendsto p atTop (𝓝 (τ + ε)) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 C)).add_const (τ + ε)
    simpa [p] using h0
  apply gaussianBound_of_tendsto hu.ne' hp
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht := hN (2 ^ k) (Nat.one_le_pow _ _ (by decide))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul hCpos.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at ht
  have hp' : (k : ℝ) * p k = Real.logb 2 C + (τ + ε) * k := by dsimp [p]; field
  apply (gaussianBound_smul_iff (c := (k : ℝ)) hk').mp
  rw [hp']
  exact ht.lowerLoads (by positivity) (dyadic_load_le k w12 w23 w31)

section

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  GaussianBound (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (asymptoticRank (matrixTensor F x y z))))

include hfinite

/-- The Gaussian finite-format test implies the same test for the formal
arithmetic exponent at every triple of nonnegative real wire weights. -/
theorem formalOmega_gaussianBound {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    GaussianBound (loads w12 w23 w31) (formalOmega F w12 w23 w31) := by
  apply gaussianBound_of_polynomial_bound (load_le_formalOmega F h12 h23 h31)
  intro ε hε
  obtain ⟨C, _, hC⟩ := (formalOmega_admissible F h12 h23 h31).rank_growth ε hε
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro N hN
  have hw (w : ℝ) := wireDimension_pos (N := N) (by omega) w
  let x := wireDimension N w12
  let y := wireDimension N w23
  let z := wireDimension N w31
  have hrank : 1 ≤ asymptoticRank (matrixTensor F x y z) := by
    refine le_trans ?_ (matrix_flattening_le_asymptoticRank F (hw w12) (hw w23) (hw w31))
    exact_mod_cast (Nat.succ_le_iff.mpr
      ((Nat.mul_pos (hw w31) (hw w12)).trans_le (le_max_left _ _)))
  apply (hfinite x y z (hw w12) (hw w23) (hw w31)).mono (Real.logb_nonneg (by norm_num) hrank)
  apply Real.logb_le_logb_of_le (by norm_num) (zero_lt_one.trans_le hrank)
  apply (asymptoticRank_le_tensorRank _).trans
  apply (hC N hN).trans
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- In particular the actual square multiplication exponent obeys the normal
quantile lower bound when the finite Gaussian branch holds. -/
theorem formalOmega_gaussian_square_lower_bound :
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ formalOmega F 1 1 1 := by
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  apply gaussian_square_lower_bound
  · have he := load_le_formalOmega F h1 h1 h1 0
    norm_num [loads] at he
    exact he
  · have hs : loads 1 1 1 = fun _ : Fin 3 => (2 : ℝ) := by
      ext i
      fin_cases i <;> norm_num [loads]
    simpa only [hs] using formalOmega_gaussianBound hfinite h1 h1 h1

/-- Every admissible dual shape satisfies the smaller quantile upper bound. -/
theorem formalOmega_gaussian_dual_weight_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (htwo : formalOmega F 1 1 t = 2) :
    t ≤ 2 * Real.exp (-(stdNormalQuantile (3 / 4) ^ 2) / 2) - 1 := by
  apply gaussian_dual_weight_bound ht ht'
  have hs : loads 1 1 t = ![1 + t, 2, 1 + t] := by
    ext i
    fin_cases i <;> norm_num [loads, add_comm]
  simpa only [hs, htwo] using formalOmega_gaussianBound hfinite zero_le_one zero_le_one ht

/-- The full dual-exponent consequence in the Gaussian corollary. -/
theorem formalAlpha_gaussian_upper_bound :
    formalAlpha F ≤ 2 * Real.exp (-(stdNormalQuantile (3 / 4) ^ 2) / 2) - 1 :=
  formalAlpha_le fun _ ht => formalOmega_gaussian_dual_weight_bound hfinite ht.1 ht.2

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TangentFlat.lean
section

/-!
# The Euclidean flat forced by the marked-site inequality

The marked sites are the origin and the signed standard basis vectors.
When the maximal stretch of a nonconstant placement is bounded by the
average stretch of its diameters, the completed CAT(0) tangent cone at its
origin contains an isometric Euclidean space of the prescribed dimension.
This is the metric conclusion in Lemma `axis-rigidity`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Crossing

/-- The sum of the wire distances of the `D` diameters, i.e. the price
of the crossing tensor with one bit on each wire. -/
def diameterSum {D : ℕ} {X : Type*} [MetricSpace X] (y : AxisSite D → X) : ℝ :=
  ∑ i, dist (y (some (i, false))) (y (some (i, true)))

private theorem origin_dist_axisPoint {D : ℕ} (i : Fin D) (b : Bool) :
    dist (axisPoint none) (axisPoint (some (i, b))) = 1 := by
  cases b <;> simp [axisPoint]

private theorem dist_axisPoint_of_ne {D : ℕ} {i j : Fin D} (hij : i ≠ j) (a b : Bool) :
    dist (axisPoint (some (i, a))) (axisPoint (some (j, b))) = Real.sqrt 2 := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num), dist_eq_norm, norm_sub_sq_real]
  cases a <;> cases b <;> norm_num [axisPoint, EuclideanSpace.inner_single_left, hij]

/-- Rigidity with the original diameter-average factor. The nonconstant
placement hypothesis follows in a normalized spectral space from the tree
bound and the positive price of the full diagonal. -/
theorem exists_tangent_flat_of_diameter_average {X : Type*} [MetricSpace X] (h : CATZero X)
    {D : ℕ} (hD : 0 < D) (y : AxisSite D → X)
    (hpos : ∃ p q, 0 < dist (y p) (y q))
    (hcontract : ∀ p q, dist (y p) (y q) ≤
      diameterSum y / (2 * D) * dist (axisPoint p) (axisPoint q)) :
    ∃ f : EuclideanSpace ℝ (Fin D) → TangentCone h (y none), Isometry f := by
  let r := diameterSum y / (2 * D)
  obtain ⟨p, q, hpq⟩ := hpos
  have hr : 0 < r := by
    by_contra! hr
    exact (not_le_of_gt hpq) ((hcontract p q).trans (mul_nonpos_of_nonpos_of_nonneg hr dist_nonneg))
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  let x (i : Fin D) (a : Bool) := y (some (i, a))
  have hradius (i : Fin D) (a : Bool) : dist (y none) (x i a) ≤ r := by
    simpa only [origin_dist_axisPoint, mul_one, x, r] using hcontract none (some (i, a))
  have hsum : ∑ i, dist (x i false) (x i true) = 2 * r * D := by
    change diameterSum y = 2 * (diameterSum y / (2 * D)) * D
    field_simp
  obtain ⟨hd, hrad⟩ := axis_diameters_and_radii_of_sum (y none) x hradius hsum
  have hc (i j : Fin D) (hij : i ≠ j) (a b : Bool) : dist (x i a) (x j b) ≤ r * Real.sqrt 2 := by
    simpa only [dist_axisPoint_of_ne hij, x, r] using hcontract (some (i, a)) (some (j, b))
  obtain ⟨hn, hop, horth⟩ := axisLogs_orthogonal_of_radius h (y none) x hr.le hrad hd hc
  let T := TangentCone.coneData h (y none)
  let v (i : Fin D) (b : Bool) := TangentCone.log h (y none) (x i b)
  let u (i : Fin D) (b : Bool) := T.scale r⁻¹ (v i b)
  have hrinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hu (i : Fin D) (b : Bool) : T.normSq (u i b) = 1 := by
    change T.normSq (T.scale r⁻¹ (v i b)) = 1
    rw [T.normSq_scale hrinv, show T.normSq (v i b) = r ^ 2 from hn i b]
    field_simp
  apply exists_isometry_of_orthogonal_axes T (TangentCone.catZero h (y none)) u hu
  · intro i
    refine ⟨(hu i false).trans (hu i true).symm, ?_⟩
    change T.pairing (T.scale r⁻¹ (v i false)) (T.scale r⁻¹ (v i true)) = -T.normSq (u i false)
    rw [T.pairing_scale hrinv hrinv, (hop i).2, hu, hn]
    field_simp
  · intro i j hij a b
    change T.pairing (T.scale r⁻¹ (v i a)) (T.scale r⁻¹ (v j b)) = 0
    rw [T.pairing_scale hrinv hrinv, show T.pairing (v i a) (v j b) = 0 from horth i j hij a b]
    ring

/-- The strict pairwise witness used before the compactness step of the
characteristic-wise alternative. -/
private theorem exists_endpoints_of_no_tangent_flat {X : Type*} [MetricSpace X] (h : CATZero X)
    {D : ℕ} (hD : 0 < D) (y : AxisSite D → X)
    (hpos : ∃ p q, 0 < dist (y p) (y q))
    (hmissing : ¬ ∃ f : EuclideanSpace ℝ (Fin D) → TangentCone h (y none), Isometry f) :
    ∃ p q : AxisSite D, p ≠ q ∧ diameterSum y <
      (2 * D / dist (axisPoint p) (axisPoint q)) * dist (y p) (y q) := by
  classical
  by_contra! hnone
  apply hmissing
  apply exists_tangent_flat_of_diameter_average h hD y hpos
  intro p q
  by_cases he : p = q
  · simp [he]
  have hsep : 0 < dist (axisPoint p) (axisPoint q) :=
    dist_pos.mpr fun heq => he (axisPoint_injective D heq)
  have hd : 0 < 2 * (D : ℝ) := by positivity
  have hp := hnone p q he
  rw [div_mul_eq_mul_div, div_le_iff₀ hsep, mul_comm (2 * (D : ℝ))] at hp
  rwa [div_mul_eq_mul_div, le_div_iff₀ hd]

/-- At least one unordered candidate wire has greater spectral price per unit
length than the average on the diameters, when the tangent flat is missing. -/
theorem exists_pair_of_no_tangent_flat {X : Type*} [MetricSpace X] (h : CATZero X)
    {D : ℕ} (hD : 0 < D) (y : AxisSite D → X)
    (hpos : ∃ p q, 0 < dist (y p) (y q))
    (hmissing : ¬ ∃ f : EuclideanSpace ℝ (Fin D) → TangentCone h (y none), Isometry f) :
    ∃ e : AxisPair D, diameterSum y < (2 * D / axisLength e) *
      dist (y e.val.out.1) (y e.val.out.2) := by
  obtain ⟨p, q, hpq, hlt⟩ := exists_endpoints_of_no_tangent_flat h hD y hpos hmissing
  let e : AxisPair D := ⟨Sym2.mk p q, by simpa using hpq⟩
  have he : Sym2.mk e.val.out.1 e.val.out.2 = Sym2.mk p q := by
    rw [Sym2.mk, Prod.mk.eta, e.val.out_eq]
  have hp := (Sym2.mk_eq_mk_iff (p := e.val.out) (q := (p, q))).1 he
  refine ⟨e, ?_⟩
  rcases hp with hp | hp
  · simpa only [axisLength, hp] using hlt
  · simpa only [axisLength, hp, Prod.swap, dist_comm (axisPoint q) (axisPoint p),
      dist_comm (y q) (y p)] using hlt

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralFlatRigidity.lean
section

/-!
# Spectral axis rigidity in a CAT(0) extension

Restricting placement prices to an isometrically embedded space preserves each
of the spectral price laws. Thus the tangent flat furnished by the marked-site
inequality is a spectral Euclidean flat over the same field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor HyperbolicObstruction Crossing

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K]

/-- A marked placement with positive diagonal price cannot consist of
copies of one point. -/
theorem exists_dist_pos_of_diagonal_pos [MetricSpace X] (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] [Nonempty I] (y : I → X)
    (hpos : 0 < P.price (Raw.diagonal I K (Fin 2)) y) : ∃ p q, 0 < dist (y p) (y q) := by
  classical
  by_contra! hzero
  let c : I := Classical.choice inferInstance
  have hc : y = fun _ => y c := funext fun i => dist_eq_zero.mp ((hzero i c).antisymm dist_nonneg)
  rw [hc, P.collapsed] at hpos
  exact hpos.false

end SpectralPlacementPrices

/-- The conclusion of Lemma `axis-rigidity` after extending the finite
spectral placement into a CAT(0) spectral space. Its crossing price is the
sum of the prices of the binary diameter wires. -/
theorem spectral_flat_of_diameter_average {K X : Type*} [Field K] [MetricSpace X]
    (P : SpectralPlacementPrices K X) (h : CATZero X) {D : ℕ} (hD : 0 < D)
    (y : AxisSite D → X) (hdiag : 0 < P.price (Raw.diagonal _ K (Fin 2)) y)
    (hcontract : ∀ p q, dist (y p) (y q) ≤
      diameterSum y / (2 * D) * dist (axisPoint p) (axisPoint q)) :
    Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D))) := by
  obtain ⟨f, hf⟩ := exists_tangent_flat_of_diameter_average h hD y
    (P.exists_dist_pos_of_diagonal_pos y hdiag) hcontract
  exact ⟨(P.tangentCone h (y none)).pullback f hf⟩

/-- A missing spectral flat forces a strict excess in price per Euclidean
length on some unordered pair, even if the winning pair depends on the
initial spectral placement. -/
theorem exists_pair_of_no_spectral_flat {K X : Type*} [Field K] [MetricSpace X]
    (P : SpectralPlacementPrices K X) (h : CATZero X) {D : ℕ} (hD : 0 < D)
    (y : AxisSite D → X) (hdiag : 0 < P.price (Raw.diagonal _ K (Fin 2)) y)
    (hmissing : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D)))) :
    ∃ e : AxisPair D, diameterSum y < (2 * D / axisLength e) *
      dist (y e.val.out.1) (y e.val.out.2) := by
  apply exists_pair_of_no_tangent_flat h hD y (P.exists_dist_pos_of_diagonal_pos y hdiag)
  rintro ⟨f, hf⟩
  exact hmissing ⟨(P.tangentCone h (y none)).pullback f hf⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

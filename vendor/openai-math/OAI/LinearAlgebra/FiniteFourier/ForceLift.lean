-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

-- OAI/LinearAlgebra/FiniteFourier/Geometry.lean
section

/-!
# Spectral prices at rectangle placements

The four sites are the top left, top right, bottom left and bottom right
corners. The row label joins the two left corners and the column label joins
the two right corners. The two-triangle upper bound and the four-leg
first-phase lower bound coincide on every rectangle. Splitting a rectangle
at a collapsed width or height gives the rank and sparsity estimates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The four-site price for a family of controlled diagonal operators. -/
abbrev PhasePrice (T : Type*) := T → (Fin 4 → Plane) → ℝ

/-- Four corners in the order of the input legs and then their output partners. -/
def rectangleSites (L W : ℝ) : Fin 4 → Plane :=
  ![WithLp.toLp 2 ![-W/2, L/2], WithLp.toLp 2 ![W/2, L/2],
    WithLp.toLp 2 ![-W/2, -L/2], WithLp.toLp 2 ![W/2, -L/2]]

def rectanglePrice {T : Type*} (P : PhasePrice T) (M : T) (L W : ℝ) : ℝ :=
  P M (rectangleSites L W)

/-- Spectral value at the fixed normalized rectangle, including the zero matrix. -/
def rectangleValue {T : Type*} [Zero T] (P : PhasePrice T) (M : T) (s c : ℝ) : ℝ :=
  if M = 0 then 0 else (2 : ℝ) ^ (rectanglePrice P M (2*s) (2*c) / (2*(c+s)))

private def rectangleDiagonal (L W : ℝ) := Real.sqrt (L^2 + W^2)

private theorem plane_dist (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a,b] : Plane) (WithLp.toLp 2 ![c,d]) =
      Real.sqrt ((a-c)^2 + (b-d)^2) := by
  simp [PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq]

private theorem plane_norm (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a,b] : Plane)‖ = Real.sqrt (a^2 + b^2) := by
  simp [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs]

theorem rectangleSites_add (L W l w : ℝ) :
    rectangleSites (L+l) (W+w) = rectangleSites L W + rectangleSites l w := by
  funext i
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;> simp [rectangleSites] <;> ring

private theorem rectangle_vertical {L : ℝ} (hL : 0 ≤ L) (W : ℝ) :
    dist (rectangleSites L W 0) (rectangleSites L W 2) = L ∧
    dist (rectangleSites L W 1) (rectangleSites L W 3) = L := by
  constructor <;> simp [rectangleSites, plane_dist, show L/2 - -L/2 = L by ring, Real.sqrt_sq hL]

private theorem rectangle_cross (L W : ℝ) :
    dist (rectangleSites L W 0) (rectangleSites L W 3) = rectangleDiagonal L W ∧
    dist (rectangleSites L W 1) (rectangleSites L W 2) = rectangleDiagonal L W := by
  constructor <;> simp [rectangleSites, plane_dist, rectangleDiagonal] <;> congr 1 <;> ring

private theorem rectangle_norm (L W : ℝ) (i : Fin 4) :
    ‖rectangleSites L W i‖ = rectangleDiagonal L W / 2 := by
  have hs : Real.sqrt ((L^2 + W^2) / 4) = rectangleDiagonal L W / 2 := by
    rw [Real.sqrt_div (by positivity)]
    norm_num [rectangleDiagonal]
  rw [← hs]
  fin_cases i
  · exact (plane_norm (-W/2) (L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_norm (W/2) (L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_norm (-W/2) (-L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_norm (W/2) (-L/2)).trans (congrArg Real.sqrt (by ring))

/-- The geometric cost of the two common labels, one on each triangle with
third vertex at the center, gives the common rectangle upper bound. -/
theorem rectanglePrice_le_of_common_labels {T : Type*} {P : PhasePrice T} {M : T} {m L W : ℝ}
    (hL : 0 ≤ L)
    (hcommon : ∀ x : Fin 4 → Plane, P M x ≤ m / 2 *
      (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖)) :
    rectanglePrice P M L W ≤ (L + Real.sqrt (L^2 + W^2)) * m := by
  have h := hcommon (rectangleSites L W)
  rw [(rectangle_vertical hL W).1, (rectangle_vertical hL W).2] at h
  simp only [rectangle_norm, rectangleDiagonal] at h
  exact h.trans_eq (by ring)

/-- Equality on every rectangle from the four-leg lower bound and the two
label triangle construction. Degenerate rectangles are included. -/
theorem rectanglePrice_eq_of_four_legs {T : Type*} {P : PhasePrice T} {M : T} {m L W : ℝ}
    (hL : 0 ≤ L)
    (hupper : rectanglePrice P M L W ≤ (L + Real.sqrt (L^2 + W^2)) * m)
    (hfour : ∀ x : Fin 4 → Plane, m / 2 *
      (dist (x 0) (x 2) + dist (x 1) (x 3) + dist (x 0) (x 3) + dist (x 1) (x 2)) ≤ P M x) :
    rectanglePrice P M L W = (L + Real.sqrt (L^2 + W^2)) * m := by
  have h := hfour (rectangleSites L W)
  rw [(rectangle_vertical hL W).1, (rectangle_vertical hL W).2,
    (rectangle_cross L W).1, (rectangle_cross L W).2] at h
  exact le_antisymm hupper (le_of_eq_of_le (by unfold rectangleDiagonal; ring) h)

theorem rectangleValue_log {T : Type*} [Zero T] (P : PhasePrice T) {M : T} (hM : M ≠ 0)
    {s c : ℝ} (hd : 0 < c+s) :
    2*(c+s) * Real.logb 2 (rectangleValue P M s c) = rectanglePrice P M (2*s) (2*c) := by
  rw [rectangleValue, ite_eq_right_iff.mpr (fun h => (hM h).elim), Real.logb_rpow (by norm_num) (by norm_num)]
  field_simp

private theorem sqrt_two_sq (a b : ℝ) :
    Real.sqrt ((2*a)^2 + (2*b)^2) = 2 * Real.sqrt (a^2 + b^2) := by
  rw [show (2*a)^2 + (2*b)^2 = 4 * (a^2 + b^2) by ring, Real.sqrt_mul (by norm_num)]
  norm_num

/-- The normalized value of a phase attaining the rectangle bound. -/
theorem normalized_rectangle_saturation {T : Type*} [Zero T] {P : PhasePrice T} {M : T}
    (hM : M ≠ 0) {s c m : ℝ} (hu : c^2 + s^2 = 1)
    (h : rectanglePrice P M (2*s) (2*c) = (2*s + Real.sqrt ((2*s)^2+(2*c)^2))*m) :
    rectangleValue P M s c = (2:ℝ) ^ ((2 + 2*s)*m / (2*(c+s))) := by
  simp only [rectangleValue, ite_eq_right_iff.mpr (fun h => (hM h).elim), h, sqrt_two_sq, add_comm (s^2) (c^2), hu,
    Real.sqrt_one, mul_one, add_comm (2*s) 2]

/-- Subadditivity of a placed phase price specializes to addition of rectangle dimensions. -/
theorem rectanglePrice_subadd {T : Type*} {P : PhasePrice T} {M : T}
    (hadd : ∀ x y, P M (x+y) ≤ P M x + P M y) (L W l w : ℝ) :
    rectanglePrice P M (L+l) (W+w) ≤ rectanglePrice P M L W + rectanglePrice P M l w := by
  simpa only [rectanglePrice, rectangleSites_add] using
    hadd (rectangleSites L W) (rectangleSites l w)

/-- Splitting off `2t` of the width gives the rank estimate of Proposition
`geo:estimates`. The degenerate rectangle price is supplied by its two-site rank. -/
theorem rectangleValue_rank_bound {T : Type*} [Zero T] {P : PhasePrice T} {M : T}
    (hM : M ≠ 0) {s c t m logRank : ℝ} (hs : 0 < s) (hc : 0 < c) (_ht : t ∈ Set.Icc 0 c)
    (hadd : ∀ x y, P M (x+y) ≤ P M x + P M y)
    (hcommon : ∀ x : Fin 4 → Plane, P M x ≤ m/2 *
      (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖))
    (hzero : rectanglePrice P M 0 (2*t) = (2*t)*logRank) :
    2*(c+s) * Real.logb 2 (rectangleValue P M s c) ≤
      2*m*(s + Real.sqrt ((c-t)^2+s^2)) + 2*t*logRank := by
  rw [rectangleValue_log _ hM (add_pos hc hs)]
  have h := rectanglePrice_subadd hadd (2*s) (2*(c-t)) 0 (2*t)
  rw [add_zero, show 2*(c-t) + 2*t = 2*c by ring, hzero] at h
  have hu := rectanglePrice_le_of_common_labels (W := 2*(c-t)) (L := 2*s) (mul_nonneg (by norm_num) hs.le) hcommon
  rw [sqrt_two_sq, add_comm (s^2)] at hu
  nlinarith only [hu, h]

/-- Splitting the rectangle into two collapsed rectangles gives the total
support estimate of Proposition `geo:estimates`. -/
theorem rectangleValue_support_bound {T : Type*} [Zero T] {P : PhasePrice T} {M : T}
    (hM : M ≠ 0) {s c m logSupport : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hadd : ∀ x y, P M (x+y) ≤ P M x + P M y)
    (hrank : rectanglePrice P M 0 (2*c) ≤ 2*c*m)
    (hsupp : rectanglePrice P M (2*s) 0 = 2*s*logSupport) :
    2*(c+s) * Real.logb 2 (rectangleValue P M s c) ≤ 2*c*m + 2*s*logSupport := by
  rw [rectangleValue_log _ hM (add_pos hc hs)]
  have h := rectanglePrice_subadd hadd 0 (2*c) (2*s) 0
  rw [zero_add, add_zero, hsupp] at h
  linarith

/-- Each row contains at most `d` nonzero entries, so the matrix has at
most `N*d` entries on its support. -/
theorem matrix_supportCard_le {I O K : Type*} [Fintype I] [Fintype O] [Zero K]
    (M : Matrix O I K) (d : ℕ)
    (hf : ∀ o, (Finset.univ.filter (fun i ↦ M o i ≠ 0)).card ≤ d) :
    ∑ o, (Finset.univ.filter (fun i ↦ M o i ≠ 0)).card ≤ Fintype.card O * d := by
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset O)) (fun o _ ↦ hf o)

/-- The per-output version of the support estimate, for an `N`-row matrix. -/
theorem rectangleValue_row_bound {I O K : Type*} [Fintype I] [Fintype O] [Semiring K]
    {P : PhasePrice (Matrix O I K)} {M : Matrix O I K} (hM : M ≠ 0)
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {d : ℕ}
    (hf : ∀ o, (Finset.univ.filter (fun i ↦ M o i ≠ 0)).card ≤ d)
    (hadd : ∀ x y, P M (x+y) ≤ P M x + P M y)
    (hrank : rectanglePrice P M 0 (2*c) ≤ 2*c*Real.logb 2 (Fintype.card O))
    (hsupp : rectanglePrice P M (2*s) 0 =
      2*s*Real.logb 2 (∑ o, (Finset.univ.filter (fun i ↦ M o i ≠ 0)).card : ℕ)) :
    2*(c+s) * Real.logb 2 (rectangleValue P M s c) ≤
      2*(c+s)*Real.logb 2 (Fintype.card O) + 2*s*Real.logb 2 d := by
  classical
  obtain ⟨o, i, hentry⟩ : ∃ o i, M o i ≠ 0 := by
    by_contra! h
    exact hM (Matrix.ext h)
  have hrpos : 0 < (Finset.univ.filter (fun i ↦ M o i ≠ 0)).card :=
    Finset.card_pos.mpr ⟨i, by simp [hentry]⟩
  have hpos := lt_of_lt_of_le hrpos (Finset.single_le_sum
    (f := fun o ↦ (Finset.univ.filter (fun i ↦ M o i ≠ 0)).card)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ o))
  have hd : 0 < d := hrpos.trans_le (hf o)
  have hn : 0 < Fintype.card O := Fintype.card_pos_iff.mpr ⟨o⟩
  have hu := matrix_supportCard_le M d hf
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul, Real.logb_mul (by exact_mod_cast hn.ne') (by exact_mod_cast hd.ne')] at hlog
  have h := rectangleValue_support_bound hM hs hc hadd hrank hsupp
  nlinarith only [h, mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*s by positivity)]

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedDiagonalLimit.lean
section

/-! # Passing from an echelon matrix to its diagonal blocks

Scale row block `i` by `z⁻ⁱ` and column block `j` by `zʲ`.
For a block upper triangular matrix the entries extend polynomially to zero.
Thus every polynomial test that vanishes on the scaled matrices also vanishes
on the direct sum of their diagonal blocks.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
open scoped Polynomial
variable {K I O : Type*} [Field K]

theorem block_diagonal_specialization [Infinite K] (A : Matrix O I K)
    (rowBlock : O → ℕ) (colBlock : I → ℕ)
    (htri : ∀ i j, colBlock j < rowBlock i → A i j = 0)
    (p : MvPolynomial (O × I) K)
    (h : ∀ z : K, z ≠ 0 → MvPolynomial.eval
      (fun ij => (z ^ rowBlock ij.1)⁻¹ * A ij.1 ij.2 * z ^ colBlock ij.2) p = 0) :
    MvPolynomial.eval (fun ij => if rowBlock ij.1 = colBlock ij.2 then A ij.1 ij.2 else 0) p = 0 := by
  let entry (ij : O × I) : K[X] :=
    Polynomial.C (A ij.1 ij.2) * Polynomial.X ^ (colBlock ij.2 - rowBlock ij.1)
  let P := MvPolynomial.eval₂Hom Polynomial.C entry p
  have evalP (z : K) : P.eval z =
      MvPolynomial.eval (fun ij => A ij.1 ij.2 * z ^ (colBlock ij.2 - rowBlock ij.1)) p := by
    change Polynomial.evalRingHom z (MvPolynomial.eval₂Hom Polynomial.C entry p) = _
    rw [MvPolynomial.map_eval₂Hom]
    congr 1
    ext j <;> simp [entry]
  have onUnits (z : K) (hz : z ≠ 0) : P.eval z = 0 := by
    rw [evalP, ← h z hz]
    apply congrArg (fun v : O × I → K => MvPolynomial.eval v p)
    funext ⟨i,j⟩
    by_cases le : rowBlock i ≤ colBlock j
    · have he : z ^ colBlock j = z ^ (colBlock j - rowBlock i) * z ^ rowBlock i := by
        rw [← pow_add, Nat.sub_add_cancel le]
      rw [he]
      field_simp
    · simp [htri i j (lt_of_not_ge le)]
  have zero : P = 0 := by
    apply P.eq_zero_of_infinite_isRoot
    exact ((Set.finite_singleton (0 : K)).infinite_compl).mono (fun z hz => onUnits z hz)
  have atZero := evalP 0
  have spec : (fun ij : O × I => A ij.1 ij.2 * (0 : K) ^ (colBlock ij.2 - rowBlock ij.1)) =
      (fun ij => if rowBlock ij.1 = colBlock ij.2 then A ij.1 ij.2 else 0) := by
    funext ⟨i,j⟩
    rcases lt_trichotomy (rowBlock i) (colBlock j) with hlt | he | hgt
    · simp [hlt.ne, zero_pow (Nat.sub_pos_of_lt hlt).ne']
    · simp [he]
    · simp [htri i j hgt]
  rw [spec, zero, Polynomial.eval_zero] at atZero
  exact atZero.symm

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedScales.lean
section

/-! # Uniform thin-rectangle parameters -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
noncomputable section

def batchHeight (m : ℝ) := (16/5) / Real.sqrt m
def batchTriangle (L : ℝ) := (L + Real.sqrt (L^2 + 1)) / 2
def batchHubTriangle (L : ℝ) := L/2 + Real.sqrt (1/16 + L^2/4)

structure BatchScaleBounds (m L δ τ : ℝ) : Prop where
  height_pos : 0 < L
  height_le : L ≤ 1/100
  half_le : 1/2 ≤ δ
  triangle_le : δ ≤ 1
  ratio : δ / (L+1) ≤ 51/100
  gap : 5 * (L+1) ≤ (2*δ - (L+1)) * m
  hub_le : τ ≤ 1
  excess : (τ + 1/4 - δ) * m ≤ 11

theorem batch_scale_bounds {m : ℝ} (hm : 1000 ≤ Real.sqrt m) :
    BatchScaleBounds m (batchHeight m) (batchTriangle (batchHeight m))
      (batchHubTriangle (batchHeight m)) := by
  have hs : 0 < Real.sqrt m := by linarith
  have hmpos := Real.sqrt_pos.mp hs
  let L := batchHeight m
  let d := Real.sqrt (L^2+1)
  let h := Real.sqrt (1/16 + L^2/4)
  have hL : 0 < L := by unfold L batchHeight; positivity
  have hL' : L ≤ 1/100 := (div_le_iff₀ hs).mpr (by linarith)
  have hLm : L^2 * m = 256/25 := by
    unfold L batchHeight
    rw [div_pow, Real.sq_sqrt hmpos.le, div_mul_cancel₀ _ hmpos.ne']
    norm_num
  have hd2 : d^2 = L^2 + 1 := Real.sq_sqrt (by positivity)
  have hdpos : 0 ≤ d := Real.sqrt_nonneg _
  have hd : 1 ≤ d := by nlinarith
  have hd' : d ≤ 101/100 := by nlinarith
  have hg : 5 * (L+1) ≤ (d-1)*m := by
    have he : (d-1)*m*(d+1) = 256/25 := by
      calc
        _ = (d^2-1)*m := by ring
        _ = _ := by rw [hd2]; nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < d+1 by linarith)
    rw [he]
    nlinarith
  have hh : h ≤ 1/4 + L^2/2 := by
    have hh2 : h^2 = 1/16 + L^2/4 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (L^2)]
  change BatchScaleBounds m L ((L+d)/2) (L/2+h)
  refine ⟨hL, hL', by linarith, by linarith, (div_le_iff₀ (by positivity)).mpr (by linarith),
    by nlinarith, by nlinarith, ?_⟩
  have he : L/2+h+1/4-(L+d)/2 ≤ L^2/2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right he hmpos.le]

theorem batch_dictionary_exponent {m : ℝ} (hm : 1000 ≤ Real.sqrt m) :
    ((2:ℝ) ^ (Real.sqrt m / 8)) ^
      (batchHeight m / batchTriangle (batchHeight m)) ≤ 179/100 := by
  have hs : 0 < Real.sqrt m := by linarith
  have hd := (batch_scale_bounds hm).half_le
  have hdpos : 0 < batchTriangle (batchHeight m) := by linarith
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply le_trans (b := (2:ℝ) ^ (4/5 : ℝ))
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hdpos).mpr
    have he : Real.sqrt m / 8 * batchHeight m = 2/5 := by
      unfold batchHeight
      field_simp
      ring
    linarith
  · apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 179/100)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedQuotient.lean
section

/-! # Block pivots in a quotient of independent lists

Reading the coordinate blocks of a single row space in order produces pivots
whose dimensions telescope. A rank correction can involve every block.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module LinearMap
variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V] [FiniteDimensional K W]

/-- Row vectors whose first `t` blocks vanish. -/
def blockKernel (f : ℕ → W →ₗ[K] V) : ℕ → Submodule K W
  | 0 => ⊤
  | t + 1 => blockKernel f t ⊓ LinearMap.ker (f t)

/-- The pivot space in block `t` after all earlier blocks have been eliminated. -/
def blockPivots (f : ℕ → W →ₗ[K] V) (t : ℕ) : Submodule K V :=
  (blockKernel f t).map (f t)

omit [FiniteDimensional K W] in
theorem mem_blockKernel_iff (f : ℕ → W →ₗ[K] V) (t : ℕ) (x : W) :
    x ∈ blockKernel f t ↔ ∀ j < t, f j x = 0 := by
  induction t with
  | zero => simp [blockKernel]
  | succ t ih =>
    simp only [blockKernel, Submodule.mem_inf, LinearMap.mem_ker, ih]
    exact ⟨fun ⟨h, hlast⟩ j hj => (lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
      (h j) (fun e => e ▸ hlast), fun h => ⟨fun j hj => h j (by omega), h t (by omega)⟩⟩

theorem blockPivots_finrank_step (f : ℕ → W →ₗ[K] V) (t : ℕ) :
    finrank K (blockPivots f t) + finrank K (blockKernel f (t + 1)) =
      finrank K (blockKernel f t) := by
  let L := blockKernel f t
  let g := (f t).domRestrict L
  have he : (LinearMap.ker g).map L.subtype = blockKernel f (t + 1) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hz⟩
      exact ⟨⟨x, hx⟩, hz, rfl⟩
  have hk := (L.equivSubtypeMap (LinearMap.ker g)).finrank_eq
  rw [he] at hk
  have hr : LinearMap.range g = blockPivots f t := LinearMap.range_domRestrict ..
  rw [← hr, ← hk]
  exact g.finrank_range_add_finrank_ker

theorem sum_blockPivots_finrank (f : ℕ → W →ₗ[K] V) (t : ℕ) :
    (∑ j ∈ Finset.range t, finrank K (blockPivots f j)) + finrank K (blockKernel f t) =
      finrank K W := by
  induction t with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, blockKernel]
            exact (Submodule.topEquiv (R := K) (M := W)).finrank_eq
  | succ t ih => rw [Finset.sum_range_succ, Nat.add_assoc, blockPivots_finrank_step, ih]

/-- At a faithful list of coordinate blocks the pivot counts use every row dimension. -/
theorem sum_blockPivots_finrank_of_separating (f : ℕ → W →ₗ[K] V) (t : ℕ)
    (h : ∀ x : W, (∀ j < t, f j x = 0) → x = 0) :
    ∑ j ∈ Finset.range t, finrank K (blockPivots f j) = finrank K W := by
  have hz : blockKernel f t = ⊥ := le_bot_iff.mp fun x hx =>
    (Submodule.mem_bot K).mpr (h x ((mem_blockKernel_iff f t x).mp hx))
  have hsum := sum_blockPivots_finrank f t
  rw [hz, finrank_bot, Nat.add_zero] at hsum
  exact hsum

/-- View a row annihilating the rank error as a list of coordinate blocks.
Blocks beyond the list are zero. -/
def annihilatorBlock {n J : ℕ} {C : Type*} [Fintype C]
    (B : Matrix (Fin n × Fin J) C K) (j : ℕ) :
    (LinearMap.ker B.transpose.mulVecLin) →ₗ[K] (Fin n → K) :=
  if hj : j < J then
    { toFun := fun x i => x.val (i, ⟨j, hj⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

/-- For a shared rank correction the missing block pivots total exactly its rank.
The error may have entries in arbitrary off-diagonal blocks. -/
theorem sum_annihilator_pivots_add_rank {n J : ℕ} {C : Type*} [Fintype C]
    (B : Matrix (Fin n × Fin J) C K) :
    (∑ j ∈ Finset.range J, finrank K (blockPivots (annihilatorBlock B) j)) + B.rank =
      J*n := by
  have sep (x : LinearMap.ker B.transpose.mulVecLin)
      (hx : ∀ j < J, annihilatorBlock B j x = 0) : x = 0 := by
    apply Subtype.ext
    funext ⟨i,j⟩
    have hv := congrFun (hx j.val j.isLt) i
    simpa [annihilatorBlock, j.isLt] using hv
  rw [sum_blockPivots_finrank_of_separating _ _ sep, Nat.add_comm, ← Matrix.rank_transpose B]
  have rankNull := B.transpose.mulVecLin.finrank_range_add_finrank_ker
  simpa [Matrix.rank, Module.finrank_pi, Nat.mul_comm] using rankNull

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedEchelon.lean
section

/-! # Echelon representatives of a shared row quotient -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module LinearMap Matrix
open scoped Classical
noncomputable section

private theorem exists_pivot_lift {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] (f : ℕ → W →ₗ[K] V) (t : ℕ) :
    ∃ g : V →ₗ[K] W, (∀ x j, j < t → f j (g x) = 0) ∧
      LinearMap.range ((f t).comp g) = blockPivots f t := by
  let L := blockKernel f t
  let h := (f t).domRestrict L
  obtain ⟨s, hs⟩ := h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl (LinearMap.range h)
  let p := (LinearMap.range h).projectionOnto N hN
  let g := L.subtype.comp (s.comp p)
  refine ⟨g, fun x => (mem_blockKernel_iff f t _).mp (s (p x)).property, ?_⟩
  have he : LinearMap.range h = blockPivots f t := LinearMap.range_domRestrict ..
  rw [← he]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨s (p x), rfl⟩
  · intro y hy
    refine ⟨y, ?_⟩
    change h (s ((LinearMap.range h).projectionOnto N hN y)) = y
    rw [Submodule.projectionOnto_apply_of_mem_left hN hy]
    exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨y, hy⟩)

variable {K : Type*} [Field K] {R : Type} [Fintype R] {J : ℕ}

theorem exists_echelon_left_factor (Q : Matrix (R × Fin J) (R × Fin J) K) :
    ∃ L : Matrix (R × Fin J) (R × Fin J) K,
      (∀ (a b : R) (i j : Fin J), j < i → (L * Q) (a,i) (b,j) = 0) ∧
      (∑ i : Fin J, ((L * Q).submatrix (fun a => (a,i)) (fun b => (b,i))).rank) = Q.rank := by
  let W := LinearMap.range Q.transpose.mulVecLin
  let f (t : ℕ) : W →ₗ[K] (R → K) :=
    if ht : t < J then
      { toFun := fun w a => w.val (a, ⟨t, ht⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else 0
  have hf (i : Fin J) (w : W) (a : R) : f i.val w a = w.val (a,i) := by
    simp [f, i.isLt]
  choose g hgzero hgrange using fun i : Fin J => exists_pivot_lift f i.val
  let row (a : R) (i : Fin J) := g i (Pi.single a 1)
  choose coeff hcoeff using fun (a : R) (i : Fin J) => (row a i).property
  let L : Matrix (R × Fin J) (R × Fin J) K := fun ai => coeff ai.1 ai.2
  have hentry (a : R) (i : Fin J) (b : R) (j : Fin J) :
      (L * Q) (a,i) (b,j) = f j.val (row a i) b := by
    rw [hf, ← hcoeff a i]
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    rfl
  refine ⟨L, ?_, ?_⟩
  · intro a b i j hji
    rw [hentry]
    exact congrFun (hgzero i (Pi.single a 1) j.val hji) b
  · have hr (i : Fin J) :
        ((L * Q).submatrix (fun a => (a,i)) (fun b => (b,i))).rank =
          finrank K (blockPivots f i.val) := by
      let H := (L * Q).submatrix (fun a => (a,i)) (fun b => (b,i))
      have he : H.transpose.mulVecLin = (f i.val).comp (g i) := by
        apply (Pi.basisFun K R).ext
        intro a
        funext b
        rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
        exact hentry a i b i
      change H.rank = _
      rw [← Matrix.rank_transpose, Matrix.rank, he, hgrange]
    have sep (w : W) (hw : ∀ j < J, f j w = 0) : w = 0 := by
      apply Subtype.ext
      funext ⟨a,i⟩
      exact (hf i w a).symm.trans (congrFun (hw i.val i.isLt) a)
    simp_rw [hr]
    rw [Fin.sum_univ_eq_sum_range (fun t => finrank K (blockPivots f t)),
      sum_blockPivots_finrank_of_separating f J sep, ← Matrix.rank_transpose Q]
    rfl

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedListCount.lean
section

/-! # From block rank deficits to a lower bound on the sum of list values

This is the counting step in Section 3. The hypotheses refer to the number
of dimensions lost in each block and the spectral value after projection.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
open scoped BigOperators

theorem projected_list_sum {ι : Type*} [Fintype ι] {n ε : ℝ}
    (hn : 0 < n) (he : 0 < ε) (loss val : ι → ℝ)
    (hloss : ∀ i, 0 ≤ loss i) (hval : ∀ i, 0 ≤ val i)
    (budget : ∑ i, loss i ≤ ε * ((Fintype.card ι : ℝ) * n) / 200)
    (detect : ∀ i, loss i ≤ ε*n → (9/5 : ℝ)*n ≤ val i) :
    (1791/1000 : ℝ) * (Fintype.card ι * n) ≤ ∑ i, val i := by
  classical
  let bad := Finset.univ.filter (fun i => ε*n < loss i)
  let good := Finset.univ \ bad
  have hbad : (bad.card : ℝ) * (ε*n) ≤ ∑ i, loss i := by
    calc
      _ = ∑ _i ∈ bad, ε*n := by simp
      _ ≤ ∑ i ∈ bad, loss i := Finset.sum_le_sum fun i hi =>
        (Finset.mem_filter.mp hi).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hloss i)
  have hfrac : (bad.card : ℝ) ≤ Fintype.card ι / 200 := by
    apply (le_of_mul_le_mul_right _ (mul_pos he hn))
    calc
      _ ≤ _ := hbad.trans budget
      _ = _ := by ring
  have hcards : (good.card : ℝ) + bad.card = Fintype.card ι := by
    exact_mod_cast (by simpa [good] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad) :
      good.card + bad.card = Fintype.card ι)
  have hmany : (199/200 : ℝ) * Fintype.card ι ≤ good.card := by linarith
  calc
    _ = ((199/200 : ℝ) * Fintype.card ι) * (9/5*n) := by ring
    _ ≤ (good.card : ℝ) * (9/5*n) := by gcongr
    _ = ∑ _i ∈ good, (9/5*n) := by simp
    _ ≤ ∑ i ∈ good, val i := by
      apply Finset.sum_le_sum
      intro i hi
      apply detect
      have h := (Finset.mem_sdiff.mp hi).2
      simpa [bad] using h
    _ ≤ ∑ i, val i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hval i)

/-- A dictionary estimate of at most `1.79` times total dimension contradicts
the projected-list estimate as soon as the batch and block size are positive. -/
theorem projected_list_obstruction {ι : Type*} [Fintype ι] [Nonempty ι] {n ε : ℝ}
    (hn : 0 < n) (he : 0 < ε) (loss val : ι → ℝ)
    (hloss : ∀ i, 0 ≤ loss i) (hval : ∀ i, 0 ≤ val i)
    (budget : ∑ i, loss i ≤ ε * ((Fintype.card ι : ℝ) * n) / 200)
    (detect : ∀ i, loss i ≤ ε*n → (9/5 : ℝ)*n ≤ val i)
    (dictionary : ∑ i, val i ≤ (179/100 : ℝ) * (Fintype.card ι * n)) : False := by
  have h := (projected_list_sum hn he loss val hloss hval budget detect).trans dictionary
  have hp : 0 < (Fintype.card ι : ℝ) * n := mul_pos (by exact_mod_cast Fintype.card_pos) hn
  linarith

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/Force.lean
section

/-!
# First-phase forces of a weighted swap

Positions and forces are ordered by input labels `A,B` and output labels
`A',B'`. A normalized force has been divided by the common leg capacity
`m = log₂ N`. The saturation and disk arguments use only real Euclidean
geometry and the two force properties of grouped, contracted tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A force gives a linear lower bound on the price at every placement. -/
def IsNormalizedForce (m : ℝ) (price : (Fin 4 → E) → ℝ) (g : Fin 4 → E) : Prop :=
  ∀ x, m * (∑ i, ⟪g i, x i⟫_ℝ) ≤ price x

/-- The normalized rank-disk condition on the partial sums `0,u,v` of
the forces in a three-site grouping. -/
def InDiameterOneDisk (u v : E) : Prop :=
  ∃ c : E, ‖c‖ ≤ 1 / 2 ∧ ‖u - c‖ ≤ 1 / 2 ∧ ‖v - c‖ ≤ 1 / 2

private theorem half_eq_of_sum_unit {u v : E} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2)
    (hsum : ‖u + v‖ = 1) : u = v := by
  have htri := norm_add_le u v
  exact eq_of_norm_eq_of_norm_add_eq (by linarith) (by linarith)

/-- A diameter-one disk through both `0` and a unit vector `u` must
be centered at `u/2`. -/
theorem InDiameterOneDisk.dist_half_le {u v : E} (h : InDiameterOneDisk u v)
    (hu : ‖u‖ = 1) : ‖v - (1 / 2 : ℝ) • u‖ ≤ 1 / 2 := by
  obtain ⟨c, hc, huc, hvc⟩ := h
  have hc' := half_eq_of_sum_unit hc huc (by simpa using hu)
  have heq : c = (1 / 2 : ℝ) • u := by
    calc
      c = (1 / 2 : ℝ) • (c + c) := by module
      _ = (1 / 2 : ℝ) • u := by
        conv_lhs => arg 2; right; rw [hc']
        simp
  simpa only [← heq] using hvc

/-- The internal forces of both phase tensors coincide with `(p+r)/2`.
The first disk is the grouping `A,A',(B,B')`, and the second is the grouping
`B',B,(A,A')`. -/
theorem internal_forces_eq_half {p r a b : E} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (hsum : a + b = p + r) (h₁ : InDiameterOneDisk p (p - a))
    (h₂ : InDiameterOneDisk (-p) (b - p)) :
    a = (1 / 2 : ℝ) • (p + r) ∧ b = (1 / 2 : ℝ) • (p + r) := by
  have ha := h₁.dist_half_le hp
  have hb := h₂.dist_half_le (by simpa using hp)
  rw [show p - a - (1 / 2 : ℝ) • p = -(a - (1 / 2 : ℝ) • p) by module, norm_neg] at ha
  rw [show b - p - (1 / 2 : ℝ) • (-p) = b - (1 / 2 : ℝ) • p by module] at hb
  have hab := half_eq_of_sum_unit ha hb (by
    rw [show a - (1 / 2 : ℝ) • p + (b - (1 / 2 : ℝ) • p) = (a + b) - p by module, hsum]
    simpa using hr)
  have heq : a = b := by simpa only [sub_left_inj] using hab
  subst b
  have half : a = (1 / 2 : ℝ) • (p + r) := by rw [← hsum]; module
  exact ⟨half, half⟩

/-- Each one of the four boundary forces in a saturated weighted swap must
point in the assigned unit direction. -/
theorem boundary_force_eq_of_saturated {g d : Fin 4 → E}
    (hg : ∀ i, ‖g i‖ ≤ 1) (hd : ∀ i, ‖d i‖ = 1)
    (hs : 4 ≤ ∑ i, ⟪g i, d i⟫_ℝ) : g = d := by
  have hle i : ⟪g i, d i⟫_ℝ ≤ 1 := by
    simpa [hd i] using (real_inner_le_norm (g i) (d i)).trans (mul_le_mul_of_nonneg_right
      (hg i) (norm_nonneg (d i)))
  funext i
  have heq : ⟪g i, d i⟫_ℝ = 1 := by
    have hpos j : 0 ≤ 1 - ⟪g j, d j⟫_ℝ := sub_nonneg.mpr (hle j)
    have hsingle := Finset.single_le_sum (f := fun j ↦ 1 - ⟪g j, d j⟫_ℝ)
      (fun j _ ↦ hpos j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at hsingle
    simp at hsingle
    linarith [hle i]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real (g i) (d i)
  rw [hd i, heq] at h
  nlinarith [sq_le_sq₀ (norm_nonneg (g i)) zero_le_one |>.mpr (hg i),
    norm_nonneg (g i - d i)]

/-- Extract the normalized force of the first phase in an exact weighted
swap construction. The two force hypotheses are the contraction-lifting
and grouped rank-disk properties (CD, Lemmas 5.1 and 5.2). -/
theorem first_phase_force_of_weighted_swap {m : ℝ} (hm : 0 < m)
    {price swapPrice : (Fin 4 → E) → ℝ} {p r : E} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (hprice : 4 * m ≤ swapPrice ![p, r, -r, -p])
    (hattain : ∃ g : Fin 4 → E, (∀ i, ‖g i‖ ≤ 1) ∧
      m * (∑ i, ⟪g i, (![p, r, -r, -p] : Fin 4 → E) i⟫_ℝ) =
        swapPrice ![p, r, -r, -p] ∧ IsNormalizedForce m swapPrice g)
    (hlift : ∀ g : Fin 4 → E, IsNormalizedForce m swapPrice g →
      ∃ a b : E, IsNormalizedForce m price ![g 0, g 1, -a, -b] ∧ a + b = g 0 + g 1 ∧
        InDiameterOneDisk (g 0) (g 0 - a) ∧ InDiameterOneDisk (g 3) (b + g 3)) :
    IsNormalizedForce m price
      ![p, r, -((1 / 2 : ℝ) • (p + r)), -((1 / 2 : ℝ) • (p + r))] := by
  obtain ⟨g, hg, hval, hforce⟩ := hattain
  let d : Fin 4 → E := ![p, r, -r, -p]
  have hd : ∀ i, ‖d i‖ = 1 := by intro i; fin_cases i <;> simp [d, hp, hr]
  have heq : g = d := boundary_force_eq_of_saturated hg hd (by
    change 4 ≤ ∑ i, ⟪g i, (![p, r, -r, -p] : Fin 4 → E) i⟫_ℝ
    nlinarith)
  obtain ⟨a, b, h, hs, h₁, h₂⟩ := hlift g hforce
  subst g
  change IsNormalizedForce m price ![p, r, -a, -b] at h
  change a + b = p + r at hs
  change InDiameterOneDisk p (p - a) at h₁
  change InDiameterOneDisk (-p) (b + -p) at h₂
  obtain ⟨ha, hb⟩ := internal_forces_eq_half hp hr hs h₁ (by simpa [sub_eq_add_neg] using h₂)
  simpa [ha, hb] using h

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/ForceSupport.lean
section

/-! # Attainment and linear representation of spectral forces -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators
open Submodule

/-- Joint convexity and positive homogeneity of a tensor price in its placements,
written in the equivalent sublinear form used to construct its forces. -/
structure SublinearPrice {V : Type*} [AddCommGroup V] [Module ℝ V] (h : V → ℝ) : Prop where
  hom : ∀ t : ℝ, 0 ≤ t → ∀ x, h (t • x) = t * h x
  add_le : ∀ x y, h (x + y) ≤ h x + h y

theorem SublinearPrice.zero {V : Type*} [AddCommGroup V] [Module ℝ V] {h : V → ℝ}
    (hs : SublinearPrice h) : h 0 = 0 := by simpa using hs.hom 0 (by norm_num) 0

/-- Hahn–Banach provides a supporting linear functional at any nonzero placement. -/
theorem SublinearPrice.exists_support {V : Type*} [AddCommGroup V] [Module ℝ V] {h : V → ℝ}
    (hs : SublinearPrice h) {u : V} (hu : u ≠ 0) :
    ∃ L : V →ₗ[ℝ] ℝ, L u = h u ∧ ∀ v, L v ≤ h v := by
  let L : V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton u (h u) hu
  have hbound (v : L.domain) : L v ≤ h v := by
    obtain ⟨t, ht⟩ := mem_span_singleton.mp (show (v : V) ∈ ℝ ∙ u from v.2)
    obtain ⟨v, hv⟩ := v
    dsimp at ht
    subst v
    rw [show L ⟨t • u, hv⟩ = t * h u from LinearPMap.mkSpanSingleton'_apply ..]
    change t * h u ≤ h (t • u)
    rcases le_or_gt 0 t with ht | ht
    · rw [hs.hom _ ht]
    · have hop := hs.add_le u (-u)
      rw [add_neg_cancel, hs.zero] at hop
      rw [show t • u = (-t) • (-u) by simp, hs.hom _ (by linarith)]
      nlinarith [mul_nonneg (neg_nonneg.mpr ht.le) hop]
  obtain ⟨f, hext, hf⟩ := exists_extension_of_le_sublinear L h
    (fun t ht ↦ hs.hom t ht.le) hs.add_le hbound
  refine ⟨f, ?_, hf⟩
  exact (hext ⟨u, mem_span_singleton_self u⟩).trans (LinearPMap.mkSpanSingleton_apply ℝ ℝ hu (h u))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Each linear functional on the finite product of position spaces is a tuple
of Euclidean forces. -/
theorem exists_inner_tuple {ι : Type*} [Fintype ι] (L : (ι → E) →ₗ[ℝ] ℝ) :
    ∃ g : ι → E, ∀ x, L x = ∑ i, ⟪g i, x i⟫_ℝ := by
  classical
  let f (i : ι) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (L.comp (LinearMap.single ℝ (fun _ : ι ↦ E) i))
  let g i := (InnerProductSpace.toDual ℝ E).symm (f i)
  refine ⟨g, fun x ↦ ?_⟩
  have heq i (v : E) : ⟪g i, v⟫_ℝ = L (Pi.single i v) := by
    change (InnerProductSpace.toDual ℝ E (g i)) v = _
    rw [show InnerProductSpace.toDual ℝ E (g i) = f i from
      (InnerProductSpace.toDual ℝ E).apply_symm_apply _]
    rfl
  simp only [heq, ← map_sum, Finset.univ_sum_single]

/-- The bound on the price of a one-leg move bounds the norm of each force
at an attaining placement. -/
theorem exists_attaining_normalized_force {h : (Fin 4 → E) → ℝ}
    (hs : SublinearPrice h) {m : ℝ} (hm : 0 < m)
    (hleg : ∀ (i : Fin 4) (v : E), h (Pi.single i v) ≤ m * ‖v‖)
    {u : Fin 4 → E} (hu : u ≠ 0) :
    ∃ g : Fin 4 → E, (∀ i, ‖g i‖ ≤ 1) ∧
      m * (∑ i, ⟪g i, u i⟫_ℝ) = h u ∧ IsNormalizedForce m h g := by
  obtain ⟨L, hL, hsup⟩ := hs.exists_support hu
  obtain ⟨a, ha⟩ := exists_inner_tuple L
  let g i := m⁻¹ • a i
  have hg x : m * (∑ i, ⟪g i, x i⟫_ℝ) = L x := by
    rw [ha]
    simp [g, real_inner_smul_left, ← Finset.mul_sum, hm.ne']
  refine ⟨g, fun i ↦ ?_, (hg _).trans hL, fun x ↦ (hg x).le.trans (hsup x)⟩
  have h := (hg (Pi.single i (g i))).le.trans ((hsup _).trans (hleg _ _))
  have heq : (∑ j, ⟪g j, (Pi.single i (g i) : Fin 4 → E) j⟫_ℝ) = ‖g i‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [heq] at h
  have hh := (mul_le_mul_iff_right₀ hm).mp h
  nlinarith [norm_nonneg (g i)]

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/ForceLift.lean
section

/-! # Lifting a force through a two-phase contraction

Hahn–Banach extends the boundary force from pairs of placements agreeing
on both internal wires. Testing the extended functional on one phase at a
time gives forces for both phases, and testing on glued legs gives cancellation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Placement (E : Type*) := Fin 4 → E

private def glued (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (Placement E × Placement E) where
  carrier := {x | x.1 2 = x.2 0 ∧ x.1 3 = x.2 1}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun hx hy ↦ ⟨congrArg₂ (· + ·) hx.1 hy.1, congrArg₂ (· + ·) hx.2 hy.2⟩
  smul_mem' := fun t _ hx ↦ ⟨congrArg (t • ·) hx.1, congrArg (t • ·) hx.2⟩

private def boundary (x : Placement E × Placement E) : Placement E :=
  ![x.1 0, x.1 1, x.2 2, x.2 3]

private def boundaryLinear (m : ℝ) (g : Fin 4 → E) :
    (Placement E × Placement E) →ₗ[ℝ] ℝ where
  toFun x := m * (∑ i, ⟪g i, boundary x i⟫_ℝ)
  map_add' x y := by simp [boundary, Fin.sum_univ_four, inner_add_right]; ring
  map_smul' t x := by simp [boundary, Fin.sum_univ_four, real_inner_smul_right]; ring

private theorem exists_scaled_inner_tuple (m : ℝ) (hm : 0 < m) (L : Placement E →ₗ[ℝ] ℝ) :
    ∃ k : Fin 4 → E, ∀ x, L x = m * ∑ i, ⟪k i, x i⟫_ℝ := by
  obtain ⟨g, hg⟩ := exists_inner_tuple L
  refine ⟨fun i ↦ m⁻¹ • g i, fun x ↦ ?_⟩
  simp [hg, real_inner_smul_left, ← Finset.mul_sum, hm.ne']

/-- The force-lifting property for two phases follows from the price bound for
contracting co-located legs and from sublinearity of the constituent prices. -/
theorem lift_two_phase_force {m : ℝ} (hm : 0 < m)
    {T H D : (Fin 4 → E) → ℝ} (hH : SublinearPrice H) (hD : SublinearPrice D)
    (hwire : ∀ A B U V C F, T ![A,B,C,F] ≤ H ![A,B,U,V] + D ![U,V,C,F])
    {g : Fin 4 → E} (hg : IsNormalizedForce m T g) :
    ∃ a b : E, IsNormalizedForce m H ![g 0,g 1,-a,-b] ∧
      IsNormalizedForce m D ![a,b,g 2,g 3] := by
  let L := (boundaryLinear m g).toPMap (glued E)
  let P := fun z : Placement E × Placement E ↦ H z.1 + D z.2
  have hsub : SublinearPrice P := by
    constructor
    · intro t ht x
      exact (congrArg₂ (·+·) (hH.hom t ht x.1) (hD.hom t ht x.2)).trans (mul_add ..).symm
    · intro x y
      dsimp [P]
      linarith [hH.add_le x.1 y.1, hD.add_le x.2 y.2]
  have hdom (z : L.domain) : L z ≤ P z := by
    obtain ⟨⟨u,v⟩, huv⟩ := z
    change u 2 = v 0 ∧ u 3 = v 1 at huv
    change m * (∑ i, ⟪g i, boundary (u,v) i⟫_ℝ) ≤ H u + D v
    have h := (hg _).trans (hwire (u 0) (u 1) (u 2) (u 3) (v 2) (v 3))
    have h₁ : ![u 0,u 1,u 2,u 3] = u := by funext i; fin_cases i <;> rfl
    have h₂ : ![u 2,u 3,v 2,v 3] = v := by
      rw [huv.1, huv.2]; funext i; fin_cases i <;> rfl
    simpa only [boundary, h₁, h₂] using h
  obtain ⟨K, hK, hk⟩ := exists_extension_of_le_sublinear L P
    (fun t ht ↦ hsub.hom t ht.le) hsub.add_le hdom
  obtain ⟨l, hl⟩ := exists_scaled_inner_tuple m hm (K.comp (LinearMap.inl ℝ _ _))
  obtain ⟨s, hs⟩ := exists_scaled_inner_tuple m hm (K.comp (LinearMap.inr ℝ _ _))
  change ∀ x, K (x,0) = _ at hl
  change ∀ x, K (0,x) = _ at hs
  have hlForce : IsNormalizedForce m H l := fun x ↦ by
    simpa only [P, hD.zero, add_zero, hl] using hk (x,0)
  have hsForce : IsNormalizedForce m D s := fun x ↦ by
    simpa only [P, hH.zero, zero_add, hs] using hk (0,x)
  have hid (A B U V C F : E) :
      ⟪l 0,A⟫_ℝ + ⟪l 1,B⟫_ℝ + ⟪l 2,U⟫_ℝ + ⟪l 3,V⟫_ℝ +
      (⟪s 0,U⟫_ℝ + ⟪s 1,V⟫_ℝ + ⟪s 2,C⟫_ℝ + ⟪s 3,F⟫_ℝ) =
      ⟪g 0,A⟫_ℝ + ⟪g 1,B⟫_ℝ + ⟪g 2,C⟫_ℝ + ⟪g 3,F⟫_ℝ := by
    let u := ![A,B,U,V]
    let v := ![U,V,C,F]
    have h := hK ⟨(u,v), ⟨rfl,rfl⟩⟩
    change K (u,v) = m * (∑ i, ⟪g i, boundary (u,v) i⟫_ℝ) at h
    rw [show (u,v) = (u,0) + (0,v) by simp, map_add, hl, hs, ← mul_add] at h
    apply (mul_left_cancel₀ hm.ne')
    simpa [u,v,boundary,Fin.sum_univ_four] using h
  have hl₀ : l 0 = g 0 := ext_inner_right ℝ fun t ↦ by simpa using hid t 0 0 0 0 0
  have hl₁ : l 1 = g 1 := ext_inner_right ℝ fun t ↦ by simpa using hid 0 t 0 0 0 0
  have hs₂ : s 2 = g 2 := ext_inner_right ℝ fun t ↦ by simpa using hid 0 0 0 0 t 0
  have hs₃ : s 3 = g 3 := ext_inner_right ℝ fun t ↦ by simpa using hid 0 0 0 0 0 t
  have hl₂ : l 2 = -s 0 := ext_inner_right ℝ fun t ↦ by
    rw [inner_neg_left]; apply eq_neg_of_add_eq_zero_left; simpa using hid 0 0 t 0 0 0
  have hl₃ : l 3 = -s 1 := ext_inner_right ℝ fun t ↦ by
    rw [inner_neg_left]; apply eq_neg_of_add_eq_zero_left; simpa using hid 0 0 0 t 0 0
  have hleq : l = ![g 0,g 1,-s 0,-s 1] := by
    funext i; fin_cases i <;> assumption
  have hseq : s = ![s 0,s 1,g 2,g 3] := by
    funext i; fin_cases i <;> first | rfl | assumption
  exact ⟨s 0,s 1,hleq ▸ hlForce,hseq ▸ hsForce⟩

end FiniteFourier
end LinearAlgebra
end OAI

end

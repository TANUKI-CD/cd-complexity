-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import OAI.LinearAlgebra.SpectralBooks.SquaredDistance
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.AffineSpace.Slope
import OAI.LinearAlgebra.SpectralBooks.AffinePatch
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Ring.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

-- OAI/LinearAlgebra/SpectralBooks/BorderBaseChange.lean
section

/-! # Scalar extension for closures of polynomially parametrized sets

The parameter spaces and even the set of shapes may be infinite. Polynomial identities in
the parameters extend from an infinite ground field, and linear functionals on the extension
field detect whether a polynomial with extension-field coefficients vanishes at a ground point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open MvPolynomial

variable {K : Type*} [Field K] {ι Shape : Type*} {P : Shape → Type*}

/-- The union, over all shapes, of the images of the polynomial maps given by `coords`,
evaluated at points with coordinates in `L`. -/
def polynomialFamilyImage (L : Type*) [Field L] [Algebra K L]
    (coords : (s : Shape) → ι → MvPolynomial (P s) K) : Set (ι → L) :=
  {y | ∃ (s : Shape) (a : P s → L), (fun i ↦ aeval a (coords s i)) = y}

private theorem aeval_ground {L τ : Type*} [Field L] [Algebra K L]
    (a : τ → K) (p : MvPolynomial τ K) :
    aeval (algebraMap K L ∘ a) p = algebraMap K L (aeval a p) :=
  (eval₂_comp _ _ _).symm

private theorem eval_projectedCoeffs {L : Type*} [Field L] [Algebra K L]
    (φ : Module.Dual K L) (p : MvPolynomial ι L) (x : ι → K) :
    eval x (∑ m ∈ p.support, monomial m (φ (p.coeff m))) =
      φ (eval (algebraMap K L ∘ x) p) := by
  classical
  rw [map_sum, eval_eq (algebraMap K L ∘ x), map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial]
  let t := ∏ i ∈ m.support, x i ^ m i
  have h : ∏ i ∈ m.support, (algebraMap K L ∘ x) i ^ m i = algebraMap K L t := by
    simp [t]
  rw [h, mul_comm (p.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm t]
  rfl

/-- An affine point over an infinite field lies in the closure of the polynomial family
if and only if its scalar extension does. -/
theorem mem_polynomialFamilyClosure_baseChange_iff (L : Type*) [Field L] [Algebra K L]
    [Infinite K] (coords : (s : Shape) → ι → MvPolynomial (P s) K) (x : ι → K) :
    algebraMap K L ∘ x ∈ zeroLocus L (vanishingIdeal L (polynomialFamilyImage L coords)) ↔
      x ∈ zeroLocus K (vanishingIdeal K (polynomialFamilyImage K coords)) := by
  constructor
  · intro hx p hp
    have hident (s : Shape) : bind₁ (coords s) p = 0 := by
      apply MvPolynomial.funext
      intro a
      change aeval a _ = aeval a _
      rw [map_zero, aeval_bind₁]
      exact hp _ ⟨s, a, rfl⟩
    have hmem : map (algebraMap K L) p ∈ vanishingIdeal L (polynomialFamilyImage L coords) := by
      rintro _ ⟨s, a, rfl⟩
      change eval _ (map _ _) = 0
      rw [eval_map]
      change aeval (fun i ↦ aeval a (coords s i)) p = 0
      rw [← aeval_bind₁, hident, map_zero]
    apply (algebraMap K L).injective
    rw [map_zero, ← aeval_ground]
    exact (eval_map _ _ _).symm.trans (hx _ hmem)
  · intro hx p hp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro φ
    change φ (eval (algebraMap K L ∘ x) p) = 0
    rw [← eval_projectedCoeffs]
    apply hx
    rintro _ ⟨s, a, rfl⟩
    change eval _ _ = 0
    rw [eval_projectedCoeffs]
    have heval : eval (algebraMap K L ∘ (fun i ↦ aeval a (coords s i))) p = 0 := by
      apply hp
      exact ⟨s, algebraMap K L ∘ a, _root_.funext fun i ↦ aeval_ground a (coords s i)⟩
    rw [heval, map_zero]

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DualNorming.lean
section

/-! # Norming by derivatives of the norm

The derivative of a norm at any nonzero differentiability point also occurs
at the normalization of that point. In finite dimension these derivatives
approximate the norm of every vector from below.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of the norm at its differentiable unit vectors. -/
def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}

theorem smoothNormDerivatives_norm_le_one {f : E →L[ℝ] ℝ}
    (hf : f ∈ smoothNormDerivatives E) : ‖f‖ ≤ 1 := by
  obtain ⟨x, _, hx⟩ := hf
  rw [← hx.fderiv]
  exact NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E))

theorem exists_smoothNormDerivative_gt [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E) {r : ℝ} (hr : r < ‖v‖) :
    ∃ f ∈ smoothNormDerivatives E, r < f v := by
  obtain ⟨x, hxv, hx⟩ := Metric.dense_iff.mp (dense_differentiableAt_norm (E := E))
    v ((‖v‖ - r) / 2) (by linarith)
  change DifferentiableAt ℝ (fun z : E => ‖z‖) x at hx
  have hx0 : x ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hx)
  let f := fderiv ℝ (fun z : E => ‖z‖) x
  have hmem : f ∈ smoothNormDerivatives E :=
    ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0,
      hx.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  refine ⟨f, hmem, ?_⟩
  have hdiff : f (x - v) ≤ ‖x - v‖ := calc
    f (x - v) ≤ ‖f (x - v)‖ := le_norm_self _
    _ ≤ ‖f‖ * ‖x - v‖ := f.le_opNorm _
    _ ≤ 1 * ‖x - v‖ := by gcongr; exact smoothNormDerivatives_norm_le_one hmem
    _ = ‖x - v‖ := one_mul _
  rw [map_sub, show f x = ‖x‖ from hx.fderiv_norm_self] at hdiff
  rw [Metric.mem_ball, dist_eq_norm] at hxv
  have htri := norm_sub_norm_le v x
  rw [norm_sub_rev] at htri
  linarith

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DualHull.lean
section

/-! # The closed convex hull of norming functionals

In finite dimension every linear functional on the dual is evaluation at a
vector. Separation then shows that the dual unit ball is contained in the
closed convex hull of any family which recovers the norm pointwise.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mem_closure_convexHull_of_norming {S : Set (E →L[ℝ] ℝ)}
    (hS : ∀ x : E, ∀ r < ‖x‖, ∃ g ∈ S, r < g x) {f : E →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) :
    f ∈ closure (convexHull ℝ S) := by
  by_contra hout
  obtain ⟨L, r, hsep, hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S).closure isClosed_closure hout
  let L' : Module.Dual ℝ (Module.Dual ℝ E) :=
    L.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  let x := (Module.evalEquiv ℝ E).symm L'
  have heval (g : E →L[ℝ] ℝ) : g x = L g :=
    Module.apply_evalEquiv_symm_apply ℝ E g.toLinearMap L'
  have hfx : f x ≤ ‖x‖ := calc
    f x ≤ ‖f x‖ := le_abs_self _
    _ ≤ 1 * ‖x‖ := f.le_of_opNorm_le hf x
    _ = ‖x‖ := one_mul _
  rw [← heval f] at hr
  obtain ⟨g, hg, hrg⟩ := hS x r (hr.trans_le hfx)
  rw [heval g] at hrg
  exact (hsep g (subset_closure (subset_convexHull ℝ S hg))).not_gt hrg

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Dual.lean
section

/-!
# Extending the crossing inequality to the dual ball

For fixed weights the sum of the squared norms on the two crossing cuts is jointly
convex and continuous. It therefore obeys any uniform bound on the product
of the closed convex hulls of the test functionals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform crossing bound on test vectors extends to their closed convex hull. -/
theorem crossingBound_closure_convexHull (S : Set E) (t u C : ℝ)
    (h : ∀ f ∈ S, ∀ g ∈ S, ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C)
    {f g : E} (hf : f ∈ closure (convexHull ℝ S)) (hg : g ∈ closure (convexHull ℝ S)) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C := by
  let plus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E + u • LinearMap.snd ℝ E E
  let minus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E - u • LinearMap.snd ℝ E E
  let A := {p : E × E | ‖t • p.1 + u • p.2‖ ^ 2 + ‖t • p.1 - u • p.2‖ ^ 2 ≤ C}
  have hsq : ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hplus : ConvexOn ℝ univ (fun p : E × E ↦ ‖plus p‖ ^ 2) := hsq.comp_linearMap plus
  have hminus : ConvexOn ℝ univ (fun p : E × E ↦ ‖minus p‖ ^ 2) := hsq.comp_linearMap minus
  have hc : Convex ℝ A := by
    simpa [A, plus, minus] using (hplus.add hminus).convex_le C
  have hclosed : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hp : (f, g) ∈ closure (convexHull ℝ (S ×ˢ S)) := by
    rw [convexHull_prod, closure_prod_eq]
    exact ⟨hf, hg⟩
  exact closure_minimal (convexHull_min (fun p hp ↦ h p.1 hp.1 p.2 hp.2) hc) hclosed hp

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- The dual unit ball is the closed convex hull of the derivatives at smooth unit vectors. -/
theorem closure_convexHull_smoothNormDerivatives :
    closure (convexHull ℝ (smoothNormDerivatives E)) = Metric.closedBall 0 1 := by
  apply Subset.antisymm
  · apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall ..)
    intro f hf
    simpa using smoothNormDerivatives_norm_le_one hf
  · exact fun _ hf ↦ mem_closure_convexHull_of_norming
      (fun x _ hr ↦ exists_smoothNormDerivative_gt x hr) (by simpa using hf)

/-- The crossing-dual inequality at smooth unit vectors controls all dual vectors
of norm at most one, with the same weights and bound. -/
theorem dualBall_crossingBound_of_smooth (t u : ℝ)
    (h : ∀ (x y : E) (f g : E →L[ℝ] ℝ), ‖x‖ = 1 → ‖y‖ = 1 →
      HasFDerivAt (fun z : E ↦ ‖z‖) f x → HasFDerivAt (fun z : E ↦ ‖z‖) g y →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))
    (f g : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  apply crossingBound_closure_convexHull (smoothNormDerivatives E) t u
  · rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩
    exact h x y a b hx hy ha hb
  · simpa [closure_convexHull_smoothNormDerivatives] using hf
  · simpa [closure_convexHull_smoothNormDerivatives] using hg

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/NonTripodSlope.lean
section

/-! # A nondegenerate hinge in a non-tripod triangle

On a unit-speed side, the two reverse triangle inequalities give two affine
lower bounds for the distance to the opposite vertex. If both bounds are
strict at an interior point, the secants to the endpoints trap a derivative
strictly between minus one and one. This is the analytic step in the
non-tree-to-plane implication of the row-ordered circuit dichotomy.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- An interior defect in the tripod distance formula supplies a positive
distance with derivative of absolute value strictly less than one. -/
theorem exists_nonunit_slope {f : ℝ → ℝ} {L t : ℝ}
    (hlip : LipschitzOnWith 1 f (Icc 0 L)) (hcv : ConvexOn ℝ (Icc 0 L) f)
    (ht : t ∈ Ioo 0 L) (htpos : 0 < f t)
    (hleft : f 0 - t < f t) (hright : f L - (L - t) < f t) :
    ∃ y ∈ Ioo 0 L, 0 < f y ∧ DifferentiableAt ℝ f y ∧ |deriv f y| < 1 := by
  have hit : t ∈ interior (Icc 0 L) := by simpa only [interior_Icc] using ht
  obtain ⟨Y, hY, hprop⟩ := exists_differentiable_seq_above_facet hlip hit htpos
    (e := (1 : ℝ)) (by simp)
  have hyin (j : ℕ) : Y j ∈ Ioo 0 L := by simpa only [interior_Icc] using (hprop j).1
  have hcont := hlip.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp hit)
  have hf := hcont.tendsto.comp hY
  have hl := (tendsto_const_nhds.sub hY).eventually_lt hf hleft
  have hr := (tendsto_const_nhds.sub (tendsto_const_nhds.sub hY)).eventually_lt hf hright
  obtain ⟨j, hjl, hjr⟩ := (hl.and hr).exists
  have hy := hyin j
  have hL := (lt_trans hy.1 hy.2).le
  have hd := (hprop j).2.2.2
  refine ⟨Y j, hy, (hprop j).2.2.1, hd, abs_lt.mpr ⟨?_, ?_⟩⟩
  · apply lt_of_lt_of_le _ (hcv.slope_le_deriv (left_mem_Icc.mpr hL) (show Y j ∈ Icc 0 L from ⟨hy.1.le, hy.2.le⟩)
      hy.1 hd)
    rw [slope_def_field, sub_zero, lt_div_iff₀ hy.1]
    change f 0 - Y j < f (Y j) at hjl
    linarith
  · apply lt_of_le_of_lt (hcv.deriv_le_slope (show Y j ∈ Icc 0 L from ⟨hy.1.le, hy.2.le⟩) (right_mem_Icc.mpr hL)
      hy.2 hd) _
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hy.2)]
    change f L - (L - Y j) < f (Y j) at hjr
    linarith

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/MatrixPower.lean
section

/-! # Tensor powers of rectangular matrix multiplication -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

private theorem matrixCoefficients_rankAtMost_reindex {F A B C A' B' C' : Type*}
    [Field F] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq A'] [DecidableEq B'] [DecidableEq C']
    (f : A' ≃ A) (g : B' ≃ B) (j : C' ≃ C) {r : ℕ}
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A' B' C') r := by
  have h' := h.pullback (Prod.map f g) (Prod.map g j) (Prod.map j f)
  convert h' using 1
  funext x y z
  simp [Tensor.pullback, Tensor.matrixCoefficients]

/-- The `k`-fold tensor power of a matrix multiplication tensor has the same rank
as the matrix multiplication tensor with each wire dimension raised to `k`. -/
theorem tensorRank_matrixTensor_power (F : Type*) [Field F] (a b c k : ℕ) :
    tensorRank (Tensor.power (matrixTensor F a b c) k) =
      tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)) := by
  let e (n : ℕ) : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivFinOfCardEq (by simp)
  apply le_antisymm <;> apply tensorRank_le_of_rankAtMost
  · have h := matrixCoefficients_rankAtMost_reindex (e c) (e a) (e b)
      (rankAtMost_tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)))
    have h' := h.pullback
      (fun x : Fin k → Fin c × Fin a => (fun i => (x i).1, fun i => (x i).2))
      (fun y : Fin k → Fin a × Fin b => (fun i => (y i).1, fun i => (y i).2))
      (fun z : Fin k → Fin b × Fin c => (fun i => (z i).1, fun i => (z i).2))
    convert h' using 1
    funext x y z
    exact Tensor.matrixCoefficients_power k
      (fun i => (x i).1, fun i => (x i).2)
      (fun i => (y i).1, fun i => (y i).2)
      (fun i => (z i).1, fun i => (z i).2)
  · exact matrixCoefficients_rankAtMost_reindex (e c).symm (e a).symm (e b).symm
      (matrix_power_rankAtMost F k)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Norm.lean
section

/-! # Recovering the norm from the dual parallelogram bound -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Applying the upper parallelogram bound to the two diagonals recovers its reverse. -/
theorem parallelogram_eq_of_le (h : ∀ a b : V,
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) (x y : V) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine le_antisymm (h x y) ?_
  have h' := h (x + y) (x - y)
  have hp : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
  have hm : x + y - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
  rw [hp, hm, norm_smul, norm_smul, Real.norm_ofNat] at h'
  linarith

/-- The dual parallelogram bound forces the original norm to come from a real inner product.
The Hahn–Banach embedding into the bidual followed by inverse Riesz is an isometry into
the dual with its Jordan–von Neumann inner product. -/
theorem innerProductSpace_of_dualParallelogramLe
    (h : ∀ a b : StrongDual ℝ V,
      ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  let : InnerProductSpace ℝ (StrongDual ℝ V) :=
    InnerProductSpace.ofNorm ℝ fun a b ↦ by simpa [sq] using parallelogram_eq_of_le h a b
  let j := NormedSpace.inclusionInDoubleDualLi (E := V) ℝ
  let r := (InnerProductSpace.toDual ℝ (StrongDual ℝ V)).symm
  refine ⟨InnerProductSpace.ofNorm ℝ fun x y ↦ ?_⟩
  simpa only [← r.map_add, ← r.map_sub, ← j.map_add, ← j.map_sub,
    LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    using parallelogram_law_with_norm_mul ℝ (r (j x)) (r (j y))

/-- The positive-weight bound on the dual unit ball gives the full-norm inequality
by normalizing the two nonzero functionals separately. -/
theorem innerProductSpace_of_dualBallParallelogramLe
    (h : ∀ (t u : ℝ), 0 < t → 0 < u → ∀ f g : StrongDual ℝ V, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  apply innerProductSpace_of_dualParallelogramLe
  intro a b
  by_cases ha : a = 0
  · subst a; simp; linarith
  by_cases hb : b = 0
  · subst b; simp; linarith
  have normed (v : StrongDual ℝ V) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hv)]
  simpa [smul_smul, norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb] using
    h ‖a‖ ‖b‖ (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
      (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (normed a ha) (normed b hb)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FiniteMetricModel.lean
section

/-! # Finite metric configurations for spectral norm rigidity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every finite labeled configuration of `E` occurs isometrically in `X`. -/
def FiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ q : I → X, ∀ i j, dist (q i) (q j) = dist (p i) (p j)

/-- The finite-configuration form of the manuscript's norm rigidity criterion.
Translations into the sector let us use scale one here. -/
def SectorNormRigidity (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    FiniteMetricModel X E → Nonempty (InnerProductSpace ℝ E)

/-- A separate positive scale is allowed for each finite configuration. -/
def ScaledFiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ c : ℝ, 0 < c ∧ ∃ q : I → X,
    ∀ i j, dist (q i) (q j) = c * dist (p i) (p j)

/-- Norm rigidity for finite configurations realized at independent positive scales. -/
def ScaledSectorNormRigidity (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ScaledFiniteMetricModel X E → Nonempty (InnerProductSpace ℝ E)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SectorBoundary.lean
section

/-!
# Extending a seminorm description from the interior

Moving both endpoints toward a fixed interior point gives interior chords.
Their image endpoints tend to the original endpoints by the constant-speed law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

/-- An affine constant-speed map on a convex set with nonempty interior inherits
the interior seminorm distance formula on every chord of the set. -/
theorem convex_chord_dist_boundary {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1-t) • p + t • q)) = t * dist (H p) (H q))
    (N : Seminorm ℝ E) (hN : ∀ p ∈ interior C, ∀ q ∈ interior C,
      dist (H p) (H q) = N (p-q)) :
    ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨o, ho⟩ := hI
  let chord (x : E) (t : ℝ) := (1-t) • x + t • o
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hzero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim (x : E) (hx : x ∈ C) :
      Tendsto (fun t ↦ H (chord x t)) (𝓝[>] 0) (𝓝 (H x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hzero.mul_const (dist (H x) (H o))
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hsmall] with t ht
    exact (hseg x hx o (interior_subset ho) t ⟨ht.1.le, ht.2.le⟩).symm.trans (dist_comm _ _)
  have hint (x : E) (hx : x ∈ C) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      chord x t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨1-t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  intro p hp q hq
  have hnorm := ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const (N (p-q))
  apply tendsto_nhds_unique ((hlim p hp).dist (hlim q hq))
  simp only [sub_zero, one_mul] at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  rw [hN _ (hint p hp t ht) _ (hint q hq t ht)]
  simp only [chord, add_sub_add_right_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DepthLimit.lean
section

/-! # The two limits in the exterior split tree

At depth `a`, the tree has `2 ^ a` leaves. The resulting factor costs
`a * log 2 / log q` in the exponent and vanishes as the wire dimension
`q` grows. The remaining width error vanishes as the split depth grows.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

/-- Finite logarithmic bound for a wire whose normalized leaves have common
exponent bound `b` at depth `a`. -/
theorem relocation_depth_log_bound {q d b : ℝ} (hq : 1 < q) (a : ℕ)
    (h : q ^ d ≤ (2 : ℝ) ^ a * q ^ b) :
    d ≤ b + a * log 2 / log q := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hq₀ _) h
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hq₀ _).ne',
    Real.log_pow, Real.log_rpow hq₀, Real.log_rpow hq₀] at hl
  have : d - b ≤ a * log 2 / log q :=
    (le_div_iff₀ (Real.log_pos hq)).2 (by linarith only [hl])
  linarith only [this]

/-- For each fixed split depth the leaf-count factor disappears as the
integer wire dimension grows. The error may depend on the depth. -/
theorem relocation_fixed_depth_bound {d b : ℝ} (a : ℕ) {err : ℕ → ℝ}
    (herr : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ d ≤ (2 : ℝ) ^ a * (q : ℝ) ^ (b + err q)) :
    d ≤ b := by
  have hlog : Tendsto (fun q : ℕ ↦ log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcount : Tendsto (fun q : ℕ ↦ a * log 2 / log (q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlim : Tendsto (fun q : ℕ ↦ b + err q + a * log 2 / log (q : ℝ)) atTop (𝓝 b) := by
    simpa using (herr.const_add b).add hcount
  apply ge_of_tendsto hlim
  filter_upwards [h, eventually_gt_atTop 1] with q hq hq₁
  exact relocation_depth_log_bound (by exact_mod_cast hq₁) a hq

/-- For a fixed finite set of leaves, their individual exponent errors can
be replaced by one vanishing error. The sum of the normalized values then
has a prefactor equal to the number of leaves. -/
theorem relocation_leaf_sum_bound {ι : Type*} [Fintype ι] (v : ι → ℕ → ℝ) {b : ℝ}
    (h : ∀ i, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, v i q ≤ (q : ℝ) ^ (b + e q)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, ∑ i, v i q ≤ Fintype.card ι * (q : ℝ) ^ (b + e q) := by
  classical
  choose err herr hleaf using h
  refine ⟨fun q ↦ ∑ i, |err i q|, ?_, ?_⟩
  · simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ (herr i).abs)
  filter_upwards [eventually_all.mpr hleaf, eventually_ge_atTop 1] with q hq hq₁
  calc
    _ ≤ ∑ _i : ι, (q : ℝ) ^ (b + ∑ j, |err j q|) := by
      apply Finset.sum_le_sum
      intro i _
      have hei : err i q ≤ ∑ j, |err j q| := (le_abs_self _).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (err j q)) (Finset.mem_univ i))
      exact (hq i).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq₁)
        (add_le_add_right hei b))
    _ = _ := by simp

/-- Letting the depth grow removes the width loss from repeated halving. -/
theorem relocation_width_limit {d B w : ℝ}
    (h : ∀ a : ℕ, d ≤ B + w / (2 : ℝ) ^ a) : d ≤ B := by
  have hw : Tendsto (fun a : ℕ ↦ w / (2 : ℝ) ^ a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact ge_of_tendsto' (by simpa using hw.const_add B) h

/-- A path with error at most `ε` per split loses at most `a * ε`.
This bound at every positive tolerance and depth gives the exact inequality. -/
theorem relocation_depth_slack_limit {d B w : ℝ}
    (h : ∀ (a : ℕ) (ε : ℝ), 0 < ε → d ≤ B + w / (2 : ℝ) ^ a + a * ε) : d ≤ B := by
  apply relocation_width_limit (w := w)
  intro a
  have he : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply ge_of_tendsto' (by simpa using (he.const_mul (a : ℝ)).const_add (B + w / (2 : ℝ) ^ a))
  intro n
  exact h a _ (by positivity)

/-- The root exponent is bounded by the coupling cost if the finite split
bounds hold at every depth, with a vanishing dimension error for each depth. -/
theorem relocation_iterated_depth_bound {d B w : ℝ}
    (h : ∀ a : ℕ, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ d ≤
        (2 : ℝ) ^ a * (q : ℝ) ^ (B + w / (2 : ℝ) ^ a + err q)) :
    d ≤ B := by
  apply relocation_width_limit (w := w)
  intro a
  obtain ⟨err, herr, hq⟩ := h a
  exact relocation_fixed_depth_bound a herr hq

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ManyRelocationDepth.lean
section

/-! # Cycling the marked indices in a relocation tree

In each round of the many-index relocation argument all marked coordinates are
split once. The ideal table and its threshold at a node depend on its finite
branch history. Thus the finitely many wire-ratio estimates needed for a fixed
schedule can be made simultaneous before selecting an actual branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

namespace ManyRelocation

/-- A fixed order of marks, repeated once per round. -/
def rounds (r : ℕ) : ℕ → List (Fin r)
  | 0 => []
  | n + 1 => List.finRange r ++ rounds r n

@[simp] theorem count_rounds {r : ℕ} (j : Fin r) (n : ℕ) : (rounds r n).count j = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rounds, ih, Nat.add_comm]

@[simp] theorem length_rounds (r n : ℕ) : (rounds r n).length = r * n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => simp [rounds, ih, Nat.mul_succ, Nat.add_comm]

variable {ι T : Type*} (child : T → ι → Bool → T)

/-- The leaf tables reached after splitting a specified list of coordinates. -/
def Reaches : List ι → T → T → Prop
  | [], N, M => N = M
  | i :: rest, N, M => ∃ b, Reaches rest (child N i b) M

/-- A side condition holds at every internal node of the prescribed finite tree. -/
def AtEveryNode (ok : T → ι → Prop) : List ι → T → Prop
  | [], _ => True
  | i :: rest, N => ok N i ∧ ∀ b, AtEveryNode ok rest (child N i b)

/-- All internal nodes can use the same sufficiently large tensor power, even
when their individual dimension thresholds depend on the history of splits. -/
theorem eventually_atEveryNode {I : Type*} {l : Filter I} (ok : I → T → ι → Prop)
    (inv : T → Prop) (pres : ∀ N i b, inv N → inv (child N i b))
    (h : ∀ N i, inv N → ∀ᶠ n in l, ok n N i) (sites : List ι) (N : T) (hN : inv N) :
    ∀ᶠ n in l, AtEveryNode child (ok n) sites N := by
  induction sites generalizing N with
  | nil => exact .of_forall fun _ => trivial
  | cons i rest ih =>
    filter_upwards [h N i hN, ih (child N i false) (pres N i false hN),
        ih (child N i true) (pres N i true hN)] with n hroot hleft hright
    exact ⟨hroot, fun b => by cases b <;> assumption⟩

/-- Each split halves the range on its own coordinate and never increases the
range along other coordinates. -/
theorem width_at_leaf [DecidableEq ι] (width : T → ι → ℝ)
    (hsplit : ∀ N i b, width (child N i b) i ≤ width N i / 2)
    (hother : ∀ N i j b, j ≠ i → width (child N i b) j ≤ width N j)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) (j : ι) :
    width M j ≤ width N j / 2 ^ sites.count j := by
  induction sites generalizing N with
  | nil => cases h; simp
  | cons i rest ih =>
    obtain ⟨b, h⟩ := h
    refine (ih h).trans ?_
    by_cases hij : j = i
    · subst j
      simp only [List.count_cons_self, pow_succ]
      rw [mul_comm ((2 : ℝ) ^ _), ← div_div]
      exact div_le_div_of_nonneg_right (hsplit N i b) (by positivity)
    · simp only [List.count_cons_of_ne (Ne.symm hij)]
      exact div_le_div_of_nonneg_right (hother N i j b hij) (by positivity)

theorem le_of_reaches [Preorder T] (parent : ∀ N i b, child N i b ≤ N)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) : M ≤ N := by
  induction sites generalizing N with
  | nil => cases h; rfl
  | cons i rest ih =>
    obtain ⟨b, hb⟩ := h
    exact (ih hb).trans (parent N i b)

/-- Select a surviving actual tensor at every split. The error in the lower
bound on the interior value and the upper bound on endpoint values both grow
by at most one step tolerance per level. -/
theorem selectedLeaf {X : Type*} (inside : X → ℝ) (bounded : X → T → ℝ → Prop)
    (ok : T → ι → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ x N i σ, ok N i → 0 ≤ σ → bounded x N σ →
      ∃ y b, inside x ≤ inside y + ε ∧ bounded y (child N i b) (σ + ε))
    (sites : List ι) (N : T) (x : X) {σ : ℝ} (hσ : 0 ≤ σ) (hx : bounded x N σ)
    (hcheck : AtEveryNode child ok sites N) :
    ∃ y M, Reaches child sites N M ∧ inside x ≤ inside y + sites.length * ε ∧
      bounded y M (σ + sites.length * ε) := by
  induction sites generalizing N x σ with
  | nil => exact ⟨x, N, rfl, by simp, by simpa using hx⟩
  | cons i rest ih =>
    obtain ⟨y, b, hxy, hy⟩ := step x N i σ hcheck.1 hσ hx
    obtain ⟨z, M, hpath, hyz, hz⟩ := ih (child N i b) y (add_nonneg hσ hε) hy (hcheck.2 b)
    refine ⟨z, M, ⟨b, hpath⟩, ?_, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · convert hz using 1
      simp [add_mul]
      ring

end ManyRelocation

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Exterior/Signs.lean
section

/-! # Signs of exterior creation and contraction on subset coordinates -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

/-- The two orders of creation at one index and contraction at another
give opposite coefficients, including in characteristic two. -/
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Exterior/Exterior.lean
section

/-!
# Creation and contraction in the ordered subset basis

The two orders of creation and contraction give the identity in the
wire-transport appendix, over any commutative ring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]

/-- The creation/contraction anticommutator on degree `b + 1`. Its two
summands factor through degrees `b + 2` and `b` respectively. -/
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]

/-- Splitting a marked coefficient vector into the two exterior orders
introduces a diagonal pair of basis labels. -/
theorem split_coeff (v : Fin Q → K) (i : Fin Q) (R S : Level Q (b + 1)) :
    (∑ j, (contract (b := b + 1) K j * create (b := b + 1) K i) R S * v j) +
      (∑ j, (create (b := b) K i * contract (b := b) K j) R S * v j) =
        (if R = S then 1 else 0) * v i := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, ← Matrix.add_apply]
  simp_rw [anticommutator]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/NormalTail.lean
section

/-! # Standard normal upper tail -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set

section

/-- The standard normal upper-tail function. -/
noncomputable def normalTail (s : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Ioi s)

theorem normalTail_nonneg (s : ℝ) : 0 ≤ normalTail s := measureReal_nonneg

theorem normalTail_le_one (s : ℝ) : normalTail s ≤ 1 := measureReal_le_one

theorem normalTail_continuous : Continuous normalTail := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  change Continuous (fun b : ℝ ↦ (gaussianReal 0 1).real (Ioi b))
  rw [continuous_iff_continuousAt]
  intro s
  have h : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (s - 1)) (gaussianReal 0 1) :=
    (integrable_const _).integrableOn
  simpa only [setIntegral_one_eq_measureReal] using
    (h.continuousOn_Ici_primitive_Ioi.continuousAt (Ici_mem_nhds (by linarith : s - 1 < s)))

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GaussianSquares.lean
section

/-! # Mean square of independent standard Gaussian coordinates -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

section

/-- The law of a countably infinite sequence of independent standard normals. -/
noncomputable def gaussianSequence : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

instance : IsProbabilityMeasure gaussianSequence := by
  unfold gaussianSequence
  infer_instance

theorem gaussianSequence_map_zero :
    Measure.map (fun x : ℕ → ℝ ↦ x 0) gaussianSequence = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) 0

/-- The empirical second moment of the coordinates after the zeroth tends to one. -/
theorem gaussianSquares_tendsto :
    ∀ᵐ x ∂gaussianSequence, Tendsto
      (fun d : ℕ ↦ (∑ i ∈ Finset.range d, x (i + 1) ^ 2) / (d : ℝ)) atTop (𝓝 1) := by
  let X (i : ℕ) (x : ℕ → ℝ) := x (i + 1) ^ 2
  have hLaw (i : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x (i + 1)) (gaussianReal 0 1)
      gaussianSequence :=
    ⟨(measurable_pi_apply (i + 1)).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) (i + 1)⟩
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ ↦ x) (by simp) 2
  have hIndep : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i ^ 2) gaussianSequence :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (t : ℝ) ↦ t ^ 2) (by fun_prop)
  have hmean : ∫ x, X 0 x ∂gaussianSequence = 1 := by
    calc
      _ = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 :=
        (hLaw 0).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
      _ = 1 := by
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id'.aemeasurable] at hv
        simpa using hv
  rw [← hmean]
  exact strong_law_ae_real X ((hLaw 0).integrable_comp hsq)
    (fun i j hij ↦ hIndep.indepFun (Nat.succ_ne_succ_iff.mpr hij))
    (fun i ↦ ((hLaw i).identDistrib (hLaw 0)).comp (u := fun t : ℝ ↦ t ^ 2) (by fun_prop))

/-- The Student variate with `d` degrees of freedom, coupled to its limiting normal
using independent Gaussian coordinates for its denominator. -/
noncomputable def studentVariate (d : ℕ) (x : ℕ → ℝ) : ℝ :=
  x 0 / Real.sqrt ((∑ i ∈ Finset.range d, x (i + 1) ^ 2) / (d : ℝ))

@[fun_prop]
theorem measurable_studentVariate (d : ℕ) : Measurable (studentVariate d) := by
  unfold studentVariate
  fun_prop

/-- Under the Gaussian coupling the Student variates converge almost surely to the numerator. -/
theorem studentVariate_tendsto :
    ∀ᵐ x ∂gaussianSequence, Tendsto (fun d ↦ studentVariate d x) atTop (𝓝 (x 0)) := by
  filter_upwards [gaussianSquares_tendsto] with x hx
  simpa only [studentVariate, Pi.div_def, Real.sqrt_one, div_one] using
    (tendsto_const_nhds (x := x 0)).div hx.sqrt (by simp)

/-- Upper tails of the Student variates converge to the standard Gaussian tail,
including along any sequence of convergent thresholds. -/
theorem studentVariate_tail_tendsto {s : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun d ↦ gaussianSequence.real {x | s d ≤ studentVariate d x})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Ici a))) := by
  have hLaw : HasLaw (fun x : ℕ → ℝ ↦ x 0) (gaussianReal 0 1) gaussianSequence :=
    ⟨(measurable_pi_apply 0).aemeasurable, gaussianSequence_map_zero⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hne : ∀ᵐ x ∂gaussianSequence, x 0 ≠ a :=
    (hLaw.ae_iff (p := fun t ↦ t ≠ a) (by fun_prop)).mpr ((gaussianReal 0 1).ae_ne a)
  have hlim : Tendsto (fun d ↦ gaussianSequence {x | s d ≤ studentVariate d x})
      atTop (𝓝 (gaussianSequence {x | a ≤ x 0})) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        (measurableSet_le measurable_const (measurable_pi_apply 0))
        (fun d ↦ measurableSet_le measurable_const (measurable_studentVariate d))
    filter_upwards [studentVariate_tendsto, hne] with x hx hxa
    rcases lt_or_gt_of_ne hxa with h | h
    · filter_upwards [hx.eventually_lt hs h] with d hd
      exact iff_of_false (not_le.mpr hd) (not_le.mpr h)
    · filter_upwards [hs.eventually_lt hx h] with d hd
      exact iff_of_true hd.le h.le
  have htail : gaussianSequence.real {x | a ≤ x 0} = (gaussianReal 0 1).real (Set.Ici a) :=
    hLaw.measureReal_eq (p := fun t ↦ a ≤ t) measurableSet_Ici
  rw [← htail]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedMachine.lean
section

/-!
# The clocked signed multitape machine

The signed witness uses a fixed encoding of finite programs. The semantics here give each
program a read-only input tape and a specified number of work tapes. A branch instruction
requests one fresh bit. Both continuations count, even when they have identical configurations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedMachine

inductive Symbol where
  | blank | zero | one
  deriving DecidableEq, BEq, Repr

inductive Direction where
  | left | stay | right
  deriving DecidableEq, BEq, Repr

inductive Output where
  | zero | pos | neg
  deriving DecidableEq, BEq, Repr

/-- Integer returned by a valid halt. -/
def Output.value : Output → ℤ
  | .zero => 0
  | .pos => 1
  | .neg => -1

/-- A simultaneous tape operation. Each work head writes a symbol before moving. -/
structure Transition where
  state : ℕ
  inputMove : Direction
  workMoves : List (Symbol × Direction)
  deriving DecidableEq, BEq, Repr

inductive Action where
  | halt (out : Output)
  | step (a : Transition)
  | branch (a b : Transition)
  deriving DecidableEq, BEq, Repr

/-- The input and work symbols are tested at the current head positions. -/
structure Rule where
  state : ℕ
  inputSymbol : Symbol
  workSymbols : List Symbol
  action : Action
  deriving DecidableEq, BEq, Repr

structure Program where
  workTapes : ℕ
  table : List Rule
  deriving DecidableEq, BEq, Repr

/-- A two-sided tape, with the nearest cell first on either side of the head.
Missing list entries are blank. -/
structure Tape where
  left : List Symbol
  head : Symbol
  right : List Symbol
  deriving Repr

def Tape.blank : Tape := ⟨[], .blank, []⟩

def Tape.move (t : Tape) : Direction → Tape
  | .left => ⟨t.left.tail, t.left.headD .blank, t.head :: t.right⟩
  | .stay => t
  | .right => ⟨t.head :: t.left, t.right.headD .blank, t.right.tail⟩

def Tape.writeMove (t : Tape) (sd : Symbol × Direction) : Tape :=
  ({t with head := sd.1} : Tape).move sd.2

structure Config where
  state : ℕ
  inputTape : Tape
  work : List Tape
  deriving Repr

/-- Start in state zero with the head on the first bit of the whole input, including the
program prefix. All work tapes start blank. -/
def Program.initial (p : Program) (input : List Bool) : Config :=
  let bits := input.map (fun b ↦ if b then Symbol.one else Symbol.zero)
  ⟨0, ⟨[], bits.headD .blank, bits.tail⟩, List.replicate p.workTapes Tape.blank⟩

def Config.advance (cfg : Config) (t : Transition) : Option Config :=
  if t.workMoves.length = cfg.work.length then
    some ⟨t.state, cfg.inputTape.move t.inputMove, cfg.work.zipWith Tape.writeMove t.workMoves⟩
  else none

/-- The four possible outcomes of interpreting one instruction. -/
inductive Outcome (C : Type*) where
  | fail
  | halt (out : Output)
  | step (cfg : C)
  | branch (a b : C)

def Program.next (p : Program) (cfg : Config) : Outcome Config :=
  let workSymbols := cfg.work.map Tape.head
  let rule := p.table.find? (fun r ↦
    r.state == cfg.state && r.inputSymbol == cfg.inputTape.head &&
    r.workSymbols == workSymbols)
  match rule.map Rule.action with
  | none => .fail
  | some (.halt out) => .halt out
  | some (.step t) =>
    match cfg.advance t with
    | some cfg' => .step cfg'
    | none => .fail
  | some (.branch a b) =>
    match cfg.advance a, cfg.advance b with
    | some ca, some cb => .branch ca cb
    | _, _ => .fail

/-- Sum the values of the paths which halt within the remaining clock budget. -/
def run {C : Type*} (next : C → Outcome C) : ℕ → C → ℤ
  | 0, _ => 0
  | n + 1, c =>
    match next c with
    | .fail => 0
    | .halt out => out.value
    | .step c' => run next n c'
    | .branch a b => run next n a + run next n b

theorem abs_run_le {C : Type*} (next : C → Outcome C) (fuel : ℕ) (c : C) :
    |run next fuel c| ≤ (2 : ℤ) ^ fuel := by
  induction fuel generalizing c with
  | zero => simp [run]
  | succ n ih =>
    have h₁ : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by decide)
    have h₂ : (2 : ℤ) ^ n ≤ 2 ^ (n + 1) := by
      rw [pow_succ, mul_two]
      omega
    cases h : next c with
    | fail => simp [run, h]
    | halt out =>
      have hout : |out.value| ≤ 1 := by cases out <;> decide
      simpa [run, h] using hout.trans (h₁.trans h₂)
    | step c' => simpa [run, h] using (ih c').trans h₂
    | branch a b =>
      simpa only [run, h, pow_succ, mul_two] using
        (abs_add_le (run next n a) (run next n b)).trans (add_le_add (ih a) (ih b))

def pathSum (p : Program) (input : List Bool) (fuel : ℕ) : ℤ :=
  run p.next fuel (p.initial input)

theorem abs_pathSum_le (p : Program) (input : List Bool) (fuel : ℕ) :
    |pathSum p input fuel| ≤ (2 : ℤ) ^ fuel :=
  abs_run_le _ _ _

/-- The number of cells represented by the two lists and the current head. -/
def Tape.cells (t : Tape) : ℕ := t.left.length + 1 + t.right.length

private theorem Tape.cells_move_le (t : Tape) (d : Direction) :
    (t.move d).cells ≤ t.cells + 1 := by
  cases d <;> simp [Tape.move, Tape.cells] <;> omega

private theorem Tape.cells_writeMove_le (t : Tape) (sd : Symbol × Direction) :
    (t.writeMove sd).cells ≤ t.cells + 1 :=
  Tape.cells_move_le {t with head := sd.1} _

/-- The next configurations on all live branches of an instruction. -/
def Outcome.successors {C : Type*} : Outcome C → List C
  | .fail | .halt _ => []
  | .step c => [c]
  | .branch a b => [a, b]

private theorem advance_of_successor {p : Program} {cfg cfg' : Config}
    (h : cfg' ∈ (p.next cfg).successors) : ∃ t, cfg.advance t = some cfg' := by
  unfold Program.next at h
  dsimp only at h
  split at h
  · simp [Outcome.successors] at h
  · simp [Outcome.successors] at h
  · split at h
    · simp [Outcome.successors] at h
      subst cfg'
      exact ⟨_, by assumption⟩
    · simp [Outcome.successors] at h
  · split at h
    · simp [Outcome.successors] at h
      rcases h with rfl | rfl <;> exact ⟨_, by assumption⟩
    · simp [Outcome.successors] at h

/-- Reachability after exactly `elapsed` live transitions along some branch. -/
inductive Program.Reachable (p : Program) (input : List Bool) : ℕ → Config → Prop
  | initial : p.Reachable input 0 (p.initial input)
  | step {n c c'} : p.Reachable input n c → c' ∈ (p.next c).successors →
      p.Reachable input (n + 1) c'

/-- Every reachable work tape contains at most one newly visited cell per elapsed step,
and the same bound applies to the input tape beyond its initial window. -/
theorem Program.Reachable.tape_bounds {p : Program} {input : List Bool} {elapsed : ℕ} {c : Config}
    (h : p.Reachable input elapsed c) :
    c.work.length = p.workTapes ∧ c.inputTape.cells ≤ max 1 input.length + elapsed ∧
      ∀ tape ∈ c.work, tape.cells ≤ 1 + elapsed := by
  induction h with
  | initial =>
    simp only [Program.initial, Tape.cells, List.length_replicate, List.length_nil, Nat.zero_add,
      List.length_tail, List.length_map, Nat.add_zero, true_and]
    constructor
    · omega
    · intro tape ht
      rw [(List.mem_replicate.mp ht).2]
      rfl
  | @step n c c' _ hs ih =>
    obtain ⟨tr, htr⟩ := advance_of_successor hs
    unfold Config.advance at htr
    split at htr
    next hlen =>
      cases htr
      refine ⟨by simpa only [List.length_zipWith, hlen, min_self] using ih.1, ?_, ?_⟩
      · exact (Tape.cells_move_le ..).trans (Nat.succ_le_succ ih.2.1)
      · intro tape ht
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
        rw [List.getElem_zipWith]
        exact (Tape.cells_writeMove_le ..).trans (Nat.succ_le_succ
          (ih.2.2 _ (List.getElem_mem _)))
    next => contradiction

/-- Total number of explicitly stored input and work cells. -/
def Config.cells (c : Config) : ℕ := c.inputTape.cells + (c.work.map Tape.cells).sum

private theorem sum_cells_le (w : List Tape) (k : ℕ) (h : ∀ t ∈ w, t.cells ≤ k) :
    (w.map Tape.cells).sum ≤ w.length * k := by
  induction w with
  | nil => simp
  | cons t w ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h _ (by simp)) (ih (fun t ht ↦ h _ (by simp [ht])))).trans_eq
      (Nat.add_comm ..)

/-- The number of represented cells along any branch is linear in the clock for a fixed
program, with its dependence on both program arity and input length explicit. -/
theorem Program.Reachable.cells_le {p : Program} {input : List Bool} {elapsed : ℕ} {c : Config}
    (h : p.Reachable input elapsed c) :
    c.cells ≤ max 1 input.length + elapsed + p.workTapes * (1 + elapsed) := by
  obtain ⟨hk, hin, hw⟩ := h.tape_bounds
  simpa only [Config.cells, ← hk] using Nat.add_le_add hin (sum_cells_le _ _ hw)

end SignedMachine

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/MachinePadding.lean
section

/-!
# Fixed-length guesses for the signed witness

The deterministic verifier reads a guess only when a step requests a fresh bit. At a valid
halt it accepts the signed output only if all unread guesses are zero. Thus each computation
path has a unique padded guess string, even when different paths reach the same configuration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedMachine

variable {C : Type*}

/-- Execute the branch addressed by the guess string. Report zero on timeout, failure,
exhaustion of the guesses at a branch, or a nonzero unused suffix. -/
def paddedOutput (next : C → Outcome C) : ℕ → C → {g : ℕ} → (Fin g → Bool) → Output
  | 0, _, _, _ => .zero
  | fuel + 1, cfg, g, bits =>
    match next cfg with
    | .fail => .zero
    | .halt out => if bits = (fun _ ↦ false) then out else .zero
    | .step c => paddedOutput next fuel c bits
    | .branch a b =>
      match g, bits with
      | 0, _ => .zero
      | _ + 1, bs => paddedOutput next fuel (if bs 0 then b else a) (Fin.tail bs)

/-- Integer value of the deterministic verifier's signed output. -/
def paddedRun (next : C → Outcome C) (fuel : ℕ) (cfg : C) {g : ℕ} (bits : Fin g → Bool) : ℤ :=
  (paddedOutput next fuel cfg bits).value

private theorem sum_cons {g : ℕ} (f : (Fin (g + 1) → Bool) → ℤ) :
    ∑ bits, f bits =
      (∑ tail, f (Fin.cons false tail)) + ∑ tail, f (Fin.cons true tail) := by
  let e := Fin.consEquiv fun _ : Fin (g + 1) ↦ Bool
  rw [← e.sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- Summing over all fixed-length guesses recovers the signed path sum. Any guess length
at least the clock bound gives the same sum. -/
theorem sum_paddedRun (next : C → Outcome C) (fuel : ℕ) (cfg : C) {g : ℕ}
    (h : fuel ≤ g) : ∑ bits : Fin g → Bool, paddedRun next fuel cfg bits = run next fuel cfg := by
  induction fuel generalizing g cfg with
  | zero => simp [run, paddedRun, paddedOutput, Output.value]
  | succ fuel ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases e : next cfg with
      | fail => simp [run, paddedRun, paddedOutput, e, Output.value]
      | halt out =>
        have hz : Output.zero.value = 0 := rfl
        simp [run, paddedRun, paddedOutput, e, apply_ite Output.value, hz]
      | step c =>
        simpa [run, paddedRun, paddedOutput, e] using ih c (g := g + 1) (by omega)
      | branch a b =>
        rw [sum_cons]
        simpa [run, paddedRun, paddedOutput, e] using
          congrArg₂ (· + ·) (ih a (g := g) (by omega)) (ih b (g := g) (by omega))

/-- The signed count is the difference between two ordinary counts of padded guesses. -/
theorem run_eq_card_pos_sub_card_neg (next : C → Outcome C) (fuel : ℕ) (cfg : C)
    {g : ℕ} (h : fuel ≤ g) :
    run next fuel cfg =
      ((Finset.univ.filter fun bits : Fin g → Bool ↦ paddedOutput next fuel cfg bits = .pos).card : ℤ) -
      (Finset.univ.filter fun bits : Fin g → Bool ↦ paddedOutput next fuel cfg bits = .neg).card := by
  have score (o : Output) : o.value = (if o = .pos then 1 else 0) - (if o = .neg then 1 else 0) := by
    cases o <;> decide
  rw [← sum_paddedRun next fuel cfg h]
  simp_rw [paddedRun, score, Finset.sum_sub_distrib]
  simp

end SignedMachine

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/MachineLookup.lean
section

/-!
# Counting work-symbol tests in the machine interpreter

The rule search compares a rule's state and input symbol before inspecting any work
tape. The count records one test for each comparison of a work head with a symbol.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedMachine

/-- Compare the requested symbols with the work heads, stopping at the first mismatch. -/
def matchWork : List Symbol → List Tape → Bool × ℕ
  | [], [] => (true, 0)
  | [], _ :: _ | _ :: _, [] => (false, 0)
  | s :: ss, t :: ts =>
    if s == t.head then
      let rest := matchWork ss ts
      (rest.1, rest.2 + 1)
    else (false, 1)

theorem matchWork_spec (ss : List Symbol) (ts : List Tape) :
    (matchWork ss ts).1 = (ss == ts.map Tape.head) ∧ (matchWork ss ts).2 ≤ ts.length := by
  induction ss generalizing ts with
  | nil => cases ts <;> exact ⟨rfl, Nat.zero_le _⟩
  | cons s ss ih =>
    cases ts with
    | nil => trivial
    | cons t ts =>
      have ⟨h₁, h₂⟩ := ih ts
      change (matchWork (s :: ss) (t :: ts)).1 = ((s == t.head) && (ss == ts.map Tape.head)) ∧ _
      cases e : s == t.head <;> simp [matchWork, e, h₁, h₂]

/-- Find the first applicable rule, counting the work-symbol tests actually performed. -/
def scanRules (cfg : Config) : List Rule → Option Rule × ℕ
  | [] => (none, 0)
  | r :: rs =>
    if r.state == cfg.state && r.inputSymbol == cfg.inputTape.head then
      let tested := matchWork r.workSymbols cfg.work
      if tested.1 then (some r, tested.2)
      else
        let rest := scanRules cfg rs
        (rest.1, tested.2 + rest.2)
    else scanRules cfg rs

/-- The profiled search selects the rule used by `Program.next`. Even malformed rules
with too many requested symbols perform at most one comparison per actual tape. -/
theorem scanRules_spec (cfg : Config) (rs : List Rule) :
    (scanRules cfg rs).1 = rs.find? (fun r ↦ r.state == cfg.state &&
      r.inputSymbol == cfg.inputTape.head && r.workSymbols == cfg.work.map Tape.head) ∧
    (scanRules cfg rs).2 ≤ rs.length * cfg.work.length := by
  induction rs with
  | nil => simp [scanRules]
  | cons r rs ih =>
    obtain ⟨hf, hc⟩ := ih
    have ⟨hm, ht⟩ := matchWork_spec r.workSymbols cfg.work
    cases e : (r.state == cfg.state && r.inputSymbol == cfg.inputTape.head)
    · simp [scanRules, e, hf, Nat.succ_mul]
      omega
    · cases w : (matchWork r.workSymbols cfg.work).1 <;>
        simp [scanRules, e, ← hm, w, hf, Nat.succ_mul] <;> omega

end SignedMachine

end SpectralBooks
end LinearAlgebra
end OAI

end

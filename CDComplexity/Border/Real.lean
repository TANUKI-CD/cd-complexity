import CDComplexity.Border.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix

/-!
# Euclidean border rank and rational approximations

In finite tensor coordinates the product topology is the usual Euclidean
topology. A polynomial approximation over the rationals gives an explicit
sequence of tensors with rational decompositions of the same length.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki Filter Topology
variable {m n k r s : ℕ}

def RealLE (T : Tensor m n k ℝ) (r : ℕ) : Prop :=
  T ∈ closure {U | tensorRank (U : Tensor m n k ℝ) ≤ r}

def realBorderRank (T : Tensor m n k ℝ) := sInf {r | RealLE T r}

theorem RealLE.mono {T : Tensor m n k ℝ} (h : RealLE T r) (hrs : r ≤ s) : RealLE T s :=
  closure_mono (fun _ (hu : tensorRank _ ≤ r) => hu.trans hrs) h

theorem realBorderRank_le_iff {T : Tensor m n k ℝ} : realBorderRank T ≤ r ↔ RealLE T r := by
  have h : {s | RealLE T s}.Nonempty :=
    ⟨tensorRank T, subset_closure (show tensorRank T ≤ tensorRank T from le_rfl)⟩
  exact ⟨fun e => RealLE.mono (Nat.sInf_mem h) e, fun t => Nat.sInf_le t⟩

def rationalCast (T : Tensor m n k ℚ) : Tensor m n k ℝ :=
  fun i j o => algebraMap ℚ ℝ (T i j o)

/-- The factors in every approximating decomposition have rational coefficients. -/
def RationalApprox (T : Tensor m n k ℝ) (r : ℕ) : Prop :=
  ∃ U : ℕ → Tensor m n k ℚ, (∀ j, tensorRank (U j) ≤ r) ∧
    Tendsto (fun j => rationalCast (U j)) atTop (𝓝 T)

theorem RationalApprox.real {T : Tensor m n k ℝ} (h : RationalApprox T r) :
    realBorderRank T ≤ r := by
  obtain ⟨U,hU,ht⟩ := h
  apply realBorderRank_le_iff.mpr
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun j => (tensorRank_map_le (algebraMap ℚ ℝ) (U j)).trans (hU j)

private theorem eval_rank {d : ℕ} {Q : Tensor m n k (Polynomial ℚ)}
    (h : HasDecomposition (fun i j o => Polynomial.X ^ d * Q i j o) r)
    (t : ℚ) (ht : t ≠ 0) : tensorRank (fun i j o => (Q i j o).eval t) ≤ r := by
  obtain ⟨D⟩ := h
  let E := (D.map (Polynomial.evalRingHom t)).smul (t^d)⁻¹
  have he : (t^d)⁻¹ • (fun i j o => Polynomial.evalRingHom t (Polynomial.X ^ d * Q i j o)) =
      (fun i j o => (Q i j o).eval t) := by
    funext i j o
    simp [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d ht)]
  rw [← he]
  exact tensorRank_le E

theorem FormalLE.rational {T : Tensor m n k ℚ} (h : FormalLE T r) :
    RationalApprox (rationalCast T) r := by
  obtain ⟨d,Q,hQ,hD⟩ := h.polynomial
  let t (s : ℕ) : ℚ := 1 / ((s:ℚ) + 1)
  refine ⟨fun s i j o => (Q i j o).eval (t s),
    fun s => eval_rank hD (t s) (by unfold t; positivity), ?_⟩
  let φ := algebraMap ℚ ℝ
  have ht : Tendsto (fun s => φ (t s)) atTop (𝓝 0) := by
    simpa [φ, t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun o => ?_
  have hc := ((Q i j o).map φ).continuous.continuousAt.tendsto.comp ht
  have he : ((Q i j o).map φ).eval 0 = φ (T i j o) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    exact congrArg φ (congrFun (congrFun (congrFun hQ i) j) o)
  simpa only [Function.comp_def, Polynomial.eval_map_apply, he, rationalCast] using! hc

theorem OutputMinor.real {T : Tensor m n k ℝ} (h : OutputMinor T) : k ≤ realBorderRank T := by
  obtain ⟨x,y,h⟩ := h
  let Φ := OpenTanuki.NaturalFlattening.flatThird (m := m) (n := n) (k := k)
  let M (U : Tensor m n k ℝ) := (Φ.toFun U).submatrix id (fun i => (x i,y i))
  have hm : Continuous M := by
    apply continuous_matrix
    intro i j
    change Continuous (fun U : Tensor m n k ℝ => U (x j) (y j) i)
    fun_prop
  have he : M T = 1 := by ext i j; rw [Matrix.one_apply]; exact h i j
  by_contra! hlt
  have hclosed : IsClosed {U | (M U).det = 0} := isClosed_eq hm.matrix_det continuous_const
  have hz : {U | tensorRank U ≤ realBorderRank T} ⊆ {U | (M U).det = 0} := by
    intro U hu
    change tensorRank U ≤ realBorderRank T at hu
    change (M U).det = 0
    by_contra hne
    have hb := Φ.le_borderRank_of_det_ne_zero U id (fun i => (x i,y i)) hne
    rw [one_mul] at hb
    exact hlt.not_ge (hb.trans ((borderRank_le_tensorRank U).trans hu))
  have ht : RealLE T (realBorderRank T) := realBorderRank_le_iff.mp le_rfl
  have hdet : (M T).det = 0 := closure_minimal hz hclosed ht
  rw [he, Matrix.det_one] at hdet
  exact one_ne_zero hdet

end CDComplexity

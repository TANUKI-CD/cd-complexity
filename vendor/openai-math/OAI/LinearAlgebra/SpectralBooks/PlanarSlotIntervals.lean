-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Lattice
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith
import OAI.LinearAlgebra.SpectralBooks.SquaredDistance
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import OAI.LinearAlgebra.SpectralBooks.GroupedSlices
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Lex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find

-- OAI/LinearAlgebra/SpectralBooks/Elongated.lean
section

/-! The exact threshold of the radical test for weights `(1,1,t)` (Section 6). -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

private theorem elongated_test_iff (t L : ℝ) :
    RadicalTest (loads 1 1 t) L ↔
      2 ≤ L ∧ 1 + t ≤ L ∧ L ≤ Real.sqrt (L ^ 2 - 2 ^ 2) +
        2 * Real.sqrt (L ^ 2 - (1 + t) ^ 2) := by
  norm_num [RadicalTest, loads, Fin.forall_fin_succ, Fin.sum_univ_succ, add_comm t 1]
  constructor
  · rintro ⟨⟨hs, h₂, _⟩, h⟩
    exact ⟨h₂, hs, by linarith⟩
  · rintro ⟨h₂, hs, h⟩
    exact ⟨⟨hs, h₂, hs⟩, by linarith⟩

/-- The radical test at exponent two cuts off at exactly `√3 - 1`. -/
theorem radicalTest_loads_two_iff {t : ℝ} (ht : 0 ≤ t) :
    RadicalTest (loads 1 1 t) 2 ↔ t ≤ Real.sqrt 3 - 1 := by
  rw [elongated_test_iff]
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hsNonneg := Real.sqrt_nonneg 3
  norm_num
  constructor
  · rintro ⟨hle, h⟩
    have hrad := Real.sq_sqrt (show 0 ≤ 4 - (1 + t) ^ 2 by nlinarith)
    nlinarith [Real.sqrt_nonneg (4 - (1 + t) ^ 2)]
  · intro h
    have hslt : Real.sqrt 3 ≤ 2 := by nlinarith
    have hsq : (1 + t) ^ 2 ≤ 3 := by
      nlinarith [sq_le_sq' (show -Real.sqrt 3 ≤ 1 + t by linarith)
        (show 1 + t ≤ Real.sqrt 3 by linarith)]
    have hrad := Real.sq_sqrt (show 0 ≤ 4 - (1 + t) ^ 2 by linarith)
    exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg (4 - (1 + t) ^ 2)]⟩

private theorem normalized_summand_strict {m L K : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hLK : L < K) :
    Real.sqrt (L ^ 2 - m ^ 2) / L < Real.sqrt (K ^ 2 - m ^ 2) / K := by
  have hL := hm.trans_le hmL
  have hK := hL.trans hLK
  have normalize (x : ℝ) (hx : 0 < x) :
      Real.sqrt (x ^ 2 - m ^ 2) / x = Real.sqrt (1 - (m / x) ^ 2) := by
    rw [show 1 - (m / x) ^ 2 = (x ^ 2 - m ^ 2) / x ^ 2 by field_simp]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hx.le]
  rw [normalize L hL, normalize K hK]
  have hratio : m / K < m / L := div_lt_div_of_pos_left hm hL hLK
  have hmax : m / L ≤ 1 := (div_le_one hL).2 hmL
  have hnonneg : 0 ≤ m / K := by positivity
  apply Real.sqrt_lt_sqrt
  · nlinarith [sq_le_sq' (show -(1 : ℝ) ≤ m / L by linarith) hmax]
  · nlinarith [sq_lt_sq' (show -(m / L) < m / K by linarith) hratio]

/-- At and above `√3 - 1`, the closed-form expression in (6.2) is the least
real number admitted by the radical test. -/
theorem isLeast_radicalTest_elongated {t : ℝ} (ht : Real.sqrt 3 - 1 ≤ t) :
    IsLeast {L : ℝ | RadicalTest (loads 1 1 t) L}
      (t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1)) := by
  let s := 1 + t
  let u := Real.sqrt (s ^ 2 - 2)
  have hsq3 := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hroot : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs : Real.sqrt 3 ≤ s := by dsimp [s]; linarith
  have hs₀ : 0 < s := (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).trans_le hs
  have hs3 : 3 ≤ s ^ 2 := by nlinarith [sq_le_sq' (show -s ≤ Real.sqrt 3 by linarith) hs]
  have hu₂ : u ^ 2 = s ^ 2 - 2 := Real.sq_sqrt (by linarith)
  have hu : 1 ≤ u := by
    nlinarith only [hu₂, hs3, show 0 ≤ u from Real.sqrt_nonneg _]
  have hu₀ : 0 < u := by linarith
  have huv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu₀.ne'
  have hv₀ : 0 < u⁻¹ := inv_pos.mpr hu₀
  have hv : u⁻¹ ≤ u := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hv₀.le]
  let K := u + u⁻¹
  have hformula : t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1) = K := by
    rw [show t ^ 2 + 2 * t - 1 = s ^ 2 - 2 by dsimp [s]; ring]
    change t * (t + 2) / u = u + u⁻¹
    apply (div_eq_iff hu₀.ne').mpr
    dsimp [s] at hu₂
    nlinarith only [hu₂, huv]
  rw [hformula]
  have hK₀ : 0 < K := add_pos hu₀ hv₀
  have hK₂ : K ^ 2 - 2 ^ 2 = (u - u⁻¹) ^ 2 := by dsimp [K]; nlinarith only [huv]
  have hKs : K ^ 2 - s ^ 2 = (u⁻¹) ^ 2 := by dsimp [K]; nlinarith only [hu₂, huv]
  have hKtwo : 2 ≤ K := le_of_sq_le_sq (by linarith only [hK₂, sq_nonneg (u - u⁻¹)]) hK₀.le
  have hsK : s ≤ K := le_of_sq_le_sq (by linarith only [hKs, sq_nonneg (u⁻¹)]) hK₀.le
  have h₁ : Real.sqrt (K ^ 2 - 2 ^ 2) = u - u⁻¹ := by
    rw [hK₂, Real.sqrt_sq (sub_nonneg.mpr hv)]
  have h₂ : Real.sqrt (K ^ 2 - s ^ 2) = u⁻¹ := by
    rw [hKs, Real.sqrt_sq hv₀.le]
  have heq : K = Real.sqrt (K ^ 2 - 2 ^ 2) + 2 * Real.sqrt (K ^ 2 - s ^ 2) := by
    rw [h₁, h₂]
    dsimp [K]
    ring
  constructor
  · exact (elongated_test_iff ..).2 ⟨hKtwo, hsK, heq.le⟩
  · intro L hL
    obtain ⟨hLtwo, hsL, hsum⟩ := (elongated_test_iff ..).1 hL
    change L ≤ Real.sqrt (L ^ 2 - 2 ^ 2) + 2 * Real.sqrt (L ^ 2 - s ^ 2) at hsum
    by_contra! hLK
    have hL₀ : 0 < L := by linarith
    have hl := (le_div_iff₀ hL₀).2 (show 1 * L ≤ _ by simpa using hsum)
    have hk := (div_eq_iff hK₀.ne').2 (show _ = 1 * K by simpa using heq.symm)
    rw [add_div, mul_div_assoc] at hl hk
    linarith [normalized_summand_strict (by norm_num : (0 : ℝ) < 2) hLtwo hLK,
      normalized_summand_strict hs₀ hsL hLK]

/-- The complete solution of the radical inequality at elongated weights. -/
theorem radicalTest_elongated_iff {t L : ℝ} (ht : 0 ≤ t) :
    RadicalTest (loads 1 1 t) L ↔
      (if t ≤ Real.sqrt 3 - 1 then 2 else t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1)) ≤ L := by
  have hm : ∀ i, 0 ≤ loads 1 1 t i := by
    intro i
    fin_cases i <;> simp [loads] <;> linarith
  split_ifs with hc
  · exact ⟨fun h => ((elongated_test_iff ..).1 h).1,
      fun h => ((radicalTest_loads_two_iff ht).2 hc).mono hm h⟩
  · have hmin := isLeast_radicalTest_elongated (le_of_lt (lt_of_not_ge hc))
    exact ⟨fun h => hmin.2 h, fun h => hmin.1.mono hm h⟩

/-- With an aspect at least one, the threshold strictly exceeds the largest flattening. -/
theorem flattening_lt_elongated_threshold {t : ℝ} (ht : 1 ≤ t) :
    1 + t < t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1) := by
  have harg : 0 < t ^ 2 + 2 * t - 1 := by nlinarith [sq_nonneg t]
  apply (lt_div_iff₀ (Real.sqrt_pos.2 harg)).2
  have hs := Real.sq_sqrt harg.le
  have hsq : ((1 + t) * Real.sqrt (t ^ 2 + 2 * t - 1)) ^ 2 < (t * (t + 2)) ^ 2 := by
    rw [mul_pow, hs]
    ring_nf
    linarith
  nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t + 2 by linarith),
    mul_nonneg (show 0 ≤ 1 + t by linarith) (Real.sqrt_nonneg (t ^ 2 + 2 * t - 1))]

/-- The dual exponent attached to the arithmetic exponent at weights `(1,1,t)`. -/
def dualExponent (ω : ℝ → ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧ ω t = 2}

/-- The rectangular radical test implies the upper bound for the dual exponent. -/
theorem dualExponent_le_of_radicalTest {ω : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, RadicalTest (loads 1 1 t) (ω t)) :
    dualExponent ω ≤ Real.sqrt 3 - 1 := by
  unfold dualExponent
  rcases Set.eq_empty_or_nonempty {t : ℝ | t ∈ Set.Icc 0 1 ∧ ω t = 2} with hEmpty | hNonempty
  · rw [hEmpty, Real.sSup_empty]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), Real.sqrt_nonneg 3]
  · apply csSup_le hNonempty
    rintro t ⟨ht, hω⟩
    exact (radicalTest_loads_two_iff ht.1).1 (hω ▸ h t ht)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CrossingTensor.lean
section

/-!
# The crossing tensor on the signed coordinate axes

A coordinate at either end of a diameter is an `m`-bit string. The tensor
`C_{D,m}` tests equality on each of the `D` diameters independently. Its
single coordinate at the center represents the trivial leg.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators

abbrev BitString (m : ℕ) := Fin m → Bool

abbrev AxisStrings (D m : ℕ) := Fin D → BitString m

/-- The entry of one equality wire on its endpoint labels. -/
def equalityEntry (k : Type*) [Zero k] [One k] {m : ℕ} (x y : BitString m) : k :=
  if x = y then 1 else 0

/-- The manuscript's tensor `C_{D,m}` in terminal coordinates. -/
def crossingEntry (k : Type*) [CommSemiring k] {D m : ℕ} (_center : Unit)
    (minus plus : AxisStrings D m) : k :=
  ∏ i, equalityEntry k (minus i) (plus i)

theorem crossingEntry_eq_indicator (k : Type*) [CommSemiring k] {D m : ℕ}
    (c : Unit) (minus plus : AxisStrings D m) :
    crossingEntry k c minus plus = if minus = plus then 1 else 0 := by
  simp only [crossingEntry, equalityEntry, Fintype.prod_boole]
  by_cases h : minus = plus
  · simp [h]
  · simp [h, show ¬ ∀ i, minus i = plus i from fun H ↦ h (funext H)]

/-- Each internal wire label is summed once. Both endpoint tables on that
diameter identify this common label with the respective terminal string. -/
def directContraction (k : Type*) [CommSemiring k] {D m : ℕ} (_center : Unit)
    (minus plus : AxisStrings D m) : k :=
  ∑ wire : AxisStrings D m,
    ∏ i, equalityEntry k (minus i) (wire i) * equalityEntry k (wire i) (plus i)

theorem directContraction_eq_crossingEntry (k : Type*) [CommSemiring k] {D m : ℕ}
    (c : Unit) (minus plus : AxisStrings D m) :
    directContraction k c minus plus = crossingEntry k c minus plus := by
  unfold directContraction
  simp_rw [Finset.prod_mul_distrib]
  change (∑ wire, crossingEntry k c minus wire * crossingEntry k c wire plus) = _
  simp_rw [crossingEntry_eq_indicator, ite_mul, one_mul, zero_mul]
  simp

/-- Split each width-`mj` terminal into the strings carried by the `j`
copies of a width-`m` crossing, with a fixed order on the bit coordinates. -/
def stringBlock {D m j : ℕ} (x : AxisStrings D (m * j)) (a : Fin j) : AxisStrings D m :=
  fun i t ↦ x i (finProdFinEquiv (t, a))

/-- Under the bit-coordinate identification, `C_{D,mj} = C_{D,m}^{⊗j}`. -/
theorem crossingEntry_tensorPower (k : Type*) [CommSemiring k] {D m j : ℕ} (c : Unit)
    (minus plus : AxisStrings D (m * j)) :
    crossingEntry k c minus plus =
      ∏ a : Fin j, crossingEntry k c (stringBlock minus a) (stringBlock plus a) := by
  have h : (∀ a : Fin j, stringBlock minus a = stringBlock plus a) ↔ minus = plus := by
    constructor
    · intro hb
      funext i u
      obtain ⟨⟨t, a⟩, rfl⟩ := finProdFinEquiv.surjective u
      exact congrFun (congrFun (hb a) i) t
    · rintro rfl a
      rfl
  simp_rw [crossingEntry_eq_indicator]
  rw [Fintype.prod_boole]
  by_cases he : minus = plus
  · simp [he]
  · simp [he, h]

/-- The widths times the Euclidean lengths of the `D` direct wires, summed
with the actual marked points as their endpoints. -/
noncomputable def directWireCost (D m : ℕ) : ℝ :=
  ∑ i : Fin D, (m : ℝ) * dist (EuclideanSpace.single i (-1 : ℝ)) (EuclideanSpace.single i 1)

theorem directWireCost_eq (D m : ℕ) : directWireCost D m = 2 * D * m := by
  simp [directWireCost, Real.dist_eq]
  ring

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/AxisSites.lean
section

/-! # The center, signed unit vectors, and unordered pairs of sites in the crossing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

noncomputable section

/-- The center and the signed coordinate axes. -/
abbrev AxisSite (D : ℕ) := Option (Fin D × Bool)

/-- The placements of the marked sites in the unit ball. -/
def axisPoint {D : ℕ} : AxisSite D → EuclideanSpace ℝ (Fin D)
  | none => 0
  | some (i, b) => EuclideanSpace.single i (if b then 1 else -1)

theorem axisPoint_in_ball {D : ℕ} (i : AxisSite D) :
    axisPoint i ∈ Metric.closedBall 0 1 := by
  rcases i with _ | ⟨i, b⟩
  · simp [axisPoint]
  · cases b <;> simp [axisPoint, Metric.mem_closedBall]

theorem axisPoint_injective (D : ℕ) : Function.Injective (axisPoint (D := D)) := by
  intro p q h
  rcases p with _ | ⟨i, a⟩ <;> rcases q with _ | ⟨j, b⟩
  · rfl
  · have hnorm := congrArg norm h
    cases b <;> norm_num [axisPoint] at hnorm
  · have hnorm := congrArg norm h
    cases a <;> norm_num [axisPoint] at hnorm
  · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin D) => v i) h
    by_cases hij : i = j
    · subst j
      cases a <;> cases b <;> first | rfl | norm_num [axisPoint, EuclideanSpace.single, PiLp.single_apply] at hi
    · cases a <;> cases b <;> norm_num [axisPoint, EuclideanSpace.single, PiLp.single_apply, hij] at hi

/-- The unordered pairs of distinct sites in the proof of the alternative. -/
abbrev AxisPair (D : ℕ) := {e : Sym2 (AxisSite D) // ¬e.IsDiag}

theorem card_axisPair (D : ℕ) : Fintype.card (AxisPair D) = (2 * D + 1).choose 2 := by
  rw [Sym2.card_subtype_not_diag]
  simp [AxisSite, mul_comm]

theorem endpoints_ne {D : ℕ} (e : AxisPair D) : e.val.out.1 ≠ e.val.out.2 := by
  intro h
  apply e.prop
  have he : Sym2.mk e.val.out.1 e.val.out.2 = e.val := by
    rw [Sym2.mk, Prod.mk.eta, e.val.out_eq]
  rw [← he, Sym2.mk_isDiag_iff]
  exact h

def axisLength {D : ℕ} (e : AxisPair D) : ℝ :=
  dist (axisPoint e.val.out.1) (axisPoint e.val.out.2)

theorem axisLength_pos {D : ℕ} (e : AxisPair D) : 0 < axisLength e :=
  dist_pos.mpr fun h => endpoints_ne e (axisPoint_injective D h)

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpineNet.lean
section

/-!
# Approximation of the support of the spine ball

Finite subsets of the closed unit ball containing its center approximate its
support function pointwise. This is the geometric limit in the proof of
Theorem `thm:student`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Metric Set
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function of a finite spine configuration together with its center. -/
noncomputable def spineSupport (B : Finset E) (g : E) : ℝ := by
  classical
  exact (insert 0 B).sup' (Finset.insert_nonempty _ _) (fun x => ⟪g, x⟫_ℝ)

theorem spineSupport_nonneg (B : Finset E) (g : E) : 0 ≤ spineSupport B g := by
  classical
  simpa only [spineSupport, inner_zero_right] using
    (Finset.le_sup' (fun x => ⟪g, x⟫_ℝ) (Finset.mem_insert_self 0 B))

theorem inner_le_spineSupport {B : Finset E} {x : E} (hx : x ∈ B) (g : E) :
    ⟪g, x⟫_ℝ ≤ spineSupport B g := by
  classical
  exact Finset.le_sup' _ (Finset.mem_insert_of_mem hx)

theorem spineSupport_le_norm {B : Finset E} (hB : ∀ x ∈ B, ‖x‖ ≤ 1) (g : E) :
    spineSupport B g ≤ ‖g‖ := by
  classical
  apply Finset.sup'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · simp
  · exact (real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left (hB _ hx) (norm_nonneg g))

theorem continuous_spineSupport (B : Finset E) : Continuous (spineSupport B) := by
  classical
  exact Continuous.finset_sup'_apply (Finset.insert_nonempty _ _)
    (fun x _ => continuous_id.inner (continuous_const (y := x)))

/-- An internal finite net for the closed unit ball, including the origin. -/
theorem exists_spine_net (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset E, 0 ∈ B ∧ (∀ x ∈ B, ‖x‖ ≤ 1) ∧
      ∀ y : E, ‖y‖ ≤ 1 → ∃ x ∈ B, ‖y - x‖ < ε := by
  classical
  obtain ⟨s, hs, hfin, hcover⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls hε
  refine ⟨insert 0 hfin.toFinset, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simpa using hs (hfin.mem_toFinset.mp hx)
  · intro y hy
    have hmem := hcover (show y ∈ closedBall 0 1 by simpa using hy)
    obtain ⟨x, hx, hxy⟩ := by simpa only [mem_iUnion, exists_prop] using hmem
    exact ⟨x, Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hx), by
      simpa only [mem_ball, dist_eq_norm] using hxy⟩

/-- The support error of a finite net is at most its mesh times the norm of
the test vector. -/
theorem norm_sub_mesh_le_spineSupport {B : Finset E} {ε : ℝ}
    (hnet : ∀ y : E, ‖y‖ ≤ 1 → ∃ x ∈ B, ‖y - x‖ < ε) (g : E) :
    ‖g‖ - ‖g‖ * ε ≤ spineSupport B g := by
  by_cases hg : g = 0
  · simpa [hg] using spineSupport_nonneg B (0 : E)
  have hunit := NormedSpace.norm_normalize hg
  obtain ⟨x, hx, hdist⟩ := hnet _ hunit.le
  have hinner : ⟪g, NormedSpace.normalize g⟫_ℝ = ‖g‖ := by
    rw [NormedSpace.normalize, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hg)]
  have hCS := (real_inner_le_norm g (NormedSpace.normalize g - x)).trans
    (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg g))
  rw [inner_sub_right, hinner] at hCS
  exact (sub_le_comm.mp hCS).trans (inner_le_spineSupport hx g)

/-- The finite configurations in the proof of the spine-ball inequality. -/
theorem exists_spineSupport_net (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ B : ℕ → Finset E, (∀ n, 0 ∈ B n) ∧ (∀ n x, x ∈ B n → ‖x‖ ≤ 1) ∧
      ∀ g, Tendsto (fun n => spineSupport (B n) g) atTop (𝓝 ‖g‖) := by
  choose B hzero hB hnet using fun n : ℕ =>
    exists_spine_net E (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨B, hzero, hB, fun g => ?_⟩
  have ht : Tendsto (fun n : ℕ => ‖g‖ - ‖g‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 ‖g‖) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := ‖g‖)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => norm_sub_mesh_le_spineSupport (hnet n) g) (fun n => spineSupport_le_norm (hB n) g)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpineBall.lean
section

/-!
# The Gaussian cost of adjoining tips to the spine ball

The proof of the Student bound conditions on an increasing resolution of the unit
ball in the spine. A tip of height `a` changes the support in the direction
`(g,z)` from `s(g)` to `max (s(g)) (a*z)`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

section Convergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ι : Type*} [Fintype ι]

/-- Dominated convergence in the spine-ball inequality. The finite supports
are nonnegative since their sets contain the origin, and bounded by the
support of the whole ball. -/
theorem tendsto_spineConditioning_integral (s : ℕ → Ω → ℝ) (H : Ω → ℝ) (tip : ι → Ω → ℝ)
    (hs : ∀ n, AEStronglyMeasurable (s n) μ) (hH : Integrable H μ)
    (htip : ∀ i, Integrable (tip i) μ)
    (hs0 : ∀ n x, 0 ≤ s n x) (hsH : ∀ n x, s n x ≤ H x)
    (hlim : ∀ x, Tendsto (fun n ↦ s n x) atTop (𝓝 (H x))) :
    Tendsto (fun n ↦ (∫ x, s n x ∂μ) +
        ∑ i, ∫ x, max (tip i x - s n x) 0 ∂μ) atTop
      (𝓝 ((∫ x, H x ∂μ) + ∑ i, ∫ x, max (tip i x - H x) 0 ∂μ)) := by
  apply Tendsto.add
  · apply tendsto_integral_of_dominated_convergence H hs hH
    · exact fun n ↦ ae_of_all μ fun x ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hs0 n x)] using hsH n x
    · exact ae_of_all μ hlim
  · apply tendsto_finsetSum
    intro i _
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖tip i x‖)
    · exact fun n ↦ ((htip i).aestronglyMeasurable.sub (hs n)).sup aestronglyMeasurable_const
    · exact (htip i).norm
    · refine fun n ↦ ae_of_all μ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le ((sub_le_self _ (hs0 n x)).trans (le_abs_self _)) (abs_nonneg _)
    · exact ae_of_all μ fun x ↦ (tendsto_const_nhds.sub (hlim x)).max tendsto_const_nhds

/-- Adjoining one point changes the integral of the support by the expected
positive part of the difference. -/
theorem integral_max_sub_integral {s b : Ω → ℝ} (hs : Integrable s μ) (hb : Integrable b μ) :
    (∫ x, max (s x) (b x) ∂μ) - (∫ x, s x ∂μ) = ∫ x, max (b x - s x) 0 ∂μ := by
  have hm : Integrable (fun x ↦ max (s x) (b x)) μ := hs.sup hb
  rw [← integral_sub hm hs]
  apply integral_congr_ae
  exact ae_of_all μ fun x ↦ by
    change max (s x) (b x) - s x = max (b x - s x) 0
    by_cases h : s x ≤ b x
    · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    · rw [max_eq_left (le_of_not_ge h), sub_self, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

end Convergence

section SpineBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X ι : Type*} [DecidableEq X] [Fintype ι]

/-- The independent Gaussian spine and page-normal coordinates, respectively. -/
noncomputable abbrev spineGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] :=
  (stdGaussian E).prod (gaussianReal 0 1)

/-- The expression in parentheses on the right side of equation `eq:spine-ball`. -/
noncomputable def spineBallExpectation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (a : ι → ℝ) : ℝ :=
  (∫ w : E × ℝ, ‖w.1‖ ∂spineGaussian E) +
  ∑ i, ∫ w : E × ℝ, max (a i * w.2 - ‖w.1‖) 0 ∂spineGaussian E

/-- Equation `eq:spine-ball`, obtained from intersecting submodularity
and the two instances of the finite-set flat diagonal law on each page. -/
theorem diagonal_le_spineBall (δ : Finset X → ℝ) (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) (spine : E → X) (tip : ι → X) (a : ι → ℝ)
    (hbase : ∀ B : Finset E, 0 ∈ B → (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (B.image spine) = Real.sqrt (2 * Real.pi) *
        ∫ w : E × ℝ, spineSupport B w.1 ∂spineGaussian E)
    (hpage : ∀ (i : ι) (B : Finset E), 0 ∈ B → (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (insert (tip i) (B.image spine)) = Real.sqrt (2 * Real.pi) *
        ∫ w : E × ℝ, max (spineSupport B w.1) (a i * w.2) ∂spineGaussian E) :
    δ (Finset.univ.image tip) ≤ Real.sqrt (2 * Real.pi) * spineBallExpectation E a := by
  obtain ⟨B, hzero, hball, hnet⟩ := exists_spineSupport_net E
  let s (n : ℕ) (w : E × ℝ) := spineSupport (B n) w.1
  have hs (n : ℕ) : AEStronglyMeasurable (s n) (spineGaussian E) :=
    ((continuous_spineSupport (B n)).comp continuous_fst).aestronglyMeasurable
  have hn : Integrable (fun w : E × ℝ ↦ ‖w.1‖) (spineGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm.comp_fst _
  have hz (i : ι) : Integrable (fun w : E × ℝ ↦ a i * w.2) (spineGaussian E) :=
    ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).comp_snd _).const_mul (a i)
  have hs0 n (w : E × ℝ) : 0 ≤ s n w := spineSupport_nonneg (B n) w.1
  have hsN n (w : E × ℝ) : s n w ≤ ‖w.1‖ := spineSupport_le_norm (hball n) w.1
  have hsi (n : ℕ) : Integrable (s n) (spineGaussian E) := by
    refine hn.mono' (hs n) (ae_of_all _ fun w ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hs0 n w)] using hsN n w
  have hlim := tendsto_spineConditioning_integral s (fun w ↦ ‖w.1‖)
    (fun i w ↦ a i * w.2) hs hn hz hs0 hsN (fun w ↦ hnet w.1)
  unfold spineBallExpectation
  apply ge_of_tendsto' (tendsto_const_nhds.mul hlim)
  intro n
  calc
    δ (Finset.univ.image tip)
      ≤ δ ((B n).image spine) +
          ∑ i, (δ (insert (tip i) ((B n).image spine)) - δ ((B n).image spine)) :=
        conditioning_image_le hmono hsub (Finset.Nonempty.image ⟨0, hzero n⟩ _) Finset.univ tip
    _ = _ := by
      simp_rw [hpage _ _ (hzero n) (hball n), hbase _ (hzero n) (hball n), ← mul_sub]
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact integral_max_sub_integral (hsi n) (hz i)

omit [BorelSpace E] in
/-- Price comparison for the book tips after substituting the spine-ball
estimate for the diagonal. The premise is the normalized spectral price
bound, multiplied through by the diagonal price. -/
theorem tipPrice_le_spineBall {m a : ι → ℝ} {L D : ℝ} (hL : 0 ≤ L)
    (hprice : ∑ i, a i * m i ≤ L * D)
    (hball : D ≤ Real.sqrt (2 * Real.pi) * spineBallExpectation E a) :
    ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * spineBallExpectation E a := by
  simpa only [mul_assoc] using hprice.trans (mul_le_mul_of_nonneg_left hball hL)

end SpineBall

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpineGaussian.lean
section

/-!
# The standard Gaussian on a page of the book

The component on the spine and the normal coordinate are independent,
with the standard Gaussian laws on their respective spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory WithLp

section

/-- Appending an independent real standard normal to a standard Gaussian
on the spine gives the standard Gaussian on a page. -/
theorem stdGaussian_prod_gaussianReal_map (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ((stdGaussian E).prod (gaussianReal 0 1)).map (toLp 2) = stdGaussian (WithLp 2 (E × ℝ)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  simp only [← Complex.ofReal_pow, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]
  ring

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpinePageWidth.lean
section

/-!
# Finite spine and page widths

The restriction of a Gaussian direction to the spine is its first coordinate.
A tip at height `a` contributes `a * z` to the maximum defining the support,
where `z` is the independent normal coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support of points embedded horizontally in the Euclidean page. -/
theorem support_spine_base {B : Finset E} (h0 : 0 ∈ B) (u : Book.Lift E) :
    support (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _) u =
      spineSupport B u.ofLp.1 := by
  simp only [support, Finset.sup'_image, spineSupport, Finset.insert_eq_of_mem h0,
    Function.comp_apply, Book.horizontal, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    inner_zero_right, add_zero]
  congr 1
  funext x
  simp [Book.horizontal]

/-- The support after adjoining a page-normal tip to the finite spine. -/
theorem support_spine_tip {B : Finset E} (h0 : 0 ∈ B) (a : ℝ) (u : Book.Lift E) :
    support (insert (WithLp.toLp 2 (0, a)) (B.image Book.horizontal)) (Finset.insert_nonempty _ _) u =
      max (spineSupport B u.ofLp.1) (a * u.ofLp.2) := by
  calc
    _ = max ⟪u, WithLp.toLp 2 (0, a)⟫
        (support (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _) u) :=
      Finset.sup'_insert (Finset.Nonempty.image ⟨0, h0⟩ Book.horizontal) _
    _ = _ := by rw [support_spine_base h0, max_comm]; simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem meanWidth_page_integral
    (S : Finset (Book.Lift E)) (hS : S.Nonempty) :
    meanWidth S hS = Real.sqrt (2 * Real.pi) *
      ∫ w : E × ℝ, support S hS (WithLp.toLp 2 w) ∂spineGaussian E := by
  unfold meanWidth
  rw [← stdGaussian_prod_gaussianReal_map E]
  exact congrArg _ (integral_map_equiv (MeasurableEquiv.toLp 2 (E × ℝ)) (support S hS))


/-- Gaussian mean width of the finite spine alone, in the page coordinates. -/
theorem meanWidth_spine_base {B : Finset E} (h0 : 0 ∈ B) :
    meanWidth (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _) =
      Real.sqrt (2 * Real.pi) * ∫ w : E × ℝ, spineSupport B w.1 ∂spineGaussian E := by
  rw [meanWidth_page_integral]
  simp only [support_spine_base h0]

/-- Gaussian mean width of the finite spine together with the tip of height `a`. -/
theorem meanWidth_spine_tip {B : Finset E} (h0 : 0 ∈ B) (a : ℝ) :
    meanWidth (insert (WithLp.toLp 2 (0, a)) (B.image Book.horizontal)) (Finset.insert_nonempty _ _) =
      Real.sqrt (2 * Real.pi) * ∫ w : E × ℝ, max (spineSupport B w.1) (a * w.2)
        ∂spineGaussian E := by
  rw [meanWidth_page_integral]
  simp only [support_spine_tip h0]

/-- The spine-ball bound assuming the finite diagonal law on each of the individual pages. -/
theorem diagonal_le_spineBall_of_meanWidth {X ι : Type*} [DecidableEq X] [Fintype ι]
    (δ : Finset X → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    (spine : E → X) (tip : ι → X) (a : ι → ℝ)
    (hbase : ∀ (B : Finset E) (h0 : 0 ∈ B), (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (B.image spine) = meanWidth (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _))
    (hpage : ∀ (i : ι) (B : Finset E), 0 ∈ B → (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (insert (tip i) (B.image spine)) =
        meanWidth (insert (WithLp.toLp 2 (0, a i)) (B.image Book.horizontal))
          (Finset.insert_nonempty _ _)) :
    δ (Finset.univ.image tip) ≤ Real.sqrt (2 * Real.pi) * spineBallExpectation E a :=
  diagonal_le_spineBall δ hmono hsub spine tip a
    (fun B h0 hB => (hbase B h0 hB).trans (meanWidth_spine_base h0))
    (fun i B h0 hB => (hpage i B h0 hB).trans (meanWidth_spine_tip h0 (a i)))

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ProfileBroadcast.lean
section

/-! # Selector cables of a fixed-profile contraction

The center chooses a word with the specified multiplicities. Every endpoint gets one copy of its
binary encoding. Invalid words and inconsistent copies contribute zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators Classical

noncomputable section

variable {W S V F : Type*} [Fintype W] [Fintype S] [Fintype V] [CommSemiring F]

/-- An endpoint reads one selector cable and rejects invalid codes. -/
def readSelector (code : W ↪ S) (g : W → F) (c : S) : F :=
  if h : ∃ w, code w = c then g h.choose else 0

omit [Fintype S] in
@[simp] theorem readSelector_code (code : W ↪ S) (g : W → F) (w : W) :
    readSelector code g (code w) = g w := by
  simp [readSelector]

/-- Sum over independently assigned selector cables. The center enforces a common code. -/
def selectorBroadcast (code : W ↪ S) (g : Option V → W → F) : F :=
  ∑ cable : V → S,
    (∑ w, if cable = fun _ ↦ code w then g none w else 0) *
      ∏ v, readSelector code (g (some v)) (cable v)

theorem selectorBroadcast_eq (code : W ↪ S) (g : Option V → W → F) :
    selectorBroadcast code g = ∑ w, ∏ i, g i w := by
  unfold selectorBroadcast
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Fintype.prod_option]

/-- Coordinates of the selector cable. Order is the order of the external slots. -/
def profileCode {A : Type*} [DecidableEq A] {π : A → ℕ} {b j : ℕ} (code : A ↪ (Fin b → Bool)) :
    WordsOfContent (Fin j) A π ↪ (Fin j → Fin b → Bool) where
  toFun w i := code (w.1 i)
  inj' := fun _ _ h ↦ Subtype.ext (funext fun i ↦ code.injective (congrFun h i))

end

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ProfileNetworkGrouping.lean
section

/-! # Grouping contraction assignments by a fixed profile

The copies of each summand occupy one block. Within that block they appear in the order of
their positions in the word. This gives the same assignment type for all words of a fixed
profile while retaining the original position for each local table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace WordsOfContent

variable {A : Type*} [DecidableEq A] {j : ℕ} {π : A → ℕ}

/-- The positions bearing letter `a`, enumerated in increasing order. -/
def occurrence (w : WordsOfContent (Fin j) A π) (a : A) :
    Fin (π a) ≃o {i : Fin j // w.1 i = a} :=
  Fintype.orderIsoFinOfCardEq _ (w.2 a)

/-- Reorder assignments within a word into a block for each summand. -/
def assignmentEquiv (w : WordsOfContent (Fin j) A π) (S : A → Type*) :
    ((i : Fin j) → S (w.1 i)) ≃ ((a : A) → Fin (π a) → S a) :=
  Equiv.piCongrFiberwise (f := w.1) fun a ↦
    (Equiv.piCongrRight fun i : {i : Fin j // w.1 i = a} ↦ Equiv.cast (congrArg S i.2)).trans
      (Equiv.arrowCongr (w.occurrence a).toEquiv.symm (Equiv.refl _))

/-- The `k`-th entry of a block is the assignment at the `k`-th occurrence of its letter. -/
theorem assignmentEquiv_apply (w : WordsOfContent (Fin j) A π) (S : A → Type*)
    (v : (i : Fin j) → S (w.1 i)) (a : A) (k : Fin (π a)) :
    w.assignmentEquiv S v a k =
      cast (congrArg S (w.occurrence a k).2) (v (w.occurrence a k).1) := rfl

/-- A word and its ordered assignments, with all assignment blocks now independent of the word. -/
def profileAssignmentEquiv (π : A → ℕ) (j : ℕ) (S : A → Type*) :
    (Σ w : WordsOfContent (Fin j) A π, (i : Fin j) → S (w.1 i)) ≃
      WordsOfContent (Fin j) A π × ((a : A) → Fin (π a) → S a) :=
  (Equiv.sigmaCongrRight (fun w ↦ assignmentEquiv w S)).trans (Equiv.sigmaEquivProd _ _)

variable {R : Type*}

private theorem prod_occurrences [Fintype A] [CommMonoid R]
    (w : WordsOfContent (Fin j) A π) (f : Fin j → R) :
    ∏ i, f i = ∏ a, ∏ k, f (w.occurrence a k).1 := by
  let e : (Σ a, Fin (π a)) ≃ Fin j :=
    (Equiv.sigmaCongrRight fun a ↦ (w.occurrence a).toEquiv).trans (Equiv.sigmaFiberEquiv w.1)
  exact (e.prod_comp f).symm.trans (Fintype.prod_sigma (fun i ↦ f (e i)))

/-- The product of position-dependent local table entries after sorting assignments by label. -/
theorem contraction_prod_blocks [Fintype A] [CommMonoid R]
    (w : WordsOfContent (Fin j) A π) {S : A → Type*}
    (entry : (a : A) → Fin j → S a → R) (v : (i : Fin j) → S (w.1 i)) :
    ∏ i, entry (w.1 i) i (v i) =
      ∏ a, ∏ k, entry a (w.occurrence a k).1 (w.assignmentEquiv S v a k) := by
  rw [prod_occurrences w]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro k _
  rw [assignmentEquiv_apply]
  generalize w.occurrence a k = p
  rcases p with ⟨i, rfl⟩
  rfl

/-- Regroup the fixed-profile contraction into a sum over words and one common ordered
block-assignment space. Local entries may depend on the word and the original position. -/
theorem contraction_sum_blocks [Fintype A] [CommSemiring R]
    (π : A → ℕ) (j : ℕ) {S : A → Type*} [∀ a, Fintype (S a)]
    (entry : WordsOfContent (Fin j) A π → (a : A) → Fin j → S a → R) :
    (∑ v : (Σ w : WordsOfContent (Fin j) A π, (i : Fin j) → S (w.1 i)),
      ∏ i, entry v.1 (v.1.1 i) i (v.2 i)) =
      ∑ w : WordsOfContent (Fin j) A π, ∑ v : ((a : A) → Fin (π a) → S a),
        ∏ a, ∏ k, entry w a (w.occurrence a k).1 (v a k) := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  apply Fintype.sum_equiv (w.assignmentEquiv S)
  exact contraction_prod_blocks w (entry w)

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/MapType.lean
section

/-! # Local types for the sum over rooted numbered maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

/-- Root flag and ordered list of port directions. Numbers start at zero and
`true` denotes the head port of an oriented edge. -/
structure MapType where
  degree : Fin 5
  root : Bool
  direction : Fin degree.val → Bool
  deriving DecidableEq, Fintype

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchRounds.lean
section

/-!
# Simultaneous rounds of planar patch removal

A patch has an injective integer name list, obtained by sorting its vertex names.
In each round, select every candidate strictly preceding all *other* candidates
that meet it. The graph enters through the family of candidates on each
remaining vertex set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*}
variable (key : V ↪ ℕ)

/-- Lexicographic priority in the manuscript's patch rule. -/
def nameList (P : Finset V) : List ℕ := (P.map key).sort (· ≤ ·)

theorem nameList_injective : Function.Injective (nameList key) := by
  intro P Q h
  apply Finset.map_injective key
  simpa [nameList] using congrArg List.toFinset h

variable [DecidableEq V]

/-- The local minima in the intersection graph of the candidates. -/
def selected (C : Finset (Finset V)) : Finset (Finset V) :=
  C.filter fun P => ∀ Q ∈ C, ¬ Disjoint P Q → nameList key P ≤ nameList key Q

@[simp] theorem mem_selected {P : Finset V} {C : Finset (Finset V)} :
    P ∈ selected key C ↔
      P ∈ C ∧ ∀ Q ∈ C, ¬ Disjoint P Q → nameList key P ≤ nameList key Q :=
  Finset.mem_filter

theorem mem_selected_iff_precedes {P : Finset V} {C : Finset (Finset V)} :
    P ∈ selected key C ↔
      P ∈ C ∧ ∀ Q ∈ C, Q ≠ P → ¬ Disjoint P Q → nameList key P < nameList key Q := by
  rw [mem_selected]
  constructor
  · rintro ⟨hP, hmin⟩
    refine ⟨hP, fun Q hQ hne hmeet => lt_of_le_of_ne (hmin Q hQ hmeet) ?_⟩
    exact fun h => hne ((nameList_injective key h).symm)
  · rintro ⟨hP, hmin⟩
    refine ⟨hP, fun Q hQ hmeet => ?_⟩
    by_cases h : Q = P
    · subst Q
      exact le_rfl
    · exact (hmin Q hQ h hmeet).le

theorem selected_nonempty {C : Finset (Finset V)} (hC : C.Nonempty) :
    (selected key C).Nonempty := by
  obtain ⟨P, hP, hmin⟩ := C.exists_min_image (nameList key) hC
  exact ⟨P, (mem_selected key).2 ⟨hP, fun Q hQ _ => hmin Q hQ⟩⟩

theorem selected_disjoint {C : Finset (Finset V)} {P Q : Finset V}
    (hP : P ∈ selected key C) (hQ : Q ∈ selected key C) (hne : P ≠ Q) :
    Disjoint P Q := by
  obtain ⟨hPC, hPmin⟩ := (mem_selected key).1 hP
  obtain ⟨hQC, hQmin⟩ := (mem_selected key).1 hQ
  by_contra hmeet
  have hmeet' : ¬ Disjoint Q P := fun h => hmeet h.symm
  exact hne (nameList_injective key (le_antisymm (hPmin Q hQC hmeet) (hQmin P hPC hmeet')))

/-- Selection of a given candidate only inspects its intersecting candidates. -/
theorem mem_selected_congr {C D : Finset (Finset V)} {P : Finset V}
    (hP : P ∈ C ↔ P ∈ D) (hnear : ∀ Q, ¬ Disjoint P Q → (Q ∈ C ↔ Q ∈ D)) :
    P ∈ selected key C ↔ P ∈ selected key D := by
  simp only [mem_selected]
  exact and_congr hP ⟨fun h Q hQ hmeet => h Q ((hnear Q hmeet).2 hQ) hmeet,
    fun h Q hQ hmeet => h Q ((hnear Q hmeet).1 hQ) hmeet⟩

variable (candidates : Finset V → Finset (Finset V))

/-- The patches chosen on the induced graph on the remaining vertices. -/
def roundSelected (R : Finset V) : Finset (Finset V) := selected key (candidates R)

/-- Delete the union of the selected patches simultaneously. -/
def nextRemaining (R : Finset V) : Finset V := R \ (roundSelected key candidates R).biUnion id

/-- The vertices present after the first `t` rounds. -/
def residual (R : Finset V) : ℕ → Finset V
  | 0 => R
  | t + 1 => nextRemaining key candidates (residual R t)

@[simp] theorem residual_zero (R : Finset V) : residual key candidates R 0 = R := rfl

@[simp] theorem residual_succ (R : Finset V) (t : ℕ) :
    residual key candidates R (t + 1) = nextRemaining key candidates (residual key candidates R t) :=
  rfl

theorem nextRemaining_subset (R : Finset V) : nextRemaining key candidates R ⊆ R :=
  Finset.sdiff_subset

theorem residual_antitone (R : Finset V) : Antitone (residual key candidates R) :=
  antitone_nat_of_succ_le fun _ => nextRemaining_subset key candidates _

/-- The chronologically ordered families of simultaneously removed patches. -/
def patchRounds (R : Finset V) : ℕ → List (Finset (Finset V))
  | 0 => []
  | t + 1 => roundSelected key candidates R :: patchRounds (nextRemaining key candidates R) t

theorem residual_next (R : Finset V) (t : ℕ) :
    residual key candidates (nextRemaining key candidates R) t = residual key candidates R (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (nextRemaining key candidates) ih

@[simp] theorem length_patchRounds (R : Finset V) (n : ℕ) : (patchRounds key candidates R n).length = n := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih => simp [patchRounds, ih]

theorem mem_patchRounds {R : Finset V} {B : Finset (Finset V)} {n : ℕ} :
    B ∈ patchRounds key candidates R n ↔
      ∃ t < n, B = roundSelected key candidates (residual key candidates R t) := by
  induction n generalizing R with
  | zero => simp [patchRounds]
  | succ n ih =>
    simp only [patchRounds, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · exact ⟨t+1, Nat.succ_lt_succ ht, (residual_next key candidates R t) ▸ h⟩
    · rintro ⟨_ | t, ht, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, Nat.lt_of_succ_lt_succ ht, (residual_next key candidates R t).symm ▸ h⟩

variable (hsound : ∀ ⦃R P⦄, P ∈ candidates R → P.Nonempty ∧ P ⊆ R)
    (hexists : ∀ ⦃R⦄, R.Nonempty → (candidates R).Nonempty)

include hsound in
theorem roundSelected_sound {R P : Finset V} (hP : P ∈ roundSelected key candidates R) :
    P.Nonempty ∧ P ⊆ R := hsound ((mem_selected key).1 hP).1

include hsound hexists in
theorem nextRemaining_ssubset {R : Finset V} (hR : R.Nonempty) :
    nextRemaining key candidates R ⊂ R := by
  obtain ⟨P, hP⟩ := selected_nonempty key (hexists hR)
  have ⟨v, hv⟩ := (roundSelected_sound key candidates hsound hP).1
  apply Finset.sdiff_ssubset
  · intro u hu
    obtain ⟨Q, hQ, huQ⟩ := Finset.mem_biUnion.mp hu
    exact (roundSelected_sound key candidates hsound hQ).2 huQ
  · exact ⟨v, Finset.mem_biUnion.mpr ⟨P, hP, hv⟩⟩

include hsound hexists in
theorem residual_card_le (R : Finset V) (t : ℕ) :
    (residual key candidates R t).card ≤ R.card - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : (residual key candidates R t).Nonempty
    · have hd := Finset.card_lt_card (nextRemaining_ssubset key candidates hsound hexists h)
      rw [residual_succ]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, nextRemaining]

include hsound hexists in
/-- The graph is exhausted after at most `|R|` simultaneous rounds. -/
theorem residual_eq_empty {R : Finset V} {N : ℕ} (hN : R.card ≤ N) :
    residual key candidates R N = ∅ := by
  have h := residual_card_le key candidates hsound hexists R N
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.trans (by omega)))

/-- If a patch is selected in an earlier round, it misses every later residual. -/
theorem disjoint_later_residual {R P : Finset V} {t u : ℕ} (htu : t < u)
    (hP : P ∈ roundSelected key candidates (residual key candidates R t)) :
    Disjoint P (residual key candidates R u) := by
  refine Finset.disjoint_left.mpr fun v hv hvr => ?_
  have h := residual_antitone key candidates R htu hvr
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨P, hP, hv⟩)

/-- The vertex was removed exactly when some round's selected patch contained it. -/
theorem mem_residual_iff {v : V} (R : Finset V) (n : ℕ) :
    v ∈ residual key candidates R n ↔ v ∈ R ∧
      ∀ t < n, ∀ P ∈ roundSelected key candidates (residual key candidates R t), v ∉ P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [residual_succ, nextRemaining, Finset.mem_sdiff, ih]
    simp only [Finset.mem_biUnion, id_eq, not_exists, not_and]
    constructor
    · rintro ⟨⟨hvr, hold⟩, hnew⟩
      refine ⟨hvr, fun t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
      · exact hold t h
      · exact hnew
    · rintro ⟨hvr, h⟩
      exact ⟨⟨hvr, fun t ht => h t (Nat.lt_succ_of_lt ht)⟩, h n (Nat.lt_succ_self n)⟩

include hsound in
/-- A vertex shared by two selected patches identifies both the round and the patch. -/
theorem removal_unique {R P Q : Finset V} {v : V} {t u : ℕ}
    (hP : P ∈ roundSelected key candidates (residual key candidates R t)) (hvP : v ∈ P)
    (hQ : Q ∈ roundSelected key candidates (residual key candidates R u)) (hvQ : v ∈ Q) :
    (u, Q) = (t, P) := by
  obtain hlt | rfl | hgt := lt_trichotomy u t
  · have hd := disjoint_later_residual key candidates hlt hQ
    exact (Finset.disjoint_left.mp hd hvQ ((roundSelected_sound key candidates hsound hP).2 hvP)).elim
  · have heq : Q = P := by
      by_contra hne
      exact Finset.disjoint_left.mp (selected_disjoint key hQ hP hne) hvQ hvP
    rw [heq]
  · have hd := disjoint_later_residual key candidates hgt hP
    exact (Finset.disjoint_left.mp hd hvP ((roundSelected_sound key candidates hsound hQ).2 hvQ)).elim

include hsound hexists in
/-- Every original vertex belongs to a unique pair (round, patch), with rounds
numbered from zero. -/
theorem existsUnique_removal {R : Finset V} {v : V} (hv : v ∈ R) :
    ∃! b : ℕ × Finset V, b.1 < R.card ∧
      b.2 ∈ roundSelected key candidates (residual key candidates R b.1) ∧ v ∈ b.2 := by
  classical
  have hn : v ∉ residual key candidates R R.card := by
    rw [residual_eq_empty key candidates hsound hexists le_rfl]
    exact Finset.notMem_empty _
  rw [mem_residual_iff, not_and] at hn
  obtain ⟨t, ht, P, hP, hvP⟩ : ∃ t < R.card,
      ∃ P ∈ roundSelected key candidates (residual key candidates R t), v ∈ P := by
    simpa using hn hv
  refine ⟨(t,P), ⟨ht, hP, hvP⟩, ?_⟩
  rintro ⟨u, Q⟩ ⟨_, hQ, hvQ⟩
  exact removal_unique key candidates hsound hP hvP hQ hvQ

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchPartition.lean
section

/-! # Removing connected patches with small edge boundary

Edges carry distinct identifiers, allowing parallel edges and loops. Boundaries
count identifiers, with both orientations admitted. The existence of candidates
in induced subgraphs is the input supplied by the planar separator argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}

/-- The simple graph underlying a list of oriented edge endpoints. -/
def underlying (tail head : E → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)
  symm := by
    constructor
    rintro u v ⟨huv, e, he⟩
    exact ⟨huv.symm, e, he.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connectivity is tested within the patch. -/
def Connected (tail head : E → V) (P : Finset V) : Prop :=
  ((underlying tail head).induce (P : Set V)).Connected

variable [DecidableEq V] [Fintype E]

/-- Edges leaving a patch in the graph induced by the remaining vertices. -/
def boundary (tail head : E → V) (R P : Finset V) : Finset E :=
  Finset.univ.filter fun e =>
    (tail e ∈ P ∧ head e ∈ R \ P) ∨ (head e ∈ P ∧ tail e ∈ R \ P)

/-- A candidate in one removal round. -/
def Candidate (tail head : E → V) (K : ℕ) (ε : ℝ) (R P : Finset V) : Prop :=
  P.Nonempty ∧ P ⊆ R ∧ Connected tail head P ∧ P.card ≤ K ∧
    ((boundary tail head R P).card : ℝ) ≤ ε * P.card

/-- The edges induced by `R` whose endpoints lie in distinct partition blocks. -/
noncomputable def crossing (tail head : E → V) (R : Finset V)
    (blocks : Finset (Finset V)) : Finset E := by
  classical
  exact Finset.univ.filter fun e =>
    tail e ∈ R ∧ head e ∈ R ∧ ¬ ∃ P ∈ blocks, tail e ∈ P ∧ head e ∈ P

/-- A complete removal history. The index records the resulting family of patches. -/
inductive Peeling (tail head : E → V) (K : ℕ) (ε : ℝ) :
    Finset V → Finset (Finset V) → Prop
  | empty : Peeling tail head K ε ∅ ∅
  | cons {R P blocks} : Candidate tail head K ε R P → Peeling tail head K ε (R \ P) blocks →
      Peeling tail head K ε R (insert P blocks)

/-- The separator consequence needed for repeated removal. -/
theorem exists_peeling (tail head : E → V) (K : ℕ) (ε : ℝ) (vertices : Finset V)
    (hc : ∀ R ⊆ vertices, R.Nonempty → ∃ P, Candidate tail head K ε R P) :
    ∃ blocks, Peeling tail head K ε vertices blocks := by
  suffices h : ∀ R ⊆ vertices, ∃ blocks, Peeling tail head K ε R blocks by
    exact h vertices (Finset.Subset.refl _)
  intro R
  induction R using Finset.strongInductionOn
  rename_i R ih
  intro hR
  rcases R.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, .empty⟩
  obtain ⟨P, hP⟩ := hc R hR hn
  have hstrict : R \ P ⊂ R := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
    obtain ⟨v, hv⟩ := hP.1
    intro he
    have : v ∈ R \ P := by rw [he]; exact hP.2.1 hv
    exact (Finset.mem_sdiff.mp this).2 hv
  obtain ⟨blocks, hblocks⟩ := ih _ hstrict (Finset.sdiff_subset.trans hR)
  exact ⟨insert P blocks, .cons hP hblocks⟩

/-- Shrinking the ambient induced subgraph can only discard boundary edges. -/
theorem boundary_mono (tail head : E → V) (P : Finset V) {R S : Finset V} (h : R ⊆ S) :
    boundary tail head R P ⊆ boundary tail head S P := by
  intro e he
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at he ⊢
  exact he.imp (fun ⟨ht, hh, hp⟩ => ⟨ht, h hh, hp⟩) (fun ⟨hh, ht, hp⟩ => ⟨hh, h ht, hp⟩)

/-- A surviving, disjoint candidate still satisfies its removal budget later in that round. -/
theorem Candidate.shrink {tail head : E → V} {K : ℕ} {ε : ℝ} {R S P : Finset V}
    (hP : Candidate tail head K ε R P) (hS : S ⊆ R) (hPS : P ⊆ S) :
    Candidate tail head K ε S P :=
  ⟨hP.1, hPS, hP.2.2.1, hP.2.2.2.1,
    (Nat.cast_le.mpr (Finset.card_le_card (boundary_mono tail head P hS))).trans hP.2.2.2.2⟩

/-- At a removal step, every crossing edge is charged to the new patch or stays
a crossing edge of the remaining induced graph. -/
theorem crossing_insert_subset [DecidableEq E] (tail head : E → V) (R P : Finset V)
    (blocks : Finset (Finset V)) :
    crossing tail head R (insert P blocks) ⊆
      boundary tail head R P ∪ crossing tail head (R \ P) blocks := by
  classical
  intro e he
  simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨htR, hhR, hsep⟩ := he
  by_cases ht : tail e ∈ P
  · have hh : head e ∉ P := fun h => hsep ⟨P, Finset.mem_insert_self .., ht, h⟩
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl ⟨ht, Finset.mem_sdiff.mpr ⟨hhR, hh⟩⟩⟩)
  by_cases hh : head e ∈ P
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr ⟨hh, Finset.mem_sdiff.mpr ⟨htR, ht⟩⟩⟩)
  apply Finset.mem_union_right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨htR, ht⟩, Finset.mem_sdiff.mpr ⟨hhR, hh⟩, ?_⟩
  rintro ⟨Q, hQ, htQ, hhQ⟩
  exact hsep ⟨Q, Finset.mem_insert_of_mem hQ, htQ, hhQ⟩

/-- Every peeling partitions the original vertex set into disjoint, connected,
bounded-size pieces and cuts at most the total edge budget. -/
theorem Peeling.partition {tail head : E → V} {K : ℕ} {ε : ℝ}
    {R : Finset V} {blocks : Finset (Finset V)} (h : Peeling tail head K ε R blocks) :
    blocks.biUnion id = R ∧ (↑blocks : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ P ∈ blocks, P.Nonempty ∧ Connected tail head P ∧ P.card ≤ K) ∧
      ((crossing tail head R blocks).card : ℝ) ≤ ε * R.card := by
  classical
  induction h with
  | empty =>
    simp [crossing]
  | @cons R P blocks hP _ ih =>
    rcases ih with ⟨hcover, hdisj, hsize, hbudget⟩
    have hblock : ∀ Q ∈ blocks, Q ⊆ R \ P := by
      intro Q hQ v hv
      rw [← hcover]
      exact Finset.mem_biUnion.mpr ⟨Q, hQ, hv⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert, id_eq, hcover, Finset.union_sdiff_of_subset hP.2.1]
    · intro A hA B hB hne
      rw [Finset.mem_coe, Finset.mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun x hx hxB => (Finset.mem_sdiff.mp (hblock _ hB hxB)).2 hx
      · exact Finset.disjoint_left.mpr fun x hx hxP => (Finset.mem_sdiff.mp (hblock _ hA hx)).2 hxP
      · exact hdisj hA hB hne
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact ⟨hP.1, hP.2.2.1, hP.2.2.2.1⟩
      · exact hsize Q hQ
    · have hc : (R \ P).card + P.card = R.card := Finset.card_sdiff_add_card_eq_card hP.2.1
      have hcast : ((R \ P).card : ℝ) + (P.card : ℝ) = (R.card : ℝ) := by exact_mod_cast hc
      have hcut := (Finset.card_le_card (crossing_insert_subset tail head R P blocks)).trans
        (Finset.card_union_le _ _)
      calc
        ((crossing tail head R (insert P blocks)).card : ℝ) ≤
          (boundary tail head R P).card + ((crossing tail head (R \ P) blocks).card : ℝ) := by
            exact_mod_cast hcut
        _ ≤ ε * P.card + ε * (R \ P).card := add_le_add hP.2.2.2.2 hbudget
        _ = ε * R.card := by rw [← mul_add, add_comm, hcast]

/-- A family of small-boundary candidates in every nonempty remainder yields
a partition with the global crossing-edge estimate. -/
theorem exists_partition (tail head : E → V) (K : ℕ) (ε : ℝ) (vertices : Finset V)
    (hc : ∀ R ⊆ vertices, R.Nonempty → ∃ P, Candidate tail head K ε R P) :
    ∃ blocks : Finset (Finset V),
      blocks.biUnion id = vertices ∧ (↑blocks : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ P ∈ blocks, P.Nonempty ∧ Connected tail head P ∧ P.card ≤ K) ∧
      ((crossing tail head vertices blocks).card : ℝ) ≤ ε * vertices.card := by
  obtain ⟨blocks, h⟩ := exists_peeling tail head K ε vertices hc
  exact ⟨blocks, h.partition⟩

/-- Linearize one simultaneous round. Monotonicity of the edge boundary makes
every other chosen patch remain admissible when the first is removed. -/
theorem Peeling.prependRound {tail head : E → V} {K : ℕ} {ε : ℝ}
    (chosen : Finset (Finset V)) (R : Finset V) {blocks : Finset (Finset V)}
    (hdisj : (chosen : Set (Finset V)).PairwiseDisjoint id)
    (hc : ∀ P ∈ chosen, Candidate tail head K ε R P)
    (hrest : Peeling tail head K ε (R \ chosen.biUnion id) blocks) :
    Peeling tail head K ε R (chosen ∪ blocks) := by
  classical
  induction chosen using Finset.induction_on generalizing R with
  | empty => simpa using hrest
  | @insert P chosen hnot ih =>
    have hP := hc P (Finset.mem_insert_self ..)
    have hpair : (chosen : Set (Finset V)).PairwiseDisjoint id := by
      intro Q hQ T hT hne
      exact hdisj (Finset.mem_insert_of_mem hQ) (Finset.mem_insert_of_mem hT) hne
    have hnext : ∀ Q ∈ chosen, Candidate tail head K ε (R \ P) Q := by
      intro Q hQ
      have hQ' := hc Q (Finset.mem_insert_of_mem hQ)
      apply hQ'.shrink Finset.sdiff_subset
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hQ'.2.1 hx, ?_⟩
      have hd : Disjoint Q P := hdisj (Finset.mem_insert_of_mem hQ)
        (Finset.mem_insert_self ..) (fun h => hnot (h ▸ hQ))
      exact Finset.disjoint_left.mp hd hx
    have hrem : (R \ P) \ chosen.biUnion id = R \ (insert P chosen).biUnion id := by
      ext x
      simp only [Finset.biUnion_insert, id_eq, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [← hrem] at hrest
    rw [Finset.insert_union]
    exact .cons hP (ih _ hpair hnext hrest)

/-- All candidates on an induced vertex set. -/
noncomputable def candidatesOn (tail head : E → V) (K : ℕ) (ε : ℝ) (R : Finset V) :
    Finset (Finset V) := by
  classical
  exact R.powerset.filter (Candidate tail head K ε R)

@[simp] theorem mem_candidatesOn {tail head : E → V} {K : ℕ} {ε : ℝ} {R P : Finset V} :
    P ∈ candidatesOn tail head K ε R ↔ Candidate tail head K ε R P := by
  classical
  simp only [candidatesOn, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.2.1, h⟩⟩

/-- The union of all patch families selected by the deterministic round rule. -/
noncomputable def canonicalBlocks (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)
    (R : Finset V) (n : ℕ) : Finset (Finset V) :=
  ((patchRounds key (candidatesOn tail head K ε) R n).foldr (· ∪ ·) ∅)

/-- The lexicographic round algorithm realizes a complete peeling in at most
the number of vertices many rounds. -/
theorem canonical_peeling (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)
    (vertices : Finset V) (hc : ∀ R ⊆ vertices, R.Nonempty → ∃ P, Candidate tail head K ε R P)
    {n : ℕ} (hn : vertices.card ≤ n) :
    Peeling tail head K ε vertices (canonicalBlocks key tail head K ε vertices n) := by
  classical
  let C := candidatesOn tail head K ε
  have h : ∀ (m : ℕ) (R : Finset V), R ⊆ vertices → R.card ≤ m →
      Peeling tail head K ε R (canonicalBlocks key tail head K ε R m) := by
    intro m
    induction m with
    | zero =>
      intro R _ hcard
      have he : R = ∅ := Finset.card_eq_zero.mp (by omega)
      subst R
      exact .empty
    | succ m ih =>
      intro R hsub hcard
      let selectedR := roundSelected key C R
      let nextR := nextRemaining key C R
      have hsel : ∀ P ∈ selectedR, Candidate tail head K ε R P :=
        fun _ hp => mem_candidatesOn.mp ((mem_selected key).mp hp).1
      have hnext : nextR ⊆ R := Finset.sdiff_subset
      have hcard' : nextR.card ≤ m := by
        rcases R.eq_empty_or_nonempty with rfl | hnR
        · simp [nextR, nextRemaining]
        obtain ⟨P, hp⟩ := hc R hsub hnR
        obtain ⟨Q, hQ⟩ := selected_nonempty key (show (C R).Nonempty from ⟨P, mem_candidatesOn.mpr hp⟩)
        have hstrict : nextR ⊂ R := by
          refine Finset.sdiff_ssubset ?_ ?_
          · intro x hx
            obtain ⟨T, hT, hxt⟩ := Finset.mem_biUnion.mp hx
            exact (hsel _ hT).2.1 hxt
          · obtain ⟨x, hx⟩ := (hsel _ hQ).1
            exact ⟨x, Finset.mem_biUnion.mpr ⟨Q, hQ, hx⟩⟩
        have := Finset.card_lt_card hstrict
        omega
      exact Peeling.prependRound selectedR R (fun _ hP _ hQ hne => selected_disjoint key hP hQ hne)
        hsel (ih nextR (hnext.trans hsub) hcard')
  exact h n vertices (Finset.Subset.refl _) hn

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarSlotIntervals.lean
section

/-! # Intervals of ordered slots

Ordering a finite collection by distinct natural-number slots, and assigning a
length to each slot, partitions the positions strictly below the total length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

/-- Each position in the concatenation lies in the interval of a slot. -/
theorem exists_slot_interval {V : Type*} (s : Finset V) (slot size : V → ℕ)
    (hinj : Set.InjOn slot ↑s) {k : ℕ} (hk : k < ∑ w ∈ s, size w) :
    ∃ w ∈ s, (∑ u ∈ s.filter (fun u => slot u < slot w), size u) ≤ k ∧
      k < (∑ u ∈ s.filter (fun u => slot u < slot w), size u) + size w := by
  classical
  let before (n : ℕ) := ∑ u ∈ s.filter (fun u => slot u < n), size u
  have hbound : ∃ n, k < before n := by
    refine ⟨s.sup slot + 1, ?_⟩
    have hf : s.filter (fun u => slot u < s.sup slot + 1) = s :=
      Finset.filter_true_of_mem (fun _ hu => Nat.lt_succ_of_le (Finset.le_sup (f := slot) hu))
    simpa only [before, hf] using hk
  have hlast := Nat.find_spec hbound
  cases hcut : Nat.find hbound with
  | zero =>
    simp [hcut, before] at hlast
  | succ i =>
    rw [hcut] at hlast
    have hfirst : before i ≤ k := Nat.le_of_not_lt
      (Nat.find_min hbound (show i < Nat.find hbound by omega))
    have hex : ∃ w ∈ s, slot w = i := by
      by_contra! hn
      have hsame : s.filter (fun u => slot u < i + 1) = s.filter (fun u => slot u < i) := by
        ext u
        simp only [Finset.mem_filter]
        exact and_congr_right fun hu => by
          have := hn u hu
          omega
      exact (Nat.not_lt_of_ge hfirst) (by simpa only [before, hsame] using hlast)
    obtain ⟨w, hw, hslot⟩ := hex
    refine ⟨w, hw, hslot ▸ hfirst, ?_⟩
    have hsplit : s.filter (fun u => slot u < i + 1) =
        insert w (s.filter (fun u => slot u < i)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hu, hle⟩
        by_cases heq : slot u = i
        · exact Or.inl (hinj hu hw (heq.trans hslot.symm))
        · exact Or.inr ⟨hu, by omega⟩
      · rintro (rfl | ⟨hu, hlt⟩)
        · exact ⟨hw, by omega⟩
        · exact ⟨hu, by omega⟩
    have hn : w ∉ s.filter (fun u => slot u < i) := by simp [hslot]
    unfold before at hlast
    rw [hsplit, Finset.sum_insert hn, add_comm] at hlast
    rw [hslot]
    exact hlast

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

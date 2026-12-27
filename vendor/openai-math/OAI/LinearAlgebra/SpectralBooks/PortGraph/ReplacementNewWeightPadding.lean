-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PlanarSlotIntervals
import OAI.LinearAlgebra.SpectralBooks.StudentQuotient
import OAI.LinearAlgebra.SpectralBooks.StudentHeight
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCertificateCounts
import OAI.LinearAlgebra.SpectralBooks.PortWiring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.LinearAlgebra.SpectralBooks.MachineLookup
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeTables
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable

-- OAI/LinearAlgebra/SpectralBooks/SpineRadial.lean
section

/-! # The Student test for a Gaussian spine

The product integral for each tip separates into an expectation over the
spine radius and one over the independent normal page coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- Express the spine-ball cost in terms of the chi mean and the radial hinge gains. -/
theorem spineBallExpectation_eq_radial {q : ℕ} (hE : Module.finrank ℝ E = q)
    (hq : 0 < q) (a : ι → ℝ) :
    spineBallExpectation E a = chiMean q + ∑ i, spineHinge q (a i) := by
  subst q
  have hr := integral_stdGaussian_norm_eq_chi_finrank E hq
  have hn : Integrable (fun w : E × ℝ ↦ ‖w.1‖) (spineGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm.comp_fst _
  have hz (i : ι) : Integrable (fun w : E × ℝ ↦ a i * w.2) (spineGaussian E) :=
    ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).comp_snd _).const_mul (a i)
  unfold spineBallExpectation
  congr 1
  · rw [integral_fun_fst, probReal_univ, one_smul]
    exact (hr (fun h ↦ h)).trans (by simpa [mul_comm] using integral_mul_chiDensity hq)
  · apply Finset.sum_congr rfl
    intro i _
    have hi : Integrable (fun w : E × ℝ ↦ max (a i * w.2 - ‖w.1‖) 0) (spineGaussian E) :=
      ((hz i).sub hn).sup (integrable_const 0)
    rw [integral_prod _ hi]
    exact hr (fun h ↦ ∫ z : ℝ, max (a i * z - h) 0 ∂gaussianReal 0 1)

/-- Equation `eq:student-bound` follows from the Gaussian book price inequality in
any spine of the specified positive dimension. -/
theorem student_bound_of_spineBall {q : ℕ} (hE : Module.finrank ℝ E = q) (hq : 0 < q)
    {L : ℝ} (hL : 0 ≤ L) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hprice : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * spineBallExpectation E a) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < m i),
      studentTail (q + 1) (Real.sqrt (((q : ℝ) + 1) * ((L / m i) ^ (2 / (q : ℝ)) - 1))) ≤ 1 := by
  apply student_bound_of_spine_price hq hL hm hmL
  simpa only [spineBallExpectation_eq_radial hE hq] using hprice

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StudentBook.lean
section

/-! # The finite Student test in a spectral book

The Gaussian diagonal law on each Euclidean flat of the book bounds the
price denominator of three tips. A bound on their normalized tensor price
then yields the Student test at the incident loads.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The finite Student inequality from the flat diagonal law and the spectral
upper bound on the matrix multiplication price evaluated on the three tips. -/
theorem student_bound_of_page_law {q : ℕ} (hE : Module.finrank ℝ E = q) (hq : 0 < q)
    (δ : Finset (Book E) → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    (hflat : ∀ (e : Book.Lift E → Book E), Isometry e →
      ∀ (S : Finset (Book.Lift E)) (hS : S.Nonempty), δ (S.image e) = meanWidth S hS)
    {L : ℝ} {m : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hprice : ∀ a : Fin 3 → ℝ≥0, (∀ i, 0 < a i) →
      ∑ i, (a i : ℝ) * m i ≤ L * δ (Finset.univ.image (fun i ↦ bookPoint i (a i) (0 : E)))) :
    StudentBound (q + 1) m L := by
  have hL := (hm 0).trans (hmL 0)
  have hp (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
      ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * spineBallExpectation E a := by
    let b : Fin 3 → ℝ≥0 := fun i ↦ ⟨a i, (ha i).le⟩
    have hb := hprice b (fun i ↦ ha i)
    refine hb.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (book_tips_le_spineBall δ hmono hsub hflat b) hL
  simpa only [StudentBound, Nat.cast_add_one, add_sub_cancel_right] using
    student_bound_of_spineBall hE hq hL hm hmL hp

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlaneCompression.lean
section

/-!
# Iterating the compression of spherical maps

In the Tree case of the circuit dichotomy, each network compression replaces
the size bound `N` by `max 1 (N / a)`. Its table width satisfies
`w' ≤ 10 w + B log(2N)`. Here we count all successive table-building gates,
including the last contraction, and recover the exponent `log_a 10` in the
planar network bound used to exclude Tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The remaining vertex bound after `j` compression rounds. -/
def compressedVertexBound (a N j : ℕ) : ℕ := max 1 (N / a ^ j)

theorem compressedVertexBound_succ {a : ℕ} (ha : 1 < a) (N j : ℕ) :
    compressedVertexBound a N (j+1) = max 1 (compressedVertexBound a N j / a) := by
  unfold compressedVertexBound
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  by_cases h : N / a ^ j = 0
  · simp [h, Nat.div_eq_of_lt ha]
  · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr h)]

theorem compressedVertexBound_clog {a : ℕ} (ha : 1 < a) (N : ℕ) :
    compressedVertexBound a N (Nat.clog a N) = 1 :=
  max_eq_left (Nat.div_le_of_le_mul (by simpa using Nat.le_pow_clog ha N))

private theorem ten_pow_rounds_le {a N : ℕ} (ha : 1 < a) (hN : 1 ≤ N) :
    (10:ℝ)^Nat.clog a N ≤ 10 * (N:ℝ)^Real.logb a 10 := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg ha' hN')
  rw [Real.natCeil_logb_natCast] at h
  calc
    _ = (10:ℝ) ^ ((Nat.clog a N:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (10:ℝ) ^ (Real.logb a N + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h.le
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 10), Real.rpow_one, mul_comm]
      congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 10),
        Real.rpow_def_of_pos (zero_lt_one.trans_le hN')]
      congr 1
      unfold Real.logb
      ring

/-- Adding a fixed width charge once makes the accumulated width geometric. -/
private theorem compressedWidth {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) {L : ℕ}
    (hu : ∀ i, i < L → w (i+1) ≤ 10 * w i + B) (j : ℕ) (hj : j ≤ L) :
    w j + B ≤ (10:ℝ)^j * (w 0 + B) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hu j (by omega)
    have g := ih (by omega)
    rw [pow_succ]
    linarith only [h, g, hB]

/-- Uniform constants in the width and gate estimates give a uniform
`2 ^ (C * N^(log_a 10) * log(2N))` upper bound after all rounds. The last
entry of `cost` accounts for contraction at the one-vertex bound. -/
theorem iterated_compression_size {a N : ℕ} (ha : 1 < a) (hN : 1 ≤ N)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (w cost : ℕ → ℝ)
    (init : w 0 ≤ B * Real.log (2*N))
    (width : ∀ j, j < Nat.clog a N → w (j+1) ≤ 10 * w j + B * Real.log (2*N))
    (gates : ∀ j, j ≤ Nat.clog a N → cost j ≤ (2:ℝ)^(A * (w j + Real.log (2*N)))) :
    ∑ j ∈ Finset.range (Nat.clog a N + 1), cost j ≤
      (2:ℝ)^((10 / Real.log 2 + A * (20*B + 1)) * ((N:ℝ)^Real.logb a 10 * Real.log (2*N))) := by
  let L := Nat.clog a N
  let P := (N:ℝ)^Real.logb a 10
  let b := Real.log (2*N)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log 2 ≤ b := Real.log_le_log (by norm_num) (show (2:ℝ) ≤ 2*N by linarith)
  have hP : 1 ≤ P := Real.one_le_rpow hN' (Real.logb_nonneg (by exact_mod_cast ha) (by norm_num))
  have hL := ten_pow_rounds_le ha hN
  change (10:ℝ)^L ≤ 10 * P at hL
  have hmax (j : ℕ) (hj : j ≤ L) : w j + b ≤ (20*B + 1) * (P*b) := by
    have hc := compressedWidth (mul_nonneg hB (hlog.le.trans hb)) width j hj
    have hi : (10:ℝ)^j ≤ 10*P := (pow_le_pow_right₀ (by norm_num) hj).trans hL
    have hh : (10:ℝ)^j * (w 0 + B*b) ≤ (10*P) * (2*B*b) := by
      apply (mul_le_mul_of_nonneg_left (show w 0 + B*b ≤ 2*B*b by linarith [init]) (by positivity)).trans
      exact mul_le_mul_of_nonneg_right hi (mul_nonneg (by positivity) (hlog.le.trans hb))
    change w j + B*b ≤ (10:ℝ)^j * (w 0 + B*b) at hc
    have hPb : b ≤ P*b := le_mul_of_one_le_left (hlog.le.trans hb) hP
    linarith only [hc, hh, hPb, mul_nonneg hB (hlog.le.trans hb)]
  let G := (2:ℝ) ^ (A * ((20*B + 1)*(P*b)))
  have allcost (j : ℕ) (hj : j < L+1) : cost j ≤ G :=
    (gates j (by omega)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (hmax j (by omega)) hA))
  have hround : (L : ℝ) ≤ 10 / Real.log 2 * (P*b) := by
    have hn : (L:ℝ) ≤ (10:ℝ)^L := by exact_mod_cast (Nat.lt_pow_self (a := 10) (n := L) (by decide)).le
    apply (hn.trans hL).trans
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 10 * P by positivity)
    apply (le_div_iff₀ hlog).mpr at hh
    convert hh using 1
    ring
  calc
    _ ≤ ∑ _j ∈ Finset.range (L+1), G :=
      Finset.sum_le_sum fun j hj => allcost j (Finset.mem_range.mp hj)
    _ = ((L+1 : ℕ) : ℝ) * G := by simp
    _ ≤ (2:ℝ) ^ (L:ℝ) * G := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
      rw [Real.rpow_natCast]
      exact_mod_cast (show L+1 ≤ 2^L from Nat.lt_two_pow_self)
    _ ≤ (2:ℝ) ^ (10 / Real.log 2 * (P*b)) * G := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hround)
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by
      dsimp only [G]
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      change _ = (10 / Real.log 2 + A * (20*B+1)) * (P*b)
      ring

/-- A one-step table-building bound iterates to the planar network estimate.
`cost n w` is the cost of computing the scalar sum with vertex bound `n` and
width `w`. It may share every intermediate table entry wherever it is used. -/
theorem planar_size_of_compression_step {a N W : ℕ} (ha : 1 < a) (hN : 1 ≤ N) (hW : 0 < W)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (cost : ℕ → ℕ → ℝ)
    (initial : (W : ℝ) ≤ B * Real.log (2*N))
    (base : ∀ w : ℕ, 0 < w → cost 1 w ≤ (2:ℝ)^(A * (w + Real.log 2)))
    (step : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
      (w' : ℝ) ≤ 10*w + B * Real.log (2*n) ∧
      cost n w ≤ (2:ℝ)^(A * (w + Real.log (2*n))) + cost (max 1 (n/a)) w') :
    cost N W ≤ (2:ℝ)^((10 / Real.log 2 + A * (20*B + 1)) *
      ((N:ℝ)^Real.logb a 10 * Real.log (2*N))) := by
  let n := compressedVertexBound a N
  have hpos (j : ℕ) : 1 ≤ n j := le_max_left _ _
  have hle (j : ℕ) : n j ≤ N := max_le hN (Nat.div_le_self _ _)
  have hlog (j : ℕ) : Real.log (2*n j) ≤ Real.log (2*N) :=
    Real.log_le_log (by positivity [show (0:ℝ) < n j by exact_mod_cast hpos j]) (by
      gcongr
      exact hle j)
  have hlogN : 0 ≤ Real.log (2*N) :=
    Real.log_nonneg (by
      have : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith)
  let Width := {w : ℕ // 0 < w}
  have hs (j : ℕ) (w : Width) : ∃ v : Width, (v.val : ℝ) ≤ 10 * w.val + B * Real.log (2*N) ∧
      cost (n j) w.val ≤ (2:ℝ)^(A * (w.val + Real.log (2*N))) + cost (n (j+1)) v.val := by
    by_cases hj : 1 < n j
    · obtain ⟨v, hvpos, hv, hc⟩ := step (n j) w.val hj w.property
      refine ⟨⟨v, hvpos⟩, hv.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hlog j) hB) _), hc.trans ?_⟩
      rw [show n (j+1) = max 1 (n j / a) from compressedVertexBound_succ ha N j]
      gcongr
      · norm_num
      · exact hle j
    · have heq : n j = 1 := le_antisymm (by omega) (hpos j)
      have heq' : n (j+1) = 1 := by
        rw [show n (j+1) = max 1 (n j / a) from compressedVertexBound_succ ha N j, heq, Nat.div_eq_of_lt ha]
        rfl
      refine ⟨w, ?_, ?_⟩
      · nlinarith only [mul_nonneg hB hlogN, Nat.cast_nonneg (α := ℝ) w.val]
      · rw [heq, heq']
        linarith only [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (A * (w.val + Real.log (2*N)))]
  choose next hw hc using hs
  let v (j : ℕ) : Width := Nat.rec (motive := fun _ => Width) ⟨W,hW⟩ next j
  let w (j : ℕ) : ℕ := (v j).val
  let G (j : ℕ) := (2:ℝ)^(A * (w j + Real.log (2*N)))
  have hc' (j : ℕ) : cost (n j) (w j) ≤ G j + cost (n (j+1)) (w (j+1)) := hc j (v j)
  have total (j : ℕ) : cost N W ≤ ∑ i ∈ Finset.range j, G i + cost (n j) (w j) := by
    induction j with
    | zero => simp [n, compressedVertexBound, w, v, max_eq_right hN]
    | succ j ih =>
      have h := hc' j
      rw [Finset.sum_range_succ]
      linarith only [h, ih]
  let L := Nat.clog a N
  have hbase : cost (n L) (w L) ≤ G L := by
    rw [show n L = 1 from compressedVertexBound_clog ha N]
    apply (base _ (v L).property).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hA
    apply add_le_add_right
    apply Real.log_le_log (by norm_num)
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range L, G i + G L := (total L).trans (add_le_add_right hbase _)
    _ = ∑ i ∈ Finset.range (L+1), G i := (Finset.sum_range_succ ..).symm
    _ ≤ _ := iterated_compression_size ha hN A B hA hB (fun j => w j) G initial
      (fun j _ => hw j (v j)) (fun _ _ => le_rfl)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlaneSizeGap.lean
section

/-!
# The grid size contradiction in the proof that every characteristic is Plane

The grid for a bipartite graph on `n` vertices has one site per row-column
intersection and two ends per line. For a fixed positive border lower-bound
exponent, we choose the subdivision parameter before taking `n` to infinity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

/-- The number of sites of the independent-set grid, in terms of the sizes
of the two vertex classes, obeys the quadratic estimate in the phase proof. -/
theorem bipartite_grid_size_le {u v n : ℕ} (h : u + v = n) :
    ((u * v + 2 * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n := by
  subst n
  push_cast
  nlinarith [sq_nonneg ((u : ℝ) - v)]

/-- The subdivision base can be fixed so the exponent of the quadratic grid
is strictly below the border-size exponent. -/
theorem exists_base_two_logb_ten_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ, 2 ≤ a ∧ 2 * Real.logb a 10 < δ := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (2 * Real.log 10 / δ)
  obtain ⟨a, ha, hlarge⟩ := ((eventually_ge_atTop (2 : ℕ)).and hlog).exists
  have ha' : (1 : ℝ) < a := by exact_mod_cast Nat.lt_of_succ_le ha
  refine ⟨a, ha, ?_⟩
  rw [Real.logb, ← mul_div_assoc, div_lt_iff₀ (Real.log_pos ha')]
  simpa only [Function.comp_apply, mul_comm δ] using (div_lt_iff₀ hδ).mp hlarge

/-- On a quadratic-size grid, a fixed power of the number of sites times its
logarithm is eventually smaller than any strictly higher power of `n`. -/
theorem eventually_grid_exponent_lt {N : ℕ → ℕ} {p δ C : ℝ}
    (hp : 0 ≤ p) (hgap : 2 * p < δ) (hC : 0 < C)
    (hgrid : ∀ᶠ n : ℕ in atTop, 0 < N n ∧ (N n : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n) :
    ∀ᶠ n : ℕ in atTop, C * (N n : ℝ) ^ p * Real.log (2 * N n) < (n : ℝ) ^ δ := by
  have hsmall := ((isLittleO_log_rpow_atTop (sub_pos.mpr hgap)).const_mul_left
    (2 * C)).comp_tendsto tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ‖(n : ℝ) ^ (δ - 2 * p)‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  filter_upwards [hgrid, eventually_ge_atTop 8,
    hsmall.eventuallyLT_norm_of_eventually_pos hpos] with n hn h8 hlog
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast h8
  have hnpos : (0 : ℝ) < n := by linarith
  have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn.1
  have hN2 : 2 * (N n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [hn.2, mul_nonneg hnpos.le (sub_nonneg.mpr hn8)]
  have hN : (N n : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
  have hNpow : (N n : ℝ) ^ p ≤ (n : ℝ) ^ (2 * p) := by
    convert Real.rpow_le_rpow hNpos.le hN hp using 1
    exact Real.rpow_natCast_mul hnpos.le 2 p
  have hNlog : Real.log (2 * (N n : ℝ)) ≤ 2 * Real.log n := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hNpos) hN2
  have hnlog := Real.log_nonneg (show (1 : ℝ) ≤ n by linarith)
  change ‖2 * C * Real.log n‖ < ‖(n : ℝ) ^ (δ - 2 * p)‖ at hlog
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)] at hlog
  calc
    C * (N n : ℝ) ^ p * Real.log (2 * N n)
        ≤ C * (N n : ℝ) ^ p * (2 * Real.log n) := by gcongr
    _ ≤ C * (n : ℝ) ^ (2 * p) * (2 * Real.log n) := by gcongr
    _ = (n : ℝ) ^ (2 * p) * (2 * C * Real.log n) := by ring
    _ < (n : ℝ) ^ (2 * p) * (n : ℝ) ^ (δ - 2 * p) :=
      mul_lt_mul_of_pos_left hlog (Real.rpow_pos_of_pos hnpos _)
    _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hnpos]; congr 1; ring

/-- No exact and degree-`n` border circuit sizes can satisfy both the
compression estimate for every fixed base and the Tree lower bound on the
same graph family. The constants and eventual thresholds may depend on the
base. -/
theorem grid_circuit_size_bounds_incompatible (N exactSize borderSize : ℕ → ℕ)
    (hgrid : ∀ᶠ n : ℕ in atTop, 0 < N n ∧ (N n : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n)
    (hborder : ∀ᶠ n : ℕ in atTop, borderSize n ≤ exactSize n)
    (hupper : ∀ a : ℕ, 2 ≤ a → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (exactSize n : ℝ) ≤ (2 : ℝ) ^ (C * (N n : ℝ) ^ Real.logb a 10 * Real.log (2 * N n)))
    {δ : ℝ} (hδ : 0 < δ)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ δ) ≤ (borderSize n : ℝ)) :
    False := by
  obtain ⟨a, ha, hgap⟩ := exists_base_two_logb_ten_lt hδ
  obtain ⟨C, hC, hsize⟩ := hupper a ha
  have ha' : (1 : ℝ) < a := by exact_mod_cast Nat.lt_of_succ_le ha
  have hne := eventually_grid_exponent_lt (Real.logb_nonneg ha' (by norm_num)) hgap hC hgrid
  obtain ⟨n, hn, hl, hb, hu⟩ := (hne.and (hlower.and (hborder.and hsize))).exists
  have hbe : (borderSize n : ℝ) ≤ (exactSize n : ℝ) := by exact_mod_cast hb
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hn).not_ge
    (hl.trans (hbe.trans hu))

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ProjectionGrowth.lean
section

/-! # Transfer of a border-size exponent through polynomial padding

These are the numerical estimates in the projection to the universal polynomial
at the end of the characteristic-wise alternative. With padding `N ≥ A * n ^ b`,
a quadratic homogeneous-specialization overhead preserves every positive
exponent below `ε / b`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

/-- The source size chosen by inverting the real polynomial padding bound and rounding down. -/
noncomputable def paddingIndex {A b : ℝ} (N : ℕ) : ℕ := ⌊((N : ℝ) / A) ^ (1 / b)⌋₊

/-- The selected source sizes tend to infinity with the padded size. -/
theorem paddingIndex_tendsto {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    Tendsto (paddingIndex (A := A) (b := b)) atTop atTop := by
  unfold paddingIndex
  apply tendsto_nat_floor_atTop.comp
  exact (tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hA)

/-- The selected source size fits the prescribed target size, including at zero. -/
theorem paddingIndex_bound {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (N : ℕ) :
    A * (paddingIndex (A := A) (b := b) N : ℝ) ^ b ≤ N := by
  unfold paddingIndex
  have hbase : 0 ≤ (N : ℝ) / A := by positivity
  have hp := Real.rpow_le_rpow (by positivity) (Nat.floor_le (Real.rpow_nonneg hbase (1 / b))) hb.le
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hb.ne', Real.rpow_one] at hp
  exact (le_div_iff₀ hA).mp hp |>.trans_eq' (mul_comm _ _)

private theorem floor_scale_growth {A b ε ε' : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hε : 0 < ε) (hgap : ε' < ε / b) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ε' ≤ (⌊((N : ℝ) / A) ^ (1 / b)⌋₊ : ℝ) ^ ε := by
  let K := A ^ (ε / b) * (2 : ℝ) ^ ε
  have hK : 0 < K := by dsimp [K]; positivity
  have hg : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (ε / b - ε')) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun N : ℕ ↦ ((N : ℝ) / A) ^ (1 / b)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hA)
  filter_upwards [hg.eventually_ge_atTop (c * K), hx.eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hlarge hxlarge hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbase : 0 ≤ (N : ℝ) / A := by positivity
  change c * K ≤ (N : ℝ) ^ (ε / b - ε') at hlarge
  rw [Real.rpow_sub hpos] at hlarge
  have hmain := (le_div_iff₀ (Real.rpow_pos_of_pos hpos ε')).mp hlarge
  calc
    c * (N : ℝ) ^ ε' ≤ (N : ℝ) ^ (ε / b) / K := by
      apply (le_div_iff₀ hK).mpr
      simpa [mul_right_comm] using hmain
    _ = (((N : ℝ) / A) ^ (1 / b) / 2) ^ ε := by
      rw [Real.div_rpow (Real.rpow_nonneg hbase _) (by norm_num), ← Real.rpow_mul hbase,
        show (1 / b) * ε = ε / b by ring, Real.div_rpow hpos.le hA.le]
      exact (div_div _ _ _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      have hf := Nat.sub_one_lt_floor (((N : ℝ) / A) ^ (1 / b))
      change 2 ≤ ((N : ℝ) / A) ^ (1 / b) at hxlarge
      linarith

private theorem eventually_poly_overhead_le {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, C * ((N : ℝ) + 1) ^ 2 ≤ 2 ^ ((N : ℝ) ^ r) := by
  have hT := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_rpow_exp_pos_mul_atTop (2 / r) (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hT
  have hbound := hsmall.bound (show 0 < (4 * C)⁻¹ by positivity)
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpow : ((N : ℝ) ^ r) ^ (2 / r) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hr.ne', Real.rpow_two]
  change ‖((N : ℝ) ^ r) ^ (2 / r)‖ ≤ (4 * C)⁻¹ * ‖Real.exp (Real.log 2 * (N : ℝ) ^ r)‖ at hN
  rw [hpow, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hN
  have hmul : 4 * C * (N : ℝ) ^ 2 ≤ 2 ^ ((N : ℝ) ^ r) := by
    calc
      _ ≤ (4 * C) * ((4 * C)⁻¹ * 2 ^ ((N : ℝ) ^ r)) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by field_simp
  calc
    C * ((N : ℝ) + 1) ^ 2 ≤ C * ((N : ℝ) + N) ^ 2 := by gcongr
    _ = 4 * C * (N : ℝ) ^ 2 := by ring
    _ ≤ _ := hmul

/-- Absorb the quadratic cost of homogeneous specialization once the exponent
at the source size dominates the exponent sought at the padded size. -/
private theorem eventually_le_of_projected_bound {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    {e s : ℕ → ℝ} (hlarge : ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ) ^ r ≤ e N)
    (hproj : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (e N) ≤ C * ((N : ℝ) + 1) ^ 2 * (1 + s N)) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ r) ≤ s N := by
  filter_upwards [eventually_poly_overhead_le hC hr, hlarge, hproj, eventually_ge_atTop 1] with
    N hpoly hlarge hproj hN1
  let a : ℝ := (N : ℝ) ^ r
  have ha : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hN1) hr.le
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h2a : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha'.le
  have hcost : 0 < C * ((N : ℝ) + 1) ^ 2 := by positivity
  by_contra! hsmall
  have hlt : (2 : ℝ) ^ (e N) < 2 ^ (3 * a) := calc
    _ ≤ _ := hproj
    _ < C * ((N : ℝ) + 1) ^ 2 * (1 + 2 ^ a) := by gcongr
    _ ≤ 2 ^ a * (1 + 2 ^ a) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ ≤ 2 ^ a * ((2 : ℝ) * 2 ^ a) := by gcongr; linarith
    _ = (2 : ℝ) ^ (a + 1 + a) := by rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hle : (2 : ℝ) ^ (3 * a) ≤ 2 ^ (e N) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by change 4 * a ≤ e N at hlarge; linarith)
  exact (not_lt_of_ge hle) hlt

/-- The transfer only needs a projection from the one source size selected for each
target. Projections from every smaller source size may belong to different targets. -/
theorem borderSize_lower_of_indexed_padding {source target : ℕ → ℕ} {A b C ε ε' : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hC : 0 < C) (hε : 0 < ε)
    (hε' : 0 < ε') (hgap : ε' < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ source n)
    (hprojection : ∀ᶠ N : ℕ in atTop, (source (paddingIndex (A := A) (b := b) N) : ℝ) ≤
      C * ((N : ℝ) + 1) ^ 2 * (1 + (target N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ ε') ≤ target N := by
  apply eventually_le_of_projected_bound hC hε' (floor_scale_growth hA hb hε hgap 4)
  filter_upwards [(paddingIndex_tendsto hA hb).eventually hlower, hprojection] with N hN hp
  exact hN.trans hp

/-- A stretched exponential lower bound for the source degree-component border
size transfers to the target as soon as padding supplies the paper's quadratic
specialization inequality. The exponent may be any `0 < ε' < ε / b`. -/
theorem borderSize_lower_of_polynomial_padding {source target : ℕ → ℕ} {A b C ε ε' : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hC : 0 < C) (hε : 0 < ε)
    (hε' : 0 < ε') (hgap : ε' < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ source n)
    (hprojection : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, A * (n : ℝ) ^ b ≤ N →
      (source n : ℝ) ≤ C * ((N : ℝ) + 1) ^ 2 * (1 + (target N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ ε') ≤ target N := by
  apply borderSize_lower_of_indexed_padding hA hb hC hε hε' hgap hlower
  exact hprojection.mono fun N hp ↦ hp _ (paddingIndex_bound hA hb N)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedMachine/SignedTableauExecution.lean
section

/-! # Local execution rules for the clocked signed computation tableau

One bit is available at every clock tick. Forced ticks require a zero bit.
Padding a halted computation by zero bits gives exactly one assignment per
halting path, including when both successors of a branch coincide. Tape cells
are addressed relative to their current head, so a step reads three adjacent
columns of the preceding tape row.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedMachine

/-- The offset of the new head from the old one. -/
def Direction.offset : Direction → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- The symbol at any relative position, including unvisited blank cells. -/
def Tape.atCell (t : Tape) : ℤ → Symbol
  | .ofNat 0 => t.head
  | .ofNat (n+1) => t.right.getD n .blank
  | .negSucc n => t.left.getD n .blank

@[simp] theorem Tape.atCell_zero (t : Tape) : t.atCell 0 = t.head := rfl

private def shiftCell : Direction → ℤ → ℤ
  | .stay, i => i
  | .left, .ofNat 0 => .negSucc 0
  | .left, .ofNat (n+1) => .ofNat n
  | .left, .negSucc n => .negSucc (n+1)
  | .right, .ofNat n => .ofNat (n+1)
  | .right, .negSucc 0 => .ofNat 0
  | .right, .negSucc (n+1) => .negSucc n

private theorem shiftCell_eq (d : Direction) (i : ℤ) : shiftCell d i = i + d.offset := by
  cases d <;> cases i with
  | ofNat n => cases n <;> simp [shiftCell, Direction.offset]
  | negSucc n => cases n <;> simp [shiftCell, Direction.offset] <;> omega

/-- Every new cell is copied from the cell offset by the head move. -/
theorem Tape.atCell_move (t : Tape) (d : Direction) (i : ℤ) :
    (t.move d).atCell i = t.atCell (i + d.offset) := by
  rw [← shiftCell_eq]
  obtain ⟨l, h, r⟩ := t
  cases d <;> cases i with
  | ofNat n =>
    cases n with
    | zero => cases l <;> cases r <;> rfl
    | succ n => cases n <;> cases l <;> cases r <;> simp only [shiftCell, Tape.move, Tape.atCell] <;> simp
  | negSucc n => cases n <;> cases l <;> cases r <;> simp only [shiftCell, Tape.move, Tape.atCell] <;> simp

/-- A work tape performs the indicated write at the old head only. -/
theorem Tape.atCell_writeMove (t : Tape) (s : Symbol) (d : Direction) (i : ℤ) :
    (t.writeMove (s,d)).atCell i =
      if i + d.offset = 0 then s else t.atCell (i + d.offset) := by
  rw [Tape.writeMove, Tape.atCell_move]
  generalize i + d.offset = j
  cases j with
  | ofNat k => cases k <;> rfl
  | negSucc k => rfl

/-- A deterministic tick of the tableau, given the bit chosen for this time. -/
def tableauStep {C : Type*} (next : C → Outcome C) (bit : Bool) : Output ⊕ C → Output ⊕ C
  | .inl out => .inl (if bit then .zero else out)
  | .inr c =>
    match next c with
    | .fail => .inl .zero
    | .halt out => .inl (if bit then .zero else out)
    | .step y => if bit then .inl .zero else .inr y
    | .branch a b => .inr (if bit then b else a)

/-- Read the bits of a fixed-length tableau in chronological order. -/
def tableauOutput {C : Type*} (next : C → Outcome C) :
    (fuel : ℕ) → (Fin fuel → Bool) → Output ⊕ C → Output
  | 0, _, c => c.elim id fun _ => .zero
  | n+1, bits, c => tableauOutput next n (Fin.tail bits) (tableauStep next (bits 0) c)

/-- Summing the unique padded presentations of all runs gives the original
clocked signed path sum on a live configuration, and the sign on a halted one. -/
theorem sum_tableauOutput {C : Type*} (next : C → Outcome C) (fuel : ℕ) (c : Output ⊕ C) :
    ∑ bits : Fin fuel → Bool, (tableauOutput next fuel bits c).value =
      c.elim Output.value (run next fuel) := by
  induction fuel generalizing c with
  | zero =>
    cases c <;> simp [tableauOutput, run, Output.value]
  | succ n ih =>
    let e := Fin.consEquiv fun _ : Fin (n+1) => Bool
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ tail : Fin n → Bool, (tableauOutput next n tail (tableauStep next true c)).value) +
      (∑ tail : Fin n → Bool, (tableauOutput next n tail (tableauStep next false c)).value) = _
    rw [ih, ih]
    rcases c with o | c
    · simp [tableauStep, Output.value]
    · cases h : next c <;> simp [tableauStep, run, h, Output.value, add_comm]

end SignedMachine

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedTapeWindow.lean
section

/-! # Finite rows of the signed computation tableau

A row with `r` steps remaining records a radius-`r` window about each
head. The next row reads only positions present in the previous one.
A transitioned work tape writes at the old head before it moves.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine

abbrev Cell (r : ℕ) := Fin (2*r+1)

/-- Position relative to the head in a row of radius `r`. -/
def Cell.position {r : ℕ} (i : Cell r) : ℤ := (i.val : ℤ) - r

def Cell.center (r : ℕ) : Cell r := ⟨r, by omega⟩

@[simp] theorem Cell.position_center (r : ℕ) : (Cell.center r).position = 0 := by
  simp [Cell.center, Cell.position]

/-- Static wire address for a cell of the next (narrower) tape row. -/
def Cell.previous {r : ℕ} (d : Direction) (i : Cell r) : Cell (r+1) :=
  match d with
  | .left => ⟨i.val, by omega⟩
  | .stay => ⟨i.val+1, by omega⟩
  | .right => ⟨i.val+2, by omega⟩

@[simp] theorem Cell.position_previous {r : ℕ} (d : Direction) (i : Cell r) :
    (Cell.previous d i).position = i.position + d.offset := by
  cases d <;> simp [Cell.previous, Cell.position, Direction.offset] <;> omega

/-- A bounded window on the original two-sided tape. -/
def window {r : ℕ} (t : Tape) (i : Cell r) : Symbol := t.atCell i.position

@[simp] theorem window_center (t : Tape) (r : ℕ) : window t (Cell.center r) = t.head := by
  simp [window]

theorem window_move {r : ℕ} (t : Tape) (d : Direction) (i : Cell r) :
    window (t.move d) i = window t (Cell.previous d i) := by
  simp [window, Tape.atCell_move]

theorem window_writeMove {r : ℕ} (t : Tape) (s : Symbol) (d : Direction) (i : Cell r) :
    window (t.writeMove (s,d)) i =
      if (Cell.previous d i).position = 0 then s else window t (Cell.previous d i) := by
  simp [window, Tape.atCell_writeMove]

/-- The unary input at relative column `z` is a statically addressed bit,
or a blank outside the supplied input. -/
def initialSymbol {n : ℕ} (x : Fin n → Bool) (z : ℤ) : Symbol :=
  if hz : 0 ≤ z ∧ z.toNat < n then (if x ⟨z.toNat,hz.2⟩ then .one else .zero) else .blank

theorem initialSymbol_eq {n : ℕ} (p : Program) (x : Fin n → Bool) (z : ℤ) :
    ((p.initial (List.ofFn x)).inputTape).atCell z = initialSymbol x z := by
  cases z with
  | ofNat k =>
    cases k with
    | zero =>
      cases n with
      | zero => simp [Program.initial, Tape.atCell, initialSymbol]
      | succ n => simp [Program.initial, Tape.atCell, initialSymbol, List.ofFn_succ]
    | succ k =>
      by_cases hk : k+1 < n
      · simp [Program.initial, Tape.atCell, initialSymbol, hk, show ¬ ((k : ℤ)+1 < 0) by omega]
      · simp [Program.initial, Tape.atCell, initialSymbol, hk]
  | negSucc k => simp [Program.initial, Tape.atCell, initialSymbol]

/-- Those cells of a live or halted configuration which can still affect its output. -/
@[ext] structure Frame (n r : ℕ) where
  control : Output ⊕ ℕ
  cells : Option (Fin n) → Cell r → Symbol

def Frame.halted (n r : ℕ) (o : Output) : Frame n r :=
  ⟨.inl o, fun _ _ => .blank⟩

def Frame.ofConfig {n r : ℕ} (c : Config) : Frame n r :=
  ⟨.inr c.state, fun tape i =>
    match tape with
    | none => window c.inputTape i
    | some j => window (c.work.getD j.val Tape.blank) i⟩

def Frame.ofState {n r : ℕ} : Output ⊕ Config → Frame n r :=
  Sum.elim (Frame.halted n r) Frame.ofConfig

def Frame.initial {n r : ℕ} (x : Fin n → Bool) : Frame n r :=
  ⟨.inr 0, fun tape i => match tape with
    | none => initialSymbol x i.position
    | some _ => .blank⟩

@[simp] private theorem blank_atCell (z : ℤ) : Tape.blank.atCell z = .blank := by
  cases z with
  | ofNat k => cases k <;> rfl
  | negSucc k => rfl

theorem Frame.initial_eq {n r : ℕ} (p : Program) (x : Fin n → Bool) :
    Frame.initial (r := r) x = Frame.ofConfig (p.initial (List.ofFn x)) := by
  refine Frame.ext ?_ ?_
  · rfl
  funext t i
  cases t with
  | none => exact (initialSymbol_eq p x _).symm
  | some j =>
    by_cases hj : j.val < p.workTapes <;> simp [Frame.initial, Frame.ofConfig, Program.initial,
      List.getD, List.getElem?_replicate, hj, window]

/-- The successor row, given the instruction's read-only move and work-tape writes. -/
def Frame.advance {n r : ℕ} (f : Frame n (r+1)) (tr : Transition) : Frame n r where
  control := .inr tr.state
  cells tape i := match tape with
    | none => f.cells none (Cell.previous tr.inputMove i)
    | some j => match tr.workMoves[j.val]? with
      | none => .blank
      | some (s,d) => if (Cell.previous d i).position = 0 then s
        else f.cells (some j) (Cell.previous d i)

/-- The next row of the finite tableau agrees cellwise with a machine transition. -/
theorem Frame.advance_eq {n r : ℕ} {c c' : Config} {tr : Transition}
    (h : c.advance tr = some c') :
    (Frame.ofConfig (n := n) (r := r+1) c).advance tr = Frame.ofConfig c' := by
  unfold Config.advance at h
  split at h
  next hlen =>
    cases h
    refine Frame.ext ?_ ?_
    · rfl
    funext t i
    cases t with
    | none => exact (window_move ..).symm
    | some j =>
      by_cases hj : j.val < tr.workMoves.length
      · have hjc : j.val < c.work.length := by omega
        simp [Frame.ofConfig, Frame.advance, List.getD, hjc, hlen]
        exact (by simpa using (window_writeMove (c.work[j.val]) (tr.workMoves[j.val].1)
          (tr.workMoves[j.val].2) i).symm)
      · have hjc : ¬ j.val < c.work.length := by omega
        simp [Frame.ofConfig, Frame.advance, List.getD, hjc, hlen, window]
  next => contradiction

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedFrameStep.lean
section

/-! # Correctness of a bounded tape-window computation

The lookup reads just the central symbol of each active tape. Its selected
action, the next guess bit and a three-column stencil determine the next row.
The projected configuration agrees with the actual signed machine at every
tick of the original clock.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine

def Frame.lookup {n r : ℕ} (t : Table n) (f : Frame n r) (state : ℕ) : Option Rule :=
  t.program.table.find? fun row =>
    row.state == state && row.inputSymbol == f.cells none (Cell.center r) &&
    row.workSymbols == activeList t.tapes (fun j => f.cells (some j) (Cell.center r))

theorem active_heads {n r : ℕ} (t : Table n) (c : Config) (hc : c.work.length = t.tapes.val) :
    activeList t.tapes (fun j => (Frame.ofConfig (n := n) (r := r) c).cells (some j) (Cell.center r)) =
      c.work.map Tape.head := by
  apply List.ext_getElem
  · simp [activeList, hc]
  · intro j hj hk
    have h : j < c.work.length := by simpa using hk
    simp [activeList, Frame.ofConfig, List.getD, List.getElem?_eq_getElem h]

/-- Interpreting the selected action on the new row, including failure and
the forced zero bit for a deterministic tick. -/
def Frame.applyAction {n r : ℕ} (f : Frame n (r+1)) (bit : Bool) : Option Action → Frame n r
  | none => Frame.halted n r .zero
  | some (.halt o) => Frame.halted n r (if bit then .zero else o)
  | some (.step tr) => if bit then Frame.halted n r .zero else f.advance tr
  | some (.branch a b) => f.advance (if bit then b else a)

def Frame.tick {n r : ℕ} (t : Table n) (bit : Bool) (f : Frame n (r+1)) : Frame n r :=
  match f.control with
  | .inl o => Frame.halted _ _ (if bit then .zero else o)
  | .inr q => f.applyAction bit ((f.lookup t q).map Rule.action)

private theorem table_actionArity {n : ℕ} (t : Table n) (a : Action)
    (ha : ∃ row ∈ t.program.table, row.action = a) : ProgramCode.ActionArity t.tapes.val a := by
  obtain ⟨row, hr, rfl⟩ := ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  dsimp only [Row.rule]
  unfold Row.action
  split
  · trivial
  · split <;> simp [ProgramCode.ActionArity, Move.transition, activeList]

/-- The number of work tapes stays equal to the arity stored in the table. -/
def validState {n : ℕ} (t : Table n) : Output ⊕ Config → Prop :=
  Sum.elim (fun _ => True) (fun c => c.work.length = t.tapes.val)

private theorem advance_exists {n : ℕ} (t : Table n) {tr : Transition} {c : Config}
    (hc : c.work.length = t.tapes.val) (ht : tr.workMoves.length = t.tapes.val) :
    ∃ c', c.advance tr = some c' ∧ c'.work.length = t.tapes.val := by
  simp [Config.advance, hc, ht]

/-- A tick on finite windows agrees with one step of the original machine,
and the successor retains the tape arity invariant. -/
theorem Frame.tick_correct {n r : ℕ} (t : Table n) (bit : Bool) (u : Output ⊕ Config)
    (hu : validState t u) :
    (Frame.ofState (n := n) (r := r+1) u).tick t bit =
        Frame.ofState (tableauStep t.program.next bit u) ∧
      validState t (tableauStep t.program.next bit u) := by
  rcases u with o | c
  · exact ⟨rfl, trivial⟩
  change c.work.length = t.tapes.val at hu
  let pred (row : Rule) := row.state == c.state && row.inputSymbol == c.inputTape.head &&
    row.workSymbols == c.work.map Tape.head
  have he : (Frame.ofConfig (n := n) (r := r+1) c).lookup t c.state = t.program.table.find? pred := by
    simp [Frame.lookup, Frame.ofConfig, pred, ← active_heads (r := r+1) t c hu]
  change (Frame.ofConfig c).applyAction bit (((Frame.ofConfig c).lookup t c.state).map Rule.action) = _ ∧ _
  rw [he]
  simp only [tableauStep, Program.next]
  have hp : (fun row : Rule => row.state == c.state && row.inputSymbol == c.inputTape.head &&
      row.workSymbols == c.work.map Tape.head) = pred := rfl
  rw [hp]
  cases h : t.program.table.find? pred with
  | none => exact ⟨rfl, trivial⟩
  | some row =>
    have ha := table_actionArity t row.action ⟨row, List.mem_of_find?_eq_some h, rfl⟩
    cases hr : row.action with
    | halt o =>
      simp [hr, Frame.applyAction, Frame.ofState, validState]
    | step tr =>
      obtain ⟨c', hc', hn⟩ := advance_exists t hu (hr ▸ ha)
      cases bit <;> simp [hr, hc', Frame.applyAction, Frame.ofState, validState, hn,
        Frame.advance_eq hc']
    | branch a b =>
      rw [hr] at ha
      obtain ⟨ca, hca, hna⟩ := advance_exists t hu ha.1
      obtain ⟨cb, hcb, hnb⟩ := advance_exists t hu ha.2
      cases bit <;> simp [hr, hca, hcb, Frame.applyAction, Frame.ofState, validState,
        hna, hnb, Frame.advance_eq hca, Frame.advance_eq hcb]

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedFrameRun.lean
section

/-! # Signed path counts from bounded computation rows

For each fixed bit string, projecting an actual machine run onto tape windows
commutes with every tick. Summing the final signed outputs after exactly the
universal clock length gives the prescribed integer coefficient.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine

/-- Only states named by the program or a halting output are reachable. -/
def Frame.bounded {n r : ℕ} (f : Frame n r) : Prop := f.control.elim (fun _ => True) (· ≤ n)

theorem Frame.bounded_initial {n r : ℕ} (x : Fin n → Bool) : (Frame.initial (r := r) x).bounded :=
  Nat.zero_le _

theorem Frame.bounded_tick {n r : ℕ} (t : Table n) (bit : Bool) (f : Frame n (r+1)) :
    (f.tick t bit).bounded := by
  unfold Frame.tick
  split
  · trivial
  next q _ =>
    cases h : f.lookup t q with
    | none => trivial
    | some row =>
      have hr : row ∈ t.program.table := List.mem_of_find?_eq_some h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      dsimp only [Row.rule, Option.map_some]
      unfold Row.action
      split
      · trivial
      · split
        · cases bit <;> simp [Frame.applyAction, Frame.bounded, Frame.advance, Frame.halted,
            Move.transition]
          exact Nat.le_of_lt_succ (Fin.isLt _)
        · cases bit <;> simp [Frame.applyAction, Frame.bounded, Frame.advance, Move.transition] <;>
            exact Nat.le_of_lt_succ (Fin.isLt _)

/-- All `r` guesses are assigned in chronological order on the decreasing windows. -/
def Frame.run {n : ℕ} (t : Table n) :
    (r : ℕ) → (Fin r → Bool) → Frame n r → Frame n 0
  | 0, _, f => f
  | r+1, b, f => Frame.run t r (Fin.tail b) (f.tick t (b 0))

def Frame.output {n r : ℕ} (f : Frame n r) : Output := f.control.elim id fun _ => .zero

/-- Reading the final row gives precisely the output of the complete machine run. -/
theorem Frame.run_correct {n : ℕ} (t : Table n) (r : ℕ) (b : Fin r → Bool)
    (u : Output ⊕ Config) (hu : validState t u) :
    (Frame.run t r b (Frame.ofState u)).output = tableauOutput t.program.next r b u := by
  induction r generalizing u with
  | zero => cases u <;> rfl
  | succ r ih =>
    obtain ⟨hs,hv⟩ := Frame.tick_correct (r := r) t (b 0) u hu
    rw [Frame.run, hs, tableauOutput, ih _ _ hv]

/-- The sum over a parsed table's executions is the signed coefficient of the
actual witness polynomial at this input. -/
theorem sum_run_eq_signedWitness {n : ℕ} (t : Table n) (x : Fin n → Bool)
    (h : ProgramCode.decode (List.ofFn x) = some t.program) :
    (∑ b : Fin (n^100) → Bool,
      (Frame.run t (n^100) b (Frame.initial x)).output.value) = signedWitness x := by
  let u : Output ⊕ Config := .inr (t.program.initial (List.ofFn x))
  have hu : validState t u := by simp [u, validState, Program.initial, Table.program]
  have hit (b : Fin (n^100) → Bool) : (Frame.run t (n^100) b (Frame.initial x)).output =
      tableauOutput t.program.next (n^100) b u := by
    rw [Frame.initial_eq t.program x]
    exact Frame.run_correct t _ b u hu
  simp only [hit, sum_tableauOutput, u, Sum.elim_inr, signedWitness, h]
  rfl

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarNamingCertificates.lean
section

/-! # Unique locally certified vertex names

These are the tree-based records in the proof of the map-labels lemma. The
numbered ports determine the parent map from reported distances alone, so
the size and preorder tests can use the children recognized at each vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*} (G : PortGraph V E) (r : V)

/-- Reachability in a rooted port graph gives connectivity of its underlying
simple graph. Loop steps in a walk can be discarded. -/
theorem underlying_connected_of_connectedFrom (h : G.ConnectedFrom r) :
    (underlying G.tail G.head).Connected := by
  apply (underlying G.tail G.head).connected_iff_exists_forall_reachable.mpr
  refine ⟨r, fun v => ?_⟩
  induction h v with
  | refl => exact .rfl
  | @tail x y hxy hstep ih =>
    by_cases he : x = y
    · simpa [← he] using ih
    obtain ⟨e, b, h₁, h₂⟩ := hstep
    apply ih.trans (SimpleGraph.Adj.reachable ?_)
    refine ⟨he, e, ?_⟩
    cases b with
    | false => exact Or.inl ⟨h₁, h₂⟩
    | true => exact Or.inr ⟨h₂, h₁⟩

variable [Fintype V] [DecidableEq V]
variable (portNum : (v : V) → G.Port v → ℕ) (hinj : ∀ v, Function.Injective (portNum v))

/-- The integers each vertex supplies to the tree tests. -/
structure TreeNameRecord (V : Type*) where
  distance : V → ℕ
  size : V → ℕ
  name : V → ℕ

/-- Check the distance locally, choose the least closer port, then check both
the subtree sizes and one-based preorder names by their local equations. -/
structure TreeNameChecks (rec : TreeNameRecord V) : Prop where
  distances : DistanceChecks (underlying G.tail G.head) r rec.distance
  sizes : SubtreeTotals r (canonicalParent G portNum hinj distances) (fun _ => 1) rec.size
  names : PreorderNames r (canonicalParent G portNum hinj distances)
    (canonicalSiblingSlot G portNum hinj distances) rec.size rec.name

/-- Every connected rooted port graph admits exactly one passing set of tree records. -/
theorem existsUnique_treeNameRecord (hconn : G.ConnectedFrom r) :
    ∃! rec, TreeNameChecks G r portNum hinj rec := by
  let d := fun v => (underlying G.tail G.head).dist v r
  have hd : DistanceChecks (underlying G.tail G.head) r d :=
    distanceChecks_dist (underlying_connected_of_connectedFrom G r hconn) r
  let parent := canonicalParent G portNum hinj hd
  let slot := canonicalSiblingSlot G portNum hinj hd
  have hdepth (v : V) (hv : v ≠ r) : d (parent v) < d v := canonicalParent_depth_lt _ _ _ _ v hv
  obtain ⟨size, hs, hsu⟩ := existsUnique_subtreeTotals r parent d (fun _ => 1) hdepth
  obtain ⟨name, hn, hnu⟩ := existsUnique_preorderNames r parent d slot size hdepth
  refine ⟨⟨d, size, name⟩, ⟨hd, hs, hn⟩, ?_⟩
  rintro ⟨d', size', name'⟩ ⟨h₁, h₂, h₃⟩
  obtain rfl : d' = d := h₁.eq_dist
  obtain rfl : size' = size := hsu _ h₂
  obtain rfl : name' = name := hnu _ h₃
  rfl

variable {G r portNum hinj} {rec : TreeNameRecord V} (h : TreeNameChecks G r portNum hinj rec)

include h in
theorem TreeNameChecks.size_root : rec.size r = Fintype.card V := root_subtreeSize_eq_card h.sizes

include h in
private theorem TreeNameChecks.slot_injOn (v : V) :
    Set.InjOn (canonicalSiblingSlot G portNum hinj h.distances)
      ↑(treeChildren r (canonicalParent G portNum hinj h.distances) v) := by
  intro a ha b hb he
  obtain ⟨ha₁, ha₂⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb₁, hb₂⟩ := (Finset.mem_filter.mp hb).2
  exact canonicalSiblingSlot_injective _ _ _ _ ha₁ hb₁ (ha₂.trans hb₂.symm) he

include h in
/-- The verified preorder name supplies an injective key for the patch ordering. -/
theorem TreeNameChecks.name_injective : Function.Injective rec.name :=
  preorderName_injective r _ _ _ _ h.slot_injOn h.sizes h.size_root h.names.1 h.names.2

include h in
/-- Exactly the integer names one through the vertex count occur. -/
theorem TreeNameChecks.image_names :
    Finset.univ.image rec.name = Finset.Ico 1 (1 + Fintype.card V) :=
  preorderName_image_eq r _ _ _ _ h.slot_injOn h.sizes h.size_root h.names.1 h.names.2

include h in
theorem TreeNameChecks.name_le_card (v : V) : rec.name v ≤ Fintype.card V := by
  have hv := Finset.mem_image_of_mem rec.name (Finset.mem_univ v)
  rw [h.image_names] at hv
  have := (Finset.mem_Ico.mp hv).2
  omega

include h in
theorem TreeNameChecks.distance_lt_card (hconn : G.ConnectedFrom r) (v : V) :
    rec.distance v < Fintype.card V := by
  obtain ⟨p, hp, heq⟩ :=
    (underlying_connected_of_connectedFrom G r hconn).exists_path_of_dist v r
  simpa only [h.distances.eq_dist, ← heq] using hp.length_lt

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementPartition.lean
section

/-! # Recovering an original graph by gluing its induced patches -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

noncomputable section
open scoped Classical

universe u
variable {V E J : Type u} (G : PortGraph V E) (p : V → J) [Fintype V] [Fintype E]

/-- A cut edge supplies one named stub in each of its endpoint occurrences. -/
def boundaryPairing : StubPairing (G.PatchBoundary p) where
  Wire := G.CrossEdge p
  ends :=
    { toFun := fun q => if q.2 then ⟨p (G.head q.1.1),⟨q.1,Or.inr rfl⟩⟩
        else ⟨p (G.tail q.1.1),⟨q.1,Or.inl rfl⟩⟩
      invFun := fun s => (s.2.1, if p (G.tail s.2.1.1) = s.1 then false else true)
      left_inv := by
        rintro ⟨e,(_|_)⟩ <;> simp [e.property]
      right_inv := by
        rintro ⟨j,⟨e,h⟩⟩
        rcases h with rfl | rfl <;> simp [e.property] }
  cross e := e.property

/-- The induced old patch, keeping both internal edges and all outside stubs. -/
def originalPiece (j : J) : OpenPiece (G.PatchBoundary p j) where
  Vertex := {v : V // p v = j}
  Edge := G.PatchInternal p j
  graph :=
    { tail := fun e => ⟨G.tail e.1,e.property.1⟩
      head := fun e => ⟨G.head e.1,e.property.2⟩ }
  attach s := if h : p (G.tail s.1.1) = j then ⟨G.tail s.1.1,h⟩
    else ⟨G.head s.1.1,s.property.resolve_left h⟩

def originalVertexEquiv : StubPairing.Vertex (G.originalPiece p) ≃ V :=
  Equiv.sigmaFiberEquiv p

/-- Recover the original edge name by forgetting whether this was an internal
edge or an exterior wire. -/
def originalEdgeEquiv : (G.boundaryPairing p).Edge (G.originalPiece p) ≃ E where
  toFun
    | .inl e => e.1
    | .inr ⟨_,e⟩ => e.1
  invFun e := if h : p (G.tail e) = p (G.head e) then .inr ⟨_,⟨e,rfl,h.symm⟩⟩
    else .inl ⟨e,h⟩
  left_inv := by
    rintro (⟨e,h⟩ | ⟨j,⟨e,ht,hh⟩⟩)
    · simp [h]
    · subst j
      simp [hh.symm]
  right_inv e := by by_cases h : p (G.tail e) = p (G.head e) <;> simp [h]

theorem original_incidence (e : (G.boundaryPairing p).Edge (G.originalPiece p)) (b : Bool) :
    G.originalVertexEquiv p (((G.boundaryPairing p).assemble (G.originalPiece p)).vertex e b) =
      G.vertex (G.originalEdgeEquiv p e) b := by
  rcases e with e | ⟨j,e⟩
  · cases b with
    | false =>
      change ((G.originalPiece p (p (G.tail e.1))).attach ⟨e,Or.inl rfl⟩).1 = G.tail e.1
      simp [originalPiece]
    | true =>
      change ((G.originalPiece p (p (G.head e.1))).attach ⟨e,Or.inr rfl⟩).1 = G.head e.1
      simp [originalPiece, e.property]
  · cases b <;> rfl

end
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementNewWeightPadding.lean
section

/-! # Removing the padded exterior indices after tree replacement

An exterior assignment outside the original alphabet has an illegal label at
the tail stub of some wire. The open value of its patch is zero, so the entire
product vanishes. On the remaining assignments restriction of the alphabet is
a bijection, including when there are no exterior wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical BigOperators

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J]
variable (C : StubPairing S) {R : Type*} [CommSemiring R] {q D : ℕ}

/-- Restrict the exterior state sum to the embedded original alphabet. -/
theorem sum_boundary_castLE (hq : q ≤ D) (U : (j : J) → (S j → Fin D) → R)
    (hzero : ∀ j y s, q ≤ (y s).val → U j y = 0) :
    (∑ x : C.Wire → Fin D, ∏ j, U j (fun s => x (C.ends.symm ⟨j,s⟩).1)) =
      ∑ x : C.Wire → Fin q, ∏ j, U j (fun s => (x (C.ends.symm ⟨j,s⟩).1).castLE hq) := by
  symm
  let emb (x : C.Wire → Fin q) (e : C.Wire) := (x e).castLE hq
  apply Fintype.sum_of_injective emb
  · intro x y h
    funext e
    exact Fin.castLE_injective hq (congrFun h e)
  · intro y hy
    have hex : ∃ e, q ≤ (y e).val := by
      by_contra! h
      exact hy ⟨fun e => ⟨(y e).val,h e⟩,rfl⟩
    obtain ⟨e,he⟩ := hex
    let p := C.ends (e,false)
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    apply hzero p.1 _ p.2
    simpa [p] using he
  · intro x
    rfl

/-- Replace the open evaluations by their original-alphabet values when they
agree on embedded tuples and vanish on every out-of-range tuple. -/
theorem sum_boundary_eq_original (hq : q ≤ D) (U : (j : J) → (S j → Fin D) → R)
    (V : (j : J) → (S j → Fin q) → R)
    (hzero : ∀ j y s, q ≤ (y s).val → U j y = 0)
    (hlegal : ∀ j x, U j (fun s => (x s).castLE hq) = V j x) :
    (∑ x : C.Wire → Fin D, ∏ j, U j (fun s => x (C.ends.symm ⟨j,s⟩).1)) =
      ∑ x : C.Wire → Fin q, ∏ j, V j (fun s => x (C.ends.symm ⟨j,s⟩).1) := by
  rw [C.sum_boundary_castLE hq U hzero]
  exact Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun j _ =>
    hlegal j (fun s => x (C.ends.symm ⟨j,s⟩).1)))

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

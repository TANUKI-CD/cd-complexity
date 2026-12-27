-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import OAI.LinearAlgebra.SpectralBooks.PlanarBookConstruction
import OAI.LinearAlgebra.MatrixMultiplication.Rectangular.Growth
import OAI.LinearAlgebra.SpectralBooks.AffinePatch
import OAI.LinearAlgebra.SpectralBooks.MachineLookup
import OAI.LinearAlgebra.SpectralBooks.Sector
import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.LinearAlgebra.SpectralBooks.IncrementLimit
import OAI.LinearAlgebra.SpectralBooks.PriceBlowup
import OAI.LinearAlgebra.SpectralBooks.FiniteIntervalExtension
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
import OAI.LinearAlgebra.SpectralBooks.GridCubeExtension

-- OAI/LinearAlgebra/SpectralBooks/FormalRecursion.lean
section

/-! # Formal circuit cost of powering a square rank decomposition -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation
noncomputable section

variable {F : Type*} [Field F]

private theorem formalCorrect_scalar : FormalCorrect (scalarAlgorithm F) := by
  intro i k
  fin_cases i
  fin_cases k
  change MvPolynomial.X (Sum.inl (0,0)) * MvPolynomial.X (Sum.inr (0,0)) = _
  simp

/-- Pad a program at each power to cover every positive size, retaining formal correctness. -/
private theorem squareAdmissible_of_power_costs {a : ℕ} (ha : 2 ≤ a) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      ∃ P : MatrixAlgorithm F (a ^ t) (a ^ t) (a ^ t),
        FormalCorrect P ∧ (P.cost : ℝ) ≤ C * ((a : ℝ) ^ (τ + ε)) ^ t) :
    FormalAdmissibleExponent F 1 1 1 τ := by
  intro ε hε
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C * (a : ℝ) ^ (τ + ε), by positivity, ?_⟩
  intro N hN
  have hd : wireDimension N 1 = N := by simp [wireDimension]
  rw [hd]
  obtain ⟨t, hlow, hhigh⟩ := Foundation.Arithmetic.exists_power_cover ha hN
  obtain ⟨P, hP, hcost⟩ := hbound t
  refine ⟨P.pad hlow hlow hlow, hP.pad hlow hlow hlow, ?_⟩
  rw [MatrixAlgorithm.pad_cost_eq]
  apply hcost.trans
  calc
    _ = C * ((a ^ t : ℕ) : ℝ) ^ (τ + ε) := by rw [Nat.cast_pow, Real.rpow_pow_comm ha'.le]
    _ ≤ C * ((a : ℝ) * N) ^ (τ + ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hhigh) (by linarith)) hC.le
    _ = _ := by rw [Real.mul_rpow ha'.le (Nat.cast_nonneg _)]; ring

private theorem rpow_formalOmega_le_of_block_step {n R : ℕ} (hn : 2 ≤ n)
    (hR : n * n ≤ R)
    (hstep : ∀ (m : ℕ) (P : MatrixAlgorithm F m m m), FormalCorrect P →
      ∃ Q : MatrixAlgorithm F (n*m) (n*m) (n*m), FormalCorrect Q ∧
        Q.cost ≤ R * P.cost + 6 * R * n ^ 2 * m ^ 2) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ R := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hR' : (0 : ℝ) < R := by
    exact_mod_cast (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n)).trans_le hR
  let τ := Real.logb (n : ℝ) R
  have hrate : (n : ℝ) ^ τ = R := Real.rpow_logb (by linarith) hn'.ne' hR'
  have hτ : 0 ≤ τ := Real.logb_nonneg hn' (by exact_mod_cast (show 1 ≤ R by nlinarith))
  let K := 6 * R * n ^ 2
  have powers (t : ℕ) :
      ∃ P : MatrixAlgorithm F (n ^ t) (n ^ t) (n ^ t),
        FormalCorrect P ∧ P.cost ≤ rectangularBlockCost n n R K t := by
    induction t with
    | zero =>
      simpa using (show ∃ P : MatrixAlgorithm F 1 1 1, FormalCorrect P ∧ P.cost ≤ 1 from
        ⟨scalarAlgorithm F, formalCorrect_scalar, (scalarAlgorithm_cost F).le⟩)
    | succ t ih =>
      obtain ⟨P, hP, hcost⟩ := ih
      obtain ⟨Q, hQ, hrec⟩ := hstep (n^t) P hP
      rw [pow_succ']
      refine ⟨Q, hQ, hrec.trans ?_⟩
      apply Nat.add_le_add (Nat.mul_le_mul_left R hcost)
      change K * (n ^ t) ^ 2 ≤ K * ((n*n)^t + (n^2)^t)
      rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hadm : FormalAdmissibleExponent F 1 1 1 τ := by
    apply squareAdmissible_of_power_costs hn hτ
    intro ε hε
    have hsize : ((n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ τ := by rw [hrate]; exact_mod_cast hR
    obtain ⟨C, hC, hCbound⟩ := rectangularBlockCost_bound (b := n) (R := R) (K := K) hn hε
      hrate.ge hsize (by simpa [pow_two] using hsize)
    refine ⟨C, hC, fun t => ?_⟩
    obtain ⟨P, hP, hc⟩ := powers t
    exact ⟨P, hP, (Nat.cast_le.mpr hc).trans (hCbound t)⟩
  rw [← hrate]
  apply Real.rpow_le_rpow_of_exponent_le hn'.le
  exact csInf_le (s := {σ : ℝ | FormalAdmissibleExponent F 1 1 1 σ})
    ⟨loads 1 1 1 0, fun _ h => h.load_le 0⟩ hadm

/-- A fixed square rank decomposition bounds the formal arithmetic exponent
over an arbitrary field, including finite fields. -/
theorem rpow_formalOmega_le_tensorRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ tensorRank (matrixTensor F n n n) := by
  apply rpow_formalOmega_le_of_block_step hn
  · exact (le_max_left _ _).trans (matrix_flattening_le_tensorRank F (by omega) (by omega) (by omega))
  · exact fun _ P hP => square_formal_block_step (rankAtMost_tensorRank _) P hP

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SquareExponent.lean
section

/-! # Tensor powers and the square arithmetic exponent -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation Filter
open scoped Topology

noncomputable section

/-- Polynomial rank growth at unit wire weights bounds the asymptotic rank of
each fixed square format, after taking roots along tensor powers. -/
theorem square_asymptoticRank_le_of_rank_growth (F : Type*) [Field F] {n : ℕ} (hn : 0 < n)
    {ω : ℝ} (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N 1) (wireDimension N 1) (wireDimension N 1)) : ℝ)
        ≤ C * (N : ℝ) ^ (ω + ε)) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ ω := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hcont : Continuous fun ε : ℝ => (n : ℝ) ^ (ω + ε) :=
    (Real.continuous_const_rpow hn').comp (continuous_const.add continuous_id)
  have hlim : Tendsto (fun ε : ℝ => (n : ℝ) ^ (ω + ε)) (𝓝[>] 0) (𝓝 ((n : ℝ) ^ ω)) := by
    simpa using (hcont.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨C, hC, hbound⟩ := hgrowth ε hε
  let r := (n : ℝ) ^ (ω + ε)
  have wd (N : ℕ) : wireDimension N 1 = N := by simp [wireDimension]
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hroot : Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (Real.continuousAt_const_rpow (a := C) (b := 0) hC.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root _)
    (show Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹) * r) atTop (𝓝 r) by simpa using hroot.mul_const r)
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  have hg : (tensorRank (Tensor.power (matrixTensor F n n n) k) : ℝ) ≤ C * r ^ k := by
    rw [tensorRank_matrixTensor_power]
    have hb := hbound (n ^ k) (Nat.one_le_pow _ _ hn)
    rw [wd] at hb
    simpa only [Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm (k : ℝ), Real.rpow_mul_natCast
      (Nat.cast_nonneg n)] using hb
  calc
    _ ≤ (C * r ^ k) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hg (by positivity)
    _ = _ := by rw [Real.mul_rpow hC.le (pow_nonneg hr _), Real.pow_rpow_inv_natCast hr hk]

/-- Formal square circuits bound asymptotic rank over their ground field. -/
theorem square_asymptoticRank_le_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ formalOmega F 1 1 1 :=
  square_asymptoticRank_le_of_rank_growth F hn
    (formalOmega_admissible F (by norm_num) (by norm_num) (by norm_num)).rank_growth

/-- A uniform bound on the exponent from each finite square rank formula also holds
for the asymptotic rank, by applying it at each power of the fixed order. -/
theorem rpow_formalOmega_le_asymptoticRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ asymptoticRank (matrixTensor F n n n) := by
  apply le_ciInf
  intro k
  rw [tensorRank_matrixTensor_power]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (show 0 < (k : ℝ) + 1 by positivity)).mpr
  rw [← Nat.cast_succ, Real.rpow_natCast, Real.rpow_pow_comm (Nat.cast_nonneg n), ← Nat.cast_pow]
  apply rpow_formalOmega_le_tensorRank
  exact hn.trans (le_self_pow (by omega) (by omega))

/-- At every square order at least two, asymptotic rank equals the order
raised to the formal arithmetic exponent over the same field. -/
theorem square_asymptoticRank_eq_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    asymptoticRank (matrixTensor F n n n) = (n : ℝ) ^ formalOmega F 1 1 1 :=
  le_antisymm (square_asymptoticRank_le_rpow_formalOmega F (by omega))
    (rpow_formalOmega_le_asymptoticRank F hn)

/-- The square arithmetic exponent, defined by formal identities, depends only
on the characteristic of the field. -/
theorem formalOmega_square_eq_of_ringChar_eq (F E : Type*) [Field F] [Field E]
    (hchar : ringChar F = ringChar E) : formalOmega F 1 1 1 = formalOmega E 1 1 1 := by
  have h := asymptoticRank_matrixTensor_eq_of_ringChar_eq F E hchar 2 2 2
  rw [square_asymptoticRank_eq_rpow_formalOmega F (by decide),
      square_asymptoticRank_eq_rpow_formalOmega E (by decide)] at h
  exact (Real.rpow_right_inj (by norm_num) (by norm_num)).mp h

/-- The finite asymptotic-rank radical inequality at order two alone would force
the superquadratic arithmetic lower bound over the same field. -/
theorem formalOmega_square_lower_bound_of_order_two (F : Type*) [Field F]
    (h : RadicalTest (fun _ => 2) (Real.logb 2 (asymptoticRank (matrixTensor F 2 2 2)))) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 := by
  rw [square_asymptoticRank_eq_rpow_formalOmega F (by decide), Nat.cast_ofNat,
    Real.logb_rpow (by norm_num) (by norm_num)] at h
  exact square_lower_bound h

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DivisionExponent.lean
section

/-! # The lower bound for circuits allowing division

For quotient gates, rank is controlled after extending scalars to the
algebraic closure. The finite rank bound there can therefore be used for
circuits defined over the original ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

/-- Admissible arithmetic exponents when division by nonzero rational functions is allowed. -/
def DivisionAdmissibleExponent (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : RationalMatrixAlgorithm F (wireDimension N w31) (wireDimension N w12) (wireDimension N w23),
      P.Correct ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- The arithmetic exponent with division gates. -/
def divisionOmega (F : Type*) [Field F] (w12 w23 w31 : ℝ) : ℝ :=
  sInf {τ : ℝ | DivisionAdmissibleExponent F w12 w23 w31 τ}

theorem FormalAdmissibleExponent.toDivision {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) :
    DivisionAdmissibleExponent F w12 w23 w31 τ := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hτ ε hε
  refine ⟨C, hC, fun N hN => ?_⟩
  obtain ⟨P, hP, hcost⟩ := hbound N hN
  exact ⟨.ofDivisionFree P, RationalMatrixAlgorithm.correct_ofDivisionFree hP, by simpa using hcost⟩

section RankBound

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (tensorRank (matrixTensor (AlgebraicClosure F) x y z))))

theorem DivisionAdmissibleExponent.rank_growth {w12 w23 w31 τ : ℝ}
    (hτ : DivisionAdmissibleExponent F w12 w23 w31 τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor (AlgebraicClosure F) (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε) := by
  obtain ⟨C, hC, hc⟩ := hτ ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN
  obtain ⟨P, hP, hPCost⟩ := hc N hN
  calc
    _ ≤ (2 : ℝ) * P.cost := by exact_mod_cast algebraicClosure_rank_le_twice_cost hP
    _ ≤ 2 * (C * (N : ℝ) ^ (τ + ε)) := by linarith only [hPCost]
    _ = _ := by ring

include hfinite

/-- The rectangular radical test for division circuits follows from the finite rank bound
over the algebraic closure. -/
theorem divisionOmega_radicalTest_of_rank_bound {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    RadicalTest (loads w12 w23 w31) (divisionOmega F w12 w23 w31) := by
  apply radicalTest_sInf_of_matrix_rank_growth hfinite h12 h23 h31
    (S := {τ | DivisionAdmissibleExponent F w12 w23 w31 τ})
    ⟨_, (formalAdmissibleExponent_naive F h12 h23 h31).toDivision⟩
  exact fun _ hτ => DivisionAdmissibleExponent.rank_growth hτ

theorem divisionOmega_square_lower_bound_of_rank_bound :
    3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  apply square_lower_bound
  simpa only [unit_weight_loads] using divisionOmega_radicalTest_of_rank_bound hfinite
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)

end RankBound

/-- Division by nonzero rational functions does not change the square arithmetic
exponent over any field. A quotient circuit controls rank over the algebraic
closure. Tensor powers recover the ground-field exponent from that rank bound. -/
theorem divisionOmega_square_eq_formalOmega (F : Type*) [Field F] :
    divisionOmega F 1 1 1 = formalOmega F 1 1 1 := by
  let S := {τ : ℝ | DivisionAdmissibleExponent F 1 1 1 τ}
  have hω : DivisionAdmissibleExponent F 1 1 1 (formalOmega F 1 1 1) :=
    (formalOmega_admissible F (by norm_num) (by norm_num) (by norm_num)).toDivision
  have hlower (τ : ℝ) (hτ : τ ∈ S) : formalOmega F 1 1 1 ≤ τ := by
    apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
    have h := square_asymptoticRank_le_of_rank_growth (AlgebraicClosure F) (n := 2)
      (by decide) (DivisionAdmissibleExponent.rank_growth hτ)
    rw [asymptoticRank_matrixTensor_baseChange F (AlgebraicClosure F),
      square_asymptoticRank_eq_rpow_formalOmega F (by decide)] at h
    exact h
  exact le_antisymm (csInf_le (s := S) ⟨_, fun τ hτ => hlower τ hτ⟩ hω)
    (le_csInf (s := S) ⟨_, hω⟩ hlower)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/RankFromBook.lean
section

/-! # From a spectral book to the rank and arithmetic inequalities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open scoped Classical NNReal

/-- The rank test requires only the distances of the three pages. The universal
triangle upper bound controls each tip together with the endpoints of the spine. -/
def SpectralPlacementPrices.toPlanarBookPrices {F : Type} [Field F]
    (P : SpectralPlacementPrices F (Book ℝ)) :
    PlanarBookPrices F where
  diagonal := P.diagonal
  monotone := P.diagonal_mono
  submodular := P.intersectingSubmodular
  base := by
    have h := (P.diagonal_pair (bookSpine (-1)) (bookSpine 1)).trans bookSpine_dist
    convert h using 1
    apply congrArg P.diagonal
    ext x
    simp [bookBase]
  triangle r i := by
    have h := P.diagonal_triangle_le_half_perimeter (bookSpine (-1)) (bookSpine 1) (bookTip r i)
    convert h using 1
    apply congrArg P.diagonal
    ext x
    simp [bookBase, or_comm, or_left_comm]
  wires r hr := by
    let e : Fin 3 ↪ Book ℝ := ⟨bookTip r, by
      intro i j h
      by_contra hij
      have hd := bookTip_dist r hij
      rw [h, dist_self] at hd
      have hi : 0 < (r i : ℝ) := hr i
      have hj : 0 < (r j : ℝ) := hr j
      linarith⟩
    convert P.placedWires e using 1
    congr 2
    exact Subsingleton.elim _ _

/-- A proof of the asymptotic inequality in one field gives all three rank
bounds in *every* field of its characteristic. Only the asymptotic rank needs
to be transported between the fields. -/
theorem rectangularRankBound_of_same_characteristic {E F : Type*} [Field E] [Field F]
    (hchar : ringChar E = ringChar F)
    (h : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
        (Real.logb 2 (asymptoticRank (matrixTensor E x y z)))) :
    RectangularRankBound F := by
  intro x y z hx hy hz
  dsimp only
  have ha := h x y z hx hy hz
  rw [asymptoticRank_matrixTensor_eq_of_ringChar_eq E F hchar] at ha
  have hn : 0 < max (z * x) (max (x * y) (y * z)) :=
    lt_of_lt_of_le (Nat.mul_pos hz hx) (le_max_left _ _)
  have hp := (Nat.cast_pos.mpr hn).trans_le (matrix_flattening_le_asymptoticRank F hx hy hz)
  have hlog (q : ℕ) (hq : 0 < q) := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (Nat.one_le_cast.mpr hq)
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hcomp := asymptoticRank_le_geometricBorderRank (matrixTensor F x y z)
  have hb := (ha.heightTest hm).mono (Real.logb_le_logb_of_le (by norm_num) hp hcomp)
  exact ⟨ha, hb.radicalTest hm, (hb.mono (Real.logb_le_logb_of_le (by norm_num)
    (hp.trans_le hcomp) (Nat.cast_le.mpr (geometricBorderRank_le_tensorRank _)))).radicalTest hm⟩

theorem RectangularRankBound.of_ringChar_eq {E F : Type*} [Field E] [Field F]
    (h : RectangularRankBound E) (hchar : ringChar E = ringChar F) : RectangularRankBound F :=
  rectangularRankBound_of_same_characteristic hchar (fun x y z hx hy hz => (h x y z hx hy hz).1)

/-- Both arithmetic models satisfy the same square lower bound once the finite
rectangular theorem is known over the field. -/
theorem RectangularRankBound.square_exponents {F : Type*} [Field F] (h : RectangularRankBound F) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧ 3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  have hω := formalOmega_square_lower_bound_of_rank_bound
    (fun x y z hx hy hz => (h x y z hx hy hz).2.2)
  exact ⟨hω, (divisionOmega_square_eq_formalOmega F).symm ▸ hω⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralPlacementPrices/Wire.lean
section

/-! # Finite spectral wire bounds on a metric spectral space

The four endpoints and the two intermediate points fit into a single finite
placement. Its normalized spectral point measures every pairwise distance at
the same scale, even when some of the six sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

include P in
/-- A synchronized wire inequality for finite spectral points implies Busemann
convexity of every metric space carrying their placement prices. -/
theorem sectorBusemann_of_rawWireDistance
    (h : ∀ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 6) K → _ → Prop))
      (c : ℝ), 0 ≤ c → ∀ a b a' b' z w : Fin 6, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      let d := rawWireDistance φ c
      d a z = u * d a b → d z b = (1-u) * d a b →
      d a' w = u * d a' b' → d w b' = (1-u) * d a' b' →
      d z w ≤ (1-u) * d a a' + u * d b b') : SectorBusemann X := by
  intro a b a' b' z w u hu hz hw
  let p : Fin 6 → X := ![a,b,a',b',z,w]
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have wire (i j : Fin 6) : P.price W (p ∘ ![i,j]) = dist (p i) (p j) := P.wire _
  rcases P.zero_or_common_group_price p with hzero | ⟨φ, c, hc, hp⟩
  · have hd (i j : Fin 6) : dist (p i) (p j) = 0 := (wire i j).symm.trans (hzero W ![i,j])
    change dist (p 4) (p 5) ≤ (1-u) * dist (p 0) (p 2) + u * dist (p 1) (p 3)
    simp only [hd, mul_zero, add_zero, le_refl]
  · have hd (i j : Fin 6) : rawWireDistance φ c i j = dist (p i) (p j) :=
      (hp W ![i,j]).symm.trans (wire i j)
    have hh := h φ c hc.le 0 1 2 3 4 5 u hu
    simp only [hd] at hh
    exact hh hz.1 hz.2 hw.1 hw.2

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/NormPatch.lean
section

/-! # Finite spectral realizations on an open patch of a normed space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Topology

universe w
variable {K V : Type*} [Field K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Each nonempty finite subset of a patch has the distances, up to positive scale,
of a configuration in a spectral space over the fixed field. Values of the placement
away from the finite subset are unrestricted. -/
def HasFiniteSpectralRealizationsOn (K : Type*) [Field K] {Y : Type*} [MetricSpace Y]
    (U : Set Y) : Prop :=
  ∀ S : Finset Y, S.Nonempty → (S : Set Y) ⊆ U →
    ∃ (X : Type w) (_ : MetricSpace X) (_ : SpectralPlacementPrices K X) (c : ℝ),
      0 < c ∧ ∃ f : Y → X, ∀ p ∈ S, ∀ q ∈ S, dist (f p) (f q) = c * dist p q

/-- A translation followed by uniform shrinking puts any finite configuration in the patch. -/
theorem exists_scaled_configuration_in_open {U : Set V} (hU : U.Nonempty) (ho : IsOpen U)
    (S : Finset V) : ∃ a : V, ∃ s : ℝ, 0 < s ∧ ∀ p ∈ S, a + s • p ∈ U := by
  obtain ⟨a, ha⟩ := hU
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p ∈ S, a + s • p ∈ U := by
    apply (Filter.eventually_all_finset S).mpr
    intro p _
    have ht : Tendsto (fun s : ℝ ↦ a + s • p) (𝓝[>] 0) (𝓝 a) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const p).const_add a
    exact ht (ho.mem_nhds ha)
  obtain ⟨s, hs, hpos⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨a, s, hpos, hs⟩

/-- To realize an arbitrary finite configuration, first move it into the open patch
and multiply the two positive scales. -/
theorem HasFiniteSpectralRealizationsOn.univ_of_open {U : Set V}
    (h : HasFiniteSpectralRealizationsOn.{w} K U) (hne : U.Nonempty) (ho : IsOpen U) :
    HasFiniteSpectralRealizationsOn.{w} K (Set.univ : Set V) := by
  classical
  intro S hS _
  obtain ⟨a, s, hs, hpatch⟩ := exists_scaled_configuration_in_open hne ho S
  let j (p : V) := a + s • p
  have hsub : (↑(S.image j) : Set V) ⊆ U := by
    rintro _ hp
    obtain ⟨p, hmem, rfl⟩ := Finset.mem_image.mp hp
    exact hpatch p hmem
  obtain ⟨X, m, P, c, hc, f, hf⟩ := h (S.image j) (hS.image j) hsub
  refine ⟨X, m, P, c * s, mul_pos hc hs, f ∘ j, ?_⟩
  intro p hp q hq
  rw [Function.comp_apply, Function.comp_apply,
    hf _ (Finset.mem_image_of_mem j hp) _ (Finset.mem_image_of_mem j hq)]
  simp [j, dist_smul₀, Real.norm_of_nonneg hs.le, mul_assoc]

/-- An isometric embedding of the patch into one spectral space realizes every finite
configuration in the patch. -/
theorem HasFiniteSpectralRealizationsOn.of_isometry {X : Type w} [MetricSpace X]
    {Y : Type*} [MetricSpace Y]
    (P : SpectralPlacementPrices K X) {U : Set Y} (f : U → X) (hf : Isometry f) :
    HasFiniteSpectralRealizationsOn.{w} K U := by
  classical
  intro S hS hSU
  obtain ⟨p, hp⟩ := hS
  let j (v : Y) : U := if hv : v ∈ U then ⟨v, hv⟩ else ⟨p, hSU hp⟩
  refine ⟨X, inferInstance, P, 1, zero_lt_one, f ∘ j, ?_⟩
  intro x hx y hy
  simp [hf.dist_eq, j, hSU hx, hSU hy, Subtype.dist_eq]

/-- An ultrafilter on finite subsets makes all the finite realizations compatible.
Each fixed pair of distances agrees exactly after rescaling on a tail. -/
theorem HasFiniteSpectralRealizationsOn.prices {Y : Type*} [MetricSpace Y] [Nonempty Y]
    (h : HasFiniteSpectralRealizationsOn.{w} K (Set.univ : Set Y)) :
    Nonempty (SpectralPlacementPrices K Y) := by
  classical
  let o : Y := Classical.arbitrary Y
  choose X m P c hc f hf using fun S : Finset Y ↦
    h (insert o S) (Finset.insert_nonempty _ _) (Set.subset_univ _)
  let ω := Ultrafilter.of (atTop : Filter (Finset Y))
  refine ⟨SpectralPlacementPrices.blowupFamily P ω c hc f o fun x y ↦ ?_⟩
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({x,y} : Finset Y)] with S hS
  rw [hf _ _ (Finset.mem_insert_of_mem (hS (by simp))) _
    (Finset.mem_insert_of_mem (hS (by simp))), mul_div_cancel_left₀ _ (hc S).ne']

/-- The distances of a finite normalized spectral wire metric give a spectral-space
realization on taking the metric quotient of its sites. -/
theorem hasFiniteSpectralRealizationsOn_of_wireMetrics {Y : Type*} [MetricSpace Y] {U : Set Y}
    (h : ∀ S : Finset Y, S.Nonempty → (S : Set Y) ⊆ U →
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
        (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} J K → _ → Prop))
        (c : ℝ), 0 < c ∧ ∃ f : Y → J, ∀ p ∈ S, ∀ q ∈ S,
          SiteTensor.rawWireDistance φ 1 (f p) (f q) = c * dist p q) :
    HasFiniteSpectralRealizationsOn.{0} K U := by
  intro S hs hsub
  obtain ⟨J, _, _, φ, c, hc, f, hf⟩ := h S hs hsub
  obtain ⟨X, m, P, ι, _, hdist, _⟩ :=
    SiteTensor.exists_metric_price_realization φ 1 zero_le_one
  exact ⟨X, m, P, c, hc, ι ∘ f, fun p hp q hq ↦ (hdist _ _).trans (hf p hp q hq)⟩

/-- A finite metric model in a spectral space inherits global spectral prices over the
same field. The individual placements in the model may be unrelated. -/
theorem spectralPrices_of_finite_scaled_models {X : Type w} [PseudoMetricSpace X]
    {Y : Type*} [MetricSpace Y] [Nonempty Y] (h : ScaledFiniteMetricModel X Y)
    (P : SpectralPlacementPrices K X) : Nonempty (SpectralPlacementPrices K Y) := by
  classical
  apply HasFiniteSpectralRealizationsOn.prices.{w}
  intro S hS _
  obtain ⟨o, ho⟩ := hS
  let e : (↑S : Set Y) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨c, hc, q, hq⟩ := h (fun i ↦ (e.symm i).val)
  let j (x : Y) : (↑S : Set Y) := if hx : x ∈ S then ⟨x, hx⟩ else ⟨o, ho⟩
  refine ⟨SeparationQuotient X, inferInstance, P.separationQuotient, c, hc,
    fun x ↦ SeparationQuotient.mk (q (e (j x))), ?_⟩
  intro x hx y hy
  simp [SeparationQuotient.dist_mk, hq, j, hx, hy]

/-- Isometric finite metric models give the scale-one case. -/
theorem FiniteMetricModel.spectralPrices {X : Type w} [PseudoMetricSpace X]
    {Y : Type*} [MetricSpace Y] [Nonempty Y] (h : FiniteMetricModel X Y)
    (P : SpectralPlacementPrices K X) : Nonempty (SpectralPlacementPrices K Y) := by
  apply spectralPrices_of_finite_scaled_models _ P
  intro I _ p
  obtain ⟨q, hq⟩ := h p
  exact ⟨1, zero_lt_one, q, by simpa using hq⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlacedDiagonal.lean
section

/-! # From normalized finite relocation to synchronized diagonal convexity

All three placements of a binary diagonal and all wires measuring the
individual motions are evaluated by one common normalized spectral point.
The finite alphabet may list the same metric site more than once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction Set
open scoped Classical

section

/-- The synchronized diagonal case of finite many-index relocation. -/
def SiteTensor.RawDiagonalJointConvexity (K : Type*) [Field K] : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} J K → _ → Prop))
    (c : ℝ), 0 < c → ∀ (r : ℕ) [NeZero r] (a z b : Fin r → J) (t : ℝ),
    t ∈ Icc (0 : ℝ) 1 →
    (∀ i, SiteTensor.rawWireDistance φ c (z i) (a i) = t * SiteTensor.rawWireDistance φ c (a i) (b i)) →
    (∀ i, SiteTensor.rawWireDistance φ c (z i) (b i) = (1-t) * SiteTensor.rawWireDistance φ c (a i) (b i)) →
    SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group z) ≤
      (1-t) * SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group a) +
      t * SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group b)

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X]

/-- A common fraction of the endpoint distance at every mark gives the
synchronized bound. No ambient geodesic selection is needed. -/
theorem price_binaryDiagonal_le_of_fraction (P : SpectralPlacementPrices K X)
    (hraw : RawDiagonalJointConvexity K) {I : Type} [Fintype I] [Nonempty I] (p m q : I → X)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, dist (m i) (p i) = t * dist (p i) (q i))
    (hq : ∀ i, dist (m i) (q i) = (1-t) * dist (p i) (q i)) :
    P.price (Raw.diagonal I K (Fin 2)) m ≤
      (1-t) * P.price (Raw.diagonal I K (Fin 2)) p + t * P.price (Raw.diagonal I K (Fin 2)) q := by
  let r := Fintype.card I
  let : NeZero r := ⟨Fintype.card_ne_zero⟩
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  let points (v : Fin r × Fin 3) := ![p (e v.1), m (e v.1), q (e v.1)] v.2
  let atLabel (k : Fin 3) (j : Fin r) : Fin r × Fin 3 := (j, k)
  let T := Raw.diagonal (Fin r) K (Fin 2)
  have hrelabel (v : I → X) : P.price T (v ∘ e) = P.price (Raw.diagonal I K (Fin 2)) v := by
    rw [P.price_binaryDiagonal_eq, P.price_binaryDiagonal_eq,
      ← Finset.image_image, Finset.image_univ_equiv]
  rw [← hrelabel m, ← hrelabel p, ← hrelabel q]
  change P.price T (points ∘ atLabel 1) ≤
    (1-t) * P.price T (points ∘ atLabel 0) + t * P.price T (points ∘ atLabel 2)
  rcases P.zero_or_common_group_price points with hzero | ⟨φ, c, hc, hprice⟩
  · simp only [hzero, mul_zero, add_zero, le_refl]
  · have hd (x y : Fin r × Fin 3) : rawWireDistance φ c x y = dist (points x) (points y) :=
      (hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![x,y]).symm.trans (P.wire _)
    simp only [hprice]
    apply hraw φ c hc r (atLabel 0) (atLabel 1) (atLabel 2) t ht
    · intro i
      rw [hd, hd]
      change dist (m (e i)) (p (e i)) = t * dist (p (e i)) (q (e i))
      exact hp (e i)
    · intro i
      rw [hd, hd]
      exact hq (e i)

/-- Normalized finite-site relocation gives synchronized geodesic convexity
for a placed binary diagonal with any nonempty finite index set. -/
theorem jointlyConvexDiagonal_of_raw (P : SpectralPlacementPrices K X) (hX : CATZero X)
    (hraw : RawDiagonalJointConvexity K) : P.JointlyConvexDiagonal hX := by
  intro I _ _ p q t ht
  apply P.price_binaryDiagonal_le_of_fraction hraw p _ q t ht
  · intro i
    rw [dist_comm]
    exact CATZero.segment_left hX _ _ ht
  · exact fun i ↦ CATZero.segment_right hX _ _ ht

end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralBookConstruction.lean
section

/-!
# Opening the third page from doubled spectral cubes

The corner price supplied by doubling gives the outward comparison at every
exterior differentiability point. The distance formula identifies the bounded
slabs, and integer magnifications give spectral prices on the entire book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open Filter Set MeasureTheory HyperbolicObstruction Book
open scoped Topology Classical

variable {K X ι : Type} [Field K] [MetricSpace X] [Fintype ι] [DecidableEq ι]

variable (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (b c : (EuclideanSpace ℝ (Option ι)) → X)
    (hb : ∀ u ∈ coordinateCube (Option ι) 2, ∀ v ∈ coordinateCube (Option ι) 2,
      dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube (Option ι) 2, ∀ v ∈ coordinateCube (Option ι) 2,
      dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube (Option ι) 1).EqOn b c)
    (hboth : P.diagonal ((coordinateCubeCorners (Option ι) 2).image b ∪
      (coordinateCubeCorners (Option ι) 2).image c) = 3 * innerCubeWidth (Option ι))

include P hX hjoint b c hb hc hbc hboth

/-- From the two doubled charts with their combined corner price, obtain
spectral prices over the same field on the full three-page book. -/
theorem exists_book_prices_of_doubled_cubes :
    Nonempty (SpectralPlacementPrices K (Book (EuclideanSpace ℝ ι))) := by
  let e : (EuclideanSpace ℝ (Option ι)) := EuclideanSpace.single none 1
  let v₀ : LiftSphere (EuclideanSpace ℝ (Option ι)) := ⟨horizontal e, mem_sphere_zero_iff_norm.mpr (by simp [e, horizontal])⟩
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hcmp (p : (EuclideanSpace ℝ (Option ι))) (hp : p ∈ upperUnitCubeFacet none)
      (_ : ∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      FacetOutwardComparison (widthSphereMeasure v₀) none (fun w => dist (c w) (b (p + r • e))) := by
    exact spectral_facetOutwardComparison (ι := Option ι) (z := p + r • e)
      P hX hjoint b c none v₀ hb hc hbc hboth ω
      (Ultrafilter.of_le atTop) s hs tendsto_one_div_add_atTop_nhds_zero_nat
      (outward_tip_mem_coordinateCube_two hp ⟨hr.1.le, hr.2⟩)
  obtain ⟨f, hf⟩ := exists_boundedBook_of_outward_comparison (widthSphereMeasure v₀)
    (isCAT0_of_catZero hX) hb hc hbc hcmp
  exact ⟨P.bookOfIsometry f hf⟩

/-- The two-dimensional case supplies actual spectral prices on the scalar-spine
book used in the rectangular matrix multiplication argument. -/
theorem exists_planarBook_prices_of_doubled_squares [Unique ι] :
    Nonempty (SpectralPlacementPrices K (Book ℝ)) := by
  obtain ⟨Q⟩ := exists_book_prices_of_doubled_cubes P hX hjoint b c hb hc hbc hboth
  exact ⟨Q.pullback (planarBookEquiv ι) (planarBookEquiv ι).isometry⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.FiniteFourier.BatchedProjective
import OAI.LinearAlgebra.FiniteFourier.Saturation
import OAI.LinearAlgebra.FiniteFourier.BatchedTwoMinors
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import OAI.LinearAlgebra.FiniteFourier.ForceLift
import OAI.LinearAlgebra.FiniteFourier.PhaseTriangleBounds

-- OAI/LinearAlgebra/FiniteFourier/BatchedBorderQuotient.lean
section

/-! # Descent of the sparse dictionary bound through successive row quotients -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open Matrix MvPolynomial
open scoped Classical NNReal
noncomputable section

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

def rowElimination (i : R) (z : R → K) : Matrix R R K :=
  1 - vecMulVec z (Pi.single i 1)

theorem rank_loss_rowElimination (Q : Matrix R R K) (i : R) (z : R → K) :
    Q.rank ≤ (Q * rowElimination i z).rank + 1 := by
  let D := vecMulVec z (Pi.single i 1)
  have he : Q * rowElimination i z + Q * D = Q := by
    rw [← Matrix.mul_add]
    simp [rowElimination, D]
  have h := matrix_rank_add_le (Q * rowElimination i z) (Q * D)
  rw [he] at h
  exact h.trans (Nat.add_le_add_left ((rank_mul_le_right _ _).trans (rank_vecMulVec_le _ _)) _)

private theorem rank_drop_of_killed (B : Matrix R C K) (E : Matrix R R K)
    (v : LinearMap.range B.mulVecLin) (hv : v ≠ 0) (hk : E *ᵥ v.val = 0) :
    (E * B).rank < B.rank := by
  let g := E.mulVecLin.domRestrict (LinearMap.range B.mulVecLin)
  have hm : v ∈ LinearMap.ker g := hk
  have hpos : 0 < Module.finrank K (LinearMap.ker g) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hm⟩, fun h => hv (congrArg Subtype.val h)⟩
  have he : (E * B).rank = Module.finrank K (LinearMap.range g) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact congrArg (fun W : Submodule K (R → K) => Module.finrank K W)
      (LinearMap.range_domRestrict _ _).symm
  rw [he, Matrix.rank, ← g.finrank_range_add_finrank_ker]
  exact Nat.lt_add_of_pos_right hpos

theorem exists_rank_dropping_vector [Nonempty R] (B : Matrix R C K) {r : ℕ}
    (hr : B.rank ≤ r + 1) :
    ∃ v : R → K, (∃ i, v i ≠ 0) ∧ ∀ i, v i ≠ 0 →
      (rowElimination i (fun j => v j / v i) * B).rank ≤ r := by
  by_cases hsmall : B.rank ≤ r
  · exact ⟨fun _ => 1, ⟨Classical.arbitrary R, one_ne_zero⟩,
      fun _ _ => (rank_mul_le_right _ _).trans hsmall⟩
  have hpos : 0 < B.rank := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank K (LinearMap.range B.mulVecLin) from hpos)
  refine ⟨v.val, ?_, fun i hi => ?_⟩
  · by_contra! h
    exact hv (Subtype.ext (funext h))
  · have hk : rowElimination i (fun j => v.val j / v.val i) *ᵥ v.val = 0 := by
      rw [rowElimination, sub_mulVec, one_mulVec, vecMulVec_mulVec, single_dotProduct, one_mul]
      funext j
      change v.val j - v.val j / v.val i * v.val i = 0
      rw [div_mul_cancel₀ _ hi, sub_self]
    exact Nat.le_of_lt_succ ((rank_drop_of_killed B _ v hv hk).trans_le hr)

private theorem rowElimination_specialization [IsAlgClosed K] [Nonempty R]
    {S : Type*} (A : S → Matrix R C K) (v : S → R → K) (hv : ∀ s, ∃ i, v s i ≠ 0)
    (M : Matrix R C K) (hM : matrixPoint M ∈ affineZariskiClosure (Set.range (matrixPoint ∘ A)))
    (T : Set (Matrix R C K)) (hT : ∀ s i, v s i ≠ 0 →
      rowElimination i (fun j => v s j / v s i) * A s ∈ T) :
    ∃ (i : R) (z : R → K), matrixPoint (rowElimination i z * M) ∈
      affineZariskiClosure (matrixPoint '' T) := by
  obtain ⟨i, z, _, hz⟩ := projective_chart_specialization (matrixPoint ∘ A) v hv (matrixPoint M) hM
  let p (rc : R × C) : MvPolynomial ((R × C) ⊕ R) K :=
    X (.inl rc) - X (.inr rc.1) * X (.inl (i, rc.2))
  have he (U : Matrix R C K) (w : R → K) :
      (fun rc => eval (Sum.elim (matrixPoint U) w) (p rc)) =
        matrixPoint (rowElimination i w * U) := by
    funext ⟨r,c⟩
    simp [p, matrixPoint, rowElimination, Matrix.sub_mul, vecMulVec_mul, single_vecMul]
    rfl
  refine ⟨i, z, ?_⟩
  rw [← he]
  apply mapsTo_affineZariskiClosure_of_polynomial p _ hz
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, hT s i hs, (he (A s) _).symm⟩

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

def rankListLocus (R C : Type) [Fintype R] [Fintype C] (r : ℕ) (b : ℝ≥0) :
    Set (Matrix R C K) :=
  {A | ∃ B U : Matrix R C K, B.rank ≤ r ∧ listValue φ U ≤ b ∧ A = B + U}

theorem exists_row_quotient_of_list_border [IsAlgClosed K] [Nonempty R]
    (r : ℕ) (b : ℝ≥0) (M : Matrix R C K)
    (hM : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' rankListLocus φ R C r b)) :
    ∃ Q : Matrix R R K, Fintype.card R ≤ Q.rank + r ∧ listValue φ (Q * M) ≤ b := by
  induction r generalizing M with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    rw [Matrix.one_mul]
    apply listValue_le_of_mem_closure φ hM
    rintro _ ⟨B, U, hB, hU, rfl⟩
    have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hB :
      Module.finrank K (LinearMap.range B.mulVecLin) = 0)
    have he : B = 0 := by
      apply Matrix.toLin'.injective
      rw [map_zero]
      exact LinearMap.range_eq_bot.mp hbot
    simpa [he] using hU
  | succ r ih =>
    let S := rankListLocus φ R C (r + 1) b
    choose B U hB hU he using (fun s : S => show ∃ B U : Matrix R C K,
      B.rank ≤ r + 1 ∧ listValue φ U ≤ b ∧ s.val = B + U from s.property)
    choose v hv hdrop using fun s => exists_rank_dropping_vector (B s) (hB s)
    have hrange : Set.range (matrixPoint ∘ (Subtype.val : S → Matrix R C K)) =
        matrixPoint '' S := by rw [Set.range_comp, Subtype.range_coe]
    obtain ⟨i, z, hz⟩ := rowElimination_specialization (Subtype.val : S → Matrix R C K)
      v hv M (by rw [hrange]; exact hM) (rankListLocus φ R C r b) (by
        intro s i hi
        let E := rowElimination i (fun j => v s j / v s i)
        exact ⟨E * B s, E * U s, hdrop s i hi, (listValue_mul_le φ E _).trans (hU s),
          by rw [he s, Matrix.mul_add]⟩)
    obtain ⟨Q, hQ, hval⟩ := ih _ hz
    refine ⟨Q * rowElimination i z, ?_, by rw [Matrix.mul_assoc]; exact hval⟩
    have := rank_loss_rowElimination Q i z
    omega

def rankSparseLocus (R C K : Type*) [Field K] [Fintype R] [Fintype C] (r : ℕ) (T : ℝ) :
    Set (Matrix R C K) :=
  {A | ∃ B U : Matrix R C K, B.rank ≤ r ∧ (matrixEntryCount U : ℝ) ≤ T ∧ A = B + U}

theorem exists_row_quotient_of_sparse_border [IsAlgClosed K] [Nonempty R]
    (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b : Plane} {δ : ℝ} (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (hlen : dist a b ≤ δ) (r : ℕ) (T : ℝ) (hT : 0 ≤ T) (M : Matrix R C K)
    (hM : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' rankSparseLocus R C K r T)) :
    ∃ Q : Matrix R R K, Fintype.card R ≤ Q.rank + r ∧
      (listValue φ (Q * M) : ℝ) ≤ (Fintype.card R : ℝ) *
        (T / Fintype.card R) ^ (dist a b / δ) := by
  let bound : ℝ≥0 := ⟨(Fintype.card R : ℝ) * (T / Fintype.card R) ^ (dist a b / δ),
    by positivity⟩
  apply exists_row_quotient_of_list_border φ r bound M
  intro p h
  apply hM p
  rintro _ ⟨_, ⟨B, U, hB, hU, rfl⟩, rfl⟩
  apply h
  refine ⟨_, ⟨B, U, hB, ?_, rfl⟩, rfl⟩
  have hdic := listValue_dictionary_le φ P hflat hp hd hlen (1 : Matrix R R K) U
  rw [Matrix.one_mul] at hdic
  apply NNReal.coe_le_coe.mp
  refine hdic.trans ?_
  change _ ≤ (Fintype.card R : ℝ) * (T / Fintype.card R) ^ (dist a b / δ)
  gcongr

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedRepetition.lean
section

/-! # Repetition of a joint geometric border point -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix OAI.LinearAlgebra.SpectralBooks
open scoped Classical Kronecker
noncomputable section

variable {K : Type*} [Field K] {I O : Type} [Fintype O] [Fintype I]

theorem entryCount_sum (A : Matrix O I K) :
    matrixEntryCount A = ∑ o, ∑ i, if A o i ≠ 0 then 1 else 0 := by
  simp only [matrixEntryCount_eq_sum, Finset.card_filter]

theorem entryCount_add_le (A B : Matrix O I K) :
    matrixEntryCount (A+B) ≤ matrixEntryCount A + matrixEntryCount B := by
  rw [entryCount_sum, entryCount_sum, entryCount_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro o _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.add_apply]
  by_cases ha : A o i = 0 <;> by_cases hb : B o i = 0 <;> simp [ha,hb]
  split <;> omega

def repeatTime {R : Type*} [Zero R] (d : ℕ) (A : Matrix O I R) :=
  Matrix.blockDiagonal (fun _ : Fin d => A)

theorem repeatTime_rank (d : ℕ) (A : Matrix O I K) :
    (repeatTime d A).rank = A.rank * d := by
  have he : repeatTime d A = A ⊗ₖ (1 : Matrix (Fin d) (Fin d) K) := by
    ext ⟨o,a⟩ ⟨i,b⟩
    simp [repeatTime, Matrix.blockDiagonal_apply', Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [he, rank_kronecker, Matrix.rank_one, Fintype.card_fin]

theorem repeatTime_count (d : ℕ) (A : Matrix O I K) :
    matrixEntryCount (repeatTime d A) = matrixEntryCount A * d := by
  rw [entryCount_sum, entryCount_sum, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro o _
  have he (a : Fin d) :
      (∑ ib : I × Fin d, if repeatTime d A (o,a) ib ≠ 0 then 1 else 0) =
      ∑ i, if A o i ≠ 0 then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single a]
    · simp [repeatTime]
    · intro b _ hb
      simp [repeatTime, Matrix.blockDiagonal_apply', Ne.symm hb]
    · simp
  simp_rw [he]
  simp [mul_comm]

def repeatSupportBudget (h d : ℕ) (t : ℝ) :=
  ((h:ℝ)*d) * ((d:ℝ) * 2^d * d) + t*d

private theorem repeat_regular [Infinite K] {A B Z : Matrix O I K} {S : ℕ} {r t : ℝ}
    (hA : FeedbackAtMost A S) (hB : (B.rank:ℝ) ≤ r) (hZ : (matrixEntryCount Z:ℝ) ≤ t)
    (d : ℕ) :
    matrixPoint (repeatTime d (A+B+Z)) ∈ affineZariskiClosure (matrixPoint ''
      rankSparseLocus (O × Fin d) (I × Fin d) K (S + ⌊r⌋₊ * d)
        (repeatSupportBudget (Fintype.card O) d t)) := by
  obtain ⟨s, hs, F, hF, rfl⟩ := hA
  let e : Fin d → K := fun a => Infinite.natEmbedding K a.val
  let nodes (x : K) (a : Fin d) := 1 + x * e a
  let curve (x : K) := Matrix.blockDiagonal (fun a => delayNumerator F (nodes x a)) +
    repeatTime d B + repeatTime d Z
  have heq : repeatTime d (F.matrix+B+Z) = curve 0 := by
    ext ⟨o,a⟩ ⟨i,b⟩
    by_cases h : a = b <;>
      simp [repeatTime, curve, Matrix.blockDiagonal_apply', h, nodes, delayNumerator_one F hF]
  rw [heq]
  let c (q : (O × Fin d) × (I × Fin d)) : Polynomial K :=
    if q.1.2 = q.2.2 then
      Polynomial.C (F.transferDenom.eval 1)⁻¹ *
        (F.transferNumer q.1.1 q.2.1).comp (1 + Polynomial.X * Polynomial.C (e q.1.2)) +
      Polynomial.C (B q.1.1 q.2.1) + Polynomial.C (Z q.1.1 q.2.1)
    else 0
  have hc (x : K) : (fun q => (c q).eval x) = matrixPoint (curve x) := by
    funext ⟨⟨o,a⟩,i,b⟩
    by_cases h : a = b <;>
      simp [c, matrixPoint, curve, repeatTime, Matrix.blockDiagonal_apply', h,
        delayNumerator, Polynomial.eval_comp, nodes, mul_comm x]
  rw [← hc]
  apply polynomialCurve_zero_mem_affineZariskiClosure
  intro x hx
  rw [hc]
  have hinj : Function.Injective (nodes x) := by
    intro a b hab
    exact Fin.ext ((Infinite.natEmbedding K).injective
      (mul_left_cancel₀ hx (add_left_cancel hab)))
  obtain ⟨U,V,hU,hV,he⟩ := delay_rank_support F _ hinj
  refine ⟨curve x, ⟨U + repeatTime d B, V + repeatTime d Z, ?_, ?_, ?_⟩, rfl⟩
  · apply (matrix_rank_add_le _ _).trans
    rw [repeatTime_rank]
    exact Nat.add_le_add (hU.trans hs) (Nat.mul_le_mul_right d (Nat.le_floor hB))
  · apply le_trans (Nat.cast_le.mpr (entryCount_add_le _ _))
    rw [repeatTime_count, Nat.cast_add, Nat.cast_mul]
    unfold repeatSupportBudget
    exact add_le_add (by exact_mod_cast hV) (mul_le_mul_of_nonneg_right hZ (by positivity))
  · unfold curve
    rw [he]
    abel

/-- Repeat the entire joint border point, including cross-block errors. The
feedback state budget is charged once and the two error budgets scale by d. -/
theorem jointError_repeated {M : Matrix O I K} {S : ℕ} {r t : ℝ}
    (h : JointErrorBorderAtMost M S r t) (d : ℕ) :
    matrixPoint (repeatTime d (M.map (algebraMap K (AlgebraicClosure K)))) ∈
      affineZariskiClosure (matrixPoint '' rankSparseLocus
        (O × Fin d) (I × Fin d) (AlgebraicClosure K) (S + ⌊r⌋₊ * d)
        (repeatSupportBudget (Fintype.card O) d t)) := by
  let f (q : (O × Fin d) × (I × Fin d)) : MvPolynomial (O × I) (AlgebraicClosure K) :=
    if q.1.2 = q.2.2 then MvPolynomial.X (q.1.1, q.2.1) else 0
  have he (A : Matrix O I (AlgebraicClosure K)) :
      matrixPoint (repeatTime d A) = MvPolynomial.eval (matrixPoint A) ∘ f := by
    funext ⟨⟨o,a⟩,i,b⟩
    by_cases hab : a = b <;> simp [matrixPoint, repeatTime, Matrix.blockDiagonal_apply', f, hab]
  intro p hp
  rw [he, MvPolynomial.eval_assoc]
  apply h
  intro A B Z hA hB hZ
  have hz := repeat_regular hA hB hZ d p hp
  rw [he, MvPolynomial.eval_assoc] at hz
  exact hz

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedDelayBounds.lean
section

/-! # A single choice of delay length and error fractions for every batch size -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
noncomputable section

def batchDelays (l : ℝ) := ⌊l / 64⌋₊

theorem batchDelays_bounds {l : ℝ} (hl : 1000 ≤ l) :
    l / 128 ≤ (batchDelays l : ℝ) ∧ (batchDelays l : ℝ) ≤ l / 64 := by
  unfold batchDelays
  exact ⟨by linarith [Nat.lt_floor_add_one (l/64)], Nat.floor_le (by linarith)⟩

theorem batchDelays_pos {l : ℝ} (hl : 1000 ≤ l) : 0 < batchDelays l := by
  have : 0 < (batchDelays l : ℝ) := by linarith [(batchDelays_bounds hl).1]
  exact_mod_cast this

theorem batch_delay_rank_budget {l h b : ℝ} (hl : 1000 ≤ l) (hh : 0 ≤ h) (hb : 0 ≤ b)
    {S : ℕ} (hs : (S:ℝ) < b/128 * h * l) :
    ((S + ⌊b*h⌋₊ * batchDelays l : ℕ) : ℝ) ≤ 2*b*(h * batchDelays l) := by
  have hf := Nat.floor_le (show 0 ≤ b*h by positivity)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (batchDelays_bounds hl).1 (show 0 ≤ b*h by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) (batchDelays l))
  linarith

private theorem batch_short_support {l : ℝ} (hl : 1000 ≤ l) :
    let d := batchDelays l
    2 * (1 + (d:ℝ)*2^d*d) ≤ (2:ℝ)^(l/8) := by
  let d := batchDelays l
  have hd : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast d.lt_two_pow_self.le
  have h1 : (1:ℝ) ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
  calc
    2 * (1 + (d:ℝ)*2^d*d) ≤ 2 * ((2:ℝ)^d*2^d*2^d + 2^d*2^d*2^d) := by
      have h3 : (1:ℝ) ≤ (2:ℝ)^d*2^d*2^d := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le h1 h1) h1
      gcongr
    _ = (2:ℝ)^(3*d+2) := by rw [pow_add, pow_mul', pow_three]; ring
    _ ≤ (2:ℝ)^(l/8) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith [(batchDelays_bounds hl).2]

theorem batch_delay_support_budget {l : ℝ} (hl : 1000 ≤ l) (h : ℕ) :
    let d := batchDelays l
    (h:ℝ)*d + repeatSupportBudget h d (1/4*h*(2:ℝ)^(l/8)) ≤
      ((h:ℝ)*d) * (2:ℝ)^(l/8) := by
  dsimp only [repeatSupportBudget]
  have hw := batch_short_support hl
  have hk := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (h:ℝ)*batchDelays l by positivity)
  have hp : 0 ≤ (h:ℝ)*batchDelays l*(2:ℝ)^(l/8) := by positivity
  linarith

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedBlockQuotient.lean
section

/-! # A single rank and support budget for independent lists -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C] {J : ℕ}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

theorem exists_diagonal_list_quotients [Infinite K] (U : Fin J → Matrix R C K)
    (Q : Matrix (R × Fin J) (R × Fin J) K) :
    ∃ D : Fin J → Matrix R R K, (∑ i, (D i).rank) = Q.rank ∧
      ∑ i, listValue φ (D i * U i) ≤ listValue φ (Q * Matrix.blockDiagonal U) := by
  obtain ⟨L, htri, hsum⟩ := exists_echelon_left_factor Q
  let D (i : Fin J) := (L * Q).submatrix (fun a => (a,i)) (fun b => (b,i))
  let A := (L * Q) * Matrix.blockDiagonal U
  have he (a : R) (b : C) (i j : Fin J) :
      A (a,i) (b,j) = ∑ t, (L * Q) (a,i) (t,j) * U j t b := by
    simp [A, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, mul_ite]
  have hupper : ∀ (p : R × Fin J) (q : C × Fin J), q.2.val < p.2.val → A p q = 0 := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    rw [he]
    exact Finset.sum_eq_zero (fun t _ => by rw [htri a t i j h, zero_mul])
  have hdiag := listValue_diagonalBlocks_le φ A (fun p => p.2.val) (fun q => q.2.val) hupper
  have heq : Matrix.of (fun (p : R × Fin J) (q : C × Fin J) =>
      if p.2.val = q.2.val then A p q else 0) = Matrix.blockDiagonal (fun i => D i * U i) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j
    · subst j
      simp only [Matrix.of_apply, Matrix.blockDiagonal_apply_eq, he]
      rfl
    · simp [Matrix.blockDiagonal_apply, hij, Fin.val_inj]
  rw [heq, listValue_blockDiagonal] at hdiag
  refine ⟨D, hsum, hdiag.trans ?_⟩
  unfold A
  rw [Matrix.mul_assoc]
  exact listValue_mul_le φ L _

theorem sparse_border_block_quotients [IsAlgClosed K] [Nonempty R] [Nonempty (Fin J)]
    (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b : Plane} {δ : ℝ} (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (hlen : dist a b ≤ δ) (r : ℕ) (T : ℝ) (hT : 0 ≤ T) (U : Fin J → Matrix R C K)
    (hM : matrixPoint (Matrix.blockDiagonal U) ∈ affineZariskiClosure
      (matrixPoint '' rankSparseLocus (R × Fin J) (C × Fin J) K r T)) :
    ∃ D : Fin J → Matrix R R K,
      (∑ i, (Fintype.card R - (D i).rank)) ≤ r ∧
      (∑ i, (listValue φ (D i * U i) : ℝ)) ≤ (J * (Fintype.card R : ℝ)) *
        (T / (J * (Fintype.card R : ℝ))) ^ (dist a b / δ) := by
  obtain ⟨Q, hQ, hv⟩ := exists_row_quotient_of_sparse_border φ P hflat hp hd hlen r T hT _ hM
  obtain ⟨D, hD, hsum⟩ := exists_diagonal_list_quotients φ U Q
  have hcard : Fintype.card (R × Fin J) = J * Fintype.card R := by simp [mul_comm]
  rw [hcard] at hQ hv
  refine ⟨D, ?_, ?_⟩
  · have he : (∑ i, (Fintype.card R - (D i).rank)) + Q.rank = J * Fintype.card R := by
      rw [← hD, ← Finset.sum_add_distrib]
      simp [Nat.sub_add_cancel (Matrix.rank_le_card_height _)]
    omega
  · rw [← NNReal.coe_sum]
    push_cast at hv
    exact (NNReal.coe_le_coe.mpr hsum).trans hv

theorem sparse_border_obstruction [IsAlgClosed K] [Nonempty R] [Nonempty (Fin J)]
    (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b : Plane} {δ ε : ℝ} (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (hlen : dist a b ≤ δ) (he : 0 < ε) (r : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (U : Fin J → Matrix R C K)
    (detect : ∀ i (Q : Matrix R R K), ((Fintype.card R - Q.rank : ℕ) : ℝ) ≤
      ε * Fintype.card R → (9/5 : ℝ) * Fintype.card R ≤ listValue φ (Q * U i))
    (rankBudget : (r : ℝ) ≤ ε * (J * (Fintype.card R : ℝ)) / 200)
    (supportBudget : (T / (J * (Fintype.card R : ℝ))) ^ (dist a b / δ) ≤ 179/100) :
    matrixPoint (Matrix.blockDiagonal U) ∉ affineZariskiClosure
      (matrixPoint '' rankSparseLocus (R × Fin J) (C × Fin J) K r T) := by
  intro hM
  obtain ⟨D, hloss, hval⟩ := sparse_border_block_quotients φ P hflat hp hd hlen r T hT U hM
  apply projected_list_obstruction (n := Fintype.card R) (by positivity) he
    (fun i => ((Fintype.card R - (D i).rank : ℕ) : ℝ))
    (fun i => (listValue φ (D i * U i) : ℝ)) (fun _ => by positivity)
    (fun _ => NNReal.coe_nonneg _) _ (fun i => detect i (D i))
  · rw [Fintype.card_fin, mul_comm (179/100 : ℝ)]
    exact hval.trans (mul_le_mul_of_nonneg_left supportBudget (by positivity))
  · rw [Fintype.card_fin]
    apply le_trans _ rankBudget
    exact_mod_cast hloss

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedBlockDetection.lean
section

/-! # Simultaneous detection of arbitrary Fourier blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal Matrix
noncomputable section

variable {K F : Type*} [Field K] [Field F] {n J : ℕ}

def blockInputOutput (f : K →+* F) (B : FourierBlock K n) :=
  Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) (B.matrix.map f)ᵀ

private theorem symmetric_table_gram {G : Type} [AddCommGroup G] [Fintype G]
    (h : Admissible G F) (e : G ≃ Character G F) (i j : G) (hne : j ≠ -i) :
    let H := (fourierMatrix G F).submatrix e id
    (Hᵀ * H) i j = 0 := by
  change (∑ k, fourierMatrix G F (e k) i * fourierMatrix G F (e k) j) = 0
  rw [e.sum_comp (fun t => fourierMatrix G F t i * fourierMatrix G F t j)]
  exact (fourier_gram_entry G h i j).trans (ite_eq_right (Ne.symm hne))

theorem batch_rank_sparse_obstruction [IsAlgClosed F] [Nonempty (Fin J)]
    (P : SpectralPlacementPrices F Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    (hnorm : ∀ L : ℝ, 0 < L →
      P.price (Raw.diagonal (Fin 4) F (Fin 2)) (rectangleSites L 1) = L+1)
    (hsat : ∀ (G : Type) [AddCommGroup G] [Fintype G], Admissible G F →
      ∀ (e : G ≃ Character G F) (L : ℝ), 0 < L →
      rectanglePrice (fourierPhasePrice P) ((fourierMatrix G F).submatrix e id) L 1 =
        (L + Real.sqrt (L^2 + 1^2)) * Real.logb 2 (Fintype.card G))
    (f : K →+* F) (B : Fin J → FourierBlock K n) (hn : 2 ≤ n)
    (hm : 1000 ≤ Real.sqrt (Real.logb 2 n))
    (r : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hr : (r : ℝ) ≤ (2:ℝ)^(-(100:ℤ)) * (J * (n:ℝ)) / 200)
    (ht : T ≤ J * (n:ℝ) * (2:ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) :
    matrixPoint (Matrix.blockDiagonal (fun j => blockInputOutput f (B j))) ∉
      affineZariskiClosure (matrixPoint ''
        rankSparseLocus (Fin n × Fin J) ((Fin n ⊕ Fin n) × Fin J) F r T) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let m := Real.logb 2 n
  let L := batchHeight m
  let δ := batchTriangle L
  let S : BatchScaleBounds m L δ (batchHubTriangle L) := batch_scale_bounds hm
  have hd : 0 < δ := lt_of_lt_of_le (by norm_num) S.half_le
  obtain ⟨φ, χ, hl, hright⟩ := exists_batch_triangle_points P hflat S.height_pos
  obtain ⟨ψ, hψ⟩ := exists_batch_rectangle_point P S.height_pos (hnorm _ S.height_pos)
  have hvert := (batch_vertical S.height_pos.le).1
  apply sparse_border_obstruction φ P hflat hl hd _ (show 0 < (2:ℝ)^(-(100:ℤ)) by positivity)
    r T hT
  · intro j Q hQ
    let A := B j
    let G := Shrink.{0} A.G
    let g : A.G ≃+ G := Shrink.addEquiv.symm
    have hcard : Fintype.card G = n := (Fintype.card_congr g.toEquiv).symm.trans A.card_group
    have had : Admissible G F := (A.admissible.map f).of_groupEquiv g
    obtain ⟨e, row, col, s, hs, hsymm, he⟩ := block_symmetric_coordinates A f
    let H := (fourierMatrix G F).submatrix e id
    have hprice : phasePointValue ψ H = (2:ℝ) ^ (2*δ * Real.logb 2 (Fintype.card G) / (L+1)) := by
      have hh := hsat G had e L S.height_pos
      change fourierPhasePrice P H (rectangleSites L 1) = _ at hh
      rw [hψ] at hh
      have hnz : H ≠ 0 := by
        intro hz
        have h := congrFun (congrFun hz (e.symm 1)) 0
        simp [H, fourierMatrix] at h
      have hpos : 0 < phasePointValue ψ H := by
        exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue ψ _ (phaseRaw_coeff_ne_zero.mpr hnz))
      have heq : 2*δ * Real.logb 2 (Fintype.card G) / (L+1) = Real.logb 2 (phasePointValue ψ H) := by
        apply (div_eq_iff (by linarith [S.height_pos] : L+1 ≠ 0)).mpr
        unfold δ batchTriangle
        rw [mul_comm (Real.logb 2 (phasePointValue ψ H)), hh]
        ring_nf
      rw [heq, Real.rpow_logb (by norm_num) (by norm_num) hpos]
    have hfull := full_list_detection P φ χ ψ hl hright hψ hd (by linarith [S.height_pos])
      S.ratio (by rw [hcard]; exact S.gap) H hsymm (fun i => -i) (symmetric_table_gram had e) hprice
    have hdet := projected_list_detection P φ hflat hl hd S.triangle_le
      (batch_hub_semiperimeter S.height_pos.le) S.hub_le batch_hub_dist
      (by rw [hcard]; exact S.excess) H (Q.submatrix row row) hfull (by
        rw [Matrix.rank_submatrix, hcard]
        simpa using hQ)
    rw [hcard] at hdet
    rw [Fintype.card_fin]
    exact hdet.trans (NNReal.coe_le_coe.mpr
      (listValue_augmented_reindex φ (A.matrix.map f)ᵀ Q H row col s hs he))
  · simpa using hr
  · rw [Fintype.card_fin, hvert]
    apply le_trans _ (batch_dictionary_exponent hm)
    apply Real.rpow_le_rpow (by positivity) _ (div_nonneg S.height_pos.le hd.le)
    have hJ : 0 < J := Fin.pos_iff_nonempty.mpr inferInstance
    exact (div_le_iff₀ (by positivity : 0 < (J:ℝ)*n)).mpr (by rw [mul_comm]; exact ht)
  · rw [hvert]
    linarith [S.height_le, S.half_le]

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedAugment.lean
section

/-! # Passing from repeated joint errors to the list of inputs and outputs -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix OAI.LinearAlgebra.SpectralBooks
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {I R C : Type} [Fintype I] [Fintype R] [Fintype C]

private theorem entryCount_submatrix (A : Matrix I (I ⊕ I) K) (e : R ≃ I) (f : C ≃ I ⊕ I) :
    matrixEntryCount (A.submatrix e f) = matrixEntryCount A := by
  rw [entryCount_sum, entryCount_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  exact f.sum_comp (fun i => if A (e r) i ≠ 0 then 1 else 0)

variable [DecidableEq I]

private theorem entryCount_augment (A : Matrix I I K) :
    matrixEntryCount (fromCols (1 : Matrix I I K) Aᵀ) = Fintype.card I + matrixEntryCount A := by
  rw [entryCount_sum, entryCount_sum]
  simp_rw [Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr, transpose_apply]
  rw [Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  congr 1
  have ho (i : I) : (∑ j, if (1 : Matrix I I K) i j ≠ 0 then 1 else 0) = (1 : ℕ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  exact (Finset.sum_congr rfl (fun i _ => ho i)).trans (by simp)

private theorem augment_locus {r : ℕ} {t : ℝ} {A : Matrix I I K}
    (h : A ∈ rankSparseLocus I I K r t) (e : R ≃ I) (f : C ≃ I ⊕ I) :
    (fromCols (1 : Matrix I I K) Aᵀ).submatrix e f ∈
      rankSparseLocus R C K r (Fintype.card I + t) := by
  obtain ⟨B,Z,hB,hZ,rfl⟩ := h
  refine ⟨(fromCols (0 : Matrix I I K) Bᵀ).submatrix e f,
    (fromCols (1 : Matrix I I K) Zᵀ).submatrix e f, ?_, ?_, ?_⟩
  · rw [Matrix.rank_submatrix]
    have he : fromCols (0 : Matrix I I K) Bᵀ = Bᵀ * fromCols 0 (1 : Matrix I I K) := by
      rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one]
    rw [he]
    apply (rank_mul_le_left _ _).trans
    rwa [rank_transpose]
  · rw [entryCount_submatrix, entryCount_augment, Nat.cast_add]
    exact add_le_add le_rfl hZ
  · ext i j
    cases hf : f j <;> simp [Matrix.submatrix_apply, hf]

theorem augment_sparse_border {r : ℕ} {t : ℝ} {A : Matrix I I K}
    (h : matrixPoint A ∈ affineZariskiClosure (matrixPoint '' rankSparseLocus I I K r t))
    (e : R ≃ I) (f : C ≃ I ⊕ I) :
    matrixPoint ((fromCols (1 : Matrix I I K) Aᵀ).submatrix e f) ∈
      affineZariskiClosure (matrixPoint '' rankSparseLocus R C K r (Fintype.card I + t)) := by
  let q (p : R × C) : MvPolynomial (I × I) K :=
    Sum.elim (fun j => MvPolynomial.C ((1 : Matrix I I K) (e p.1) j))
      (fun j => MvPolynomial.X (j,e p.1)) (f p.2)
  have he (M : Matrix I I K) :
      (fun p => MvPolynomial.eval (matrixPoint M) (q p)) =
        matrixPoint ((fromCols (1 : Matrix I I K) Mᵀ).submatrix e f) := by
    funext ⟨i,j⟩
    cases hf : f j <;> simp [matrixPoint, q, hf]
  rw [← he]
  apply mapsTo_affineZariskiClosure_of_polynomial q _ h
  rintro _ ⟨M,hM,rfl⟩
  exact ⟨_, augment_locus hM e f, (he M).symm⟩

variable {n J : ℕ}

private def timeRows (n J d : ℕ) :
    (Fin n × Fin (J*d)) ≃ ((Fin n × Fin J) × Fin d) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm

private def timeCols (n J d : ℕ) :
    ((Fin n ⊕ Fin n) × Fin (J*d)) ≃
      (((Fin n × Fin J) × Fin d) ⊕ ((Fin n × Fin J) × Fin d)) :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (timeRows n J d) (timeRows n J d))

private theorem augmented_repeat_eq {F : Type*} [Field F] (f : K →+* F)
    (B : Fin J → FourierBlock K n) (d : ℕ) :
    (fromCols (1 : Matrix ((Fin n × Fin J) × Fin d) _ F)
      (repeatTime d ((batchMatrix B).map f))ᵀ).submatrix (timeRows n J d) (timeCols n J d) =
    Matrix.blockDiagonal (fun jd : Fin (J*d) => blockInputOutput f (B (finProdFinEquiv.symm jd).1)) := by
  ext ⟨i,jd⟩ ⟨k,jd'⟩
  obtain ⟨⟨j,a⟩,rfl⟩ := (@finProdFinEquiv J d).surjective jd
  obtain ⟨⟨j',b⟩,rfl⟩ := (@finProdFinEquiv J d).surjective jd'
  rw [Matrix.blockDiagonal_apply', Equiv.symm_apply_apply]
  cases k <;> by_cases hj : j = j' <;> by_cases ha : a = b <;>
    simp [Matrix.blockDiagonal_apply, blockInputOutput,
      repeatTime, batchMatrix, timeCols, timeRows, Matrix.one_apply, hj, ha]
  grind

/-- The target list contains Jd independent blocks even though the error on
the original batch and all internal feedback wires can mix block indices. -/
theorem jointError_augmented_repeat (B : Fin J → FourierBlock K n) {S : ℕ} {r t : ℝ}
    (h : JointErrorBorderAtMost (batchMatrix B) S r t) (d : ℕ) :
    matrixPoint (Matrix.blockDiagonal (fun jd : Fin (J*d) =>
      blockInputOutput (algebraMap K (AlgebraicClosure K)) (B (finProdFinEquiv.symm jd).1))) ∈
    affineZariskiClosure (matrixPoint '' rankSparseLocus
      (Fin n × Fin (J*d)) ((Fin n ⊕ Fin n) × Fin (J*d)) (AlgebraicClosure K)
      (S + ⌊r⌋₊ * d) (((n:ℝ)*J)*d + repeatSupportBudget (n*J) d t)) := by
  rw [← augmented_repeat_eq]
  simpa using augment_sparse_border (jointError_repeated h d) (timeRows n J d) (timeCols n J d)

end
end FiniteFourier
end LinearAlgebra
end OAI

end

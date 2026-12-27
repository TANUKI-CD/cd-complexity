-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.FiniteFourier.Batched
import OAI.LinearAlgebra.FiniteFourier.PhaseTriangleBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import OAI.LinearAlgebra.FiniteFourier.GroupReindex
import Mathlib.LinearAlgebra.Vandermonde
import OAI.LinearAlgebra.FiniteFourier.SlotMatrix
import OAI.LinearAlgebra.FiniteFourier.CircuitReindex
import OAI.LinearAlgebra.FiniteFourier.ForceLift
import Mathlib
import OAI.LinearAlgebra.FiniteFourier.WeightedCoefficients

-- OAI/LinearAlgebra/FiniteFourier/BatchedDictionary.lean
section

/-! # A sparse dictionary after an arbitrary row quotient -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

theorem matrixEntryCount_eq_sum (U : Matrix R C K) :
    matrixEntryCount U = ∑ r, (Finset.univ.filter (fun c => U r c ≠ 0)).card := by
  simp only [matrixEntryCount, Finset.card_filter, Fintype.sum_prod_type]

theorem sum_rpow_le_card_mul_mean [Nonempty R] (f : R → ℝ) (hf : ∀ r, 0 ≤ f r)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ r, f r ^ p ≤ (Fintype.card R : ℝ) * ((∑ r, f r) / Fintype.card R) ^ p := by
  have hR : 0 < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := (Real.concaveOn_rpow hp hp').le_map_sum (t := Finset.univ)
    (w := fun _ : R => (Fintype.card R : ℝ)⁻¹) (p := f)
    (fun _ _ => by positivity) (by simp [hR.ne']) (fun r _ => hf r)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [← div_eq_inv_mul] at h
  rw [mul_comm (Fintype.card R : ℝ)]
  apply (div_le_iff₀ hR).mp
  simpa only [div_eq_inv_mul] using h

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

theorem listValue_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix R C K) :
    (listValue φ (∑ i ∈ s, f i) : ℝ) ≤ ∑ i ∈ s, (listValue φ (f i) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [listValue_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (NNReal.coe_le_coe.mpr (listValue_add_le φ _ _)).trans (add_le_add le_rfl ih)

theorem listValue_dictionary_le [Nonempty R] (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b : Plane} {δ : ℝ} (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (hlen : dist a b ≤ δ) (Q : Matrix D R K) (U : Matrix R C K) :
    (listValue φ (Q * U) : ℝ) ≤ (Fintype.card R : ℝ) *
      ((matrixEntryCount U : ℝ) / Fintype.card R) ^ (dist a b / δ) := by
  let A (r : R) : Matrix D (Fin 1) K := fun i _ => Q i r
  let V (r : R) : Matrix (Fin 1) C K := fun _ j => U r j
  let s (r : R) := Finset.univ.filter (fun c => U r c ≠ 0)
  have hsum : Q * U = ∑ r, A r * V r := by
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    rw [Matrix.mul_apply, Fintype.sum_unique]
  have hs (r : R) : ∀ i c, c ∉ s r → V r i c = 0 := by
    simp [s, V]
  rw [hsum]
  refine (listValue_sum_le φ _ _).trans ((Finset.sum_le_sum fun r _ =>
    listValue_single_le P hflat φ hp hd (A r) (V r) (s r) (hs r)).trans ?_)
  rw [matrixEntryCount_eq_sum, Nat.cast_sum]
  exact sum_rpow_le_card_mul_mean (fun r => ((s r).card : ℝ)) (fun _ => by positivity)
    (by positivity) ((div_le_one hd).mpr hlen)

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedDelay.lean
section

/-! # Delay dilation in a Vandermonde basis

Evaluate the polynomial transfer numerator at distinct scalar delays. In the
monomial basis on the time slots, truncate the walks just before degree d.
All tails factor through the same s states. Clearing the denominator before
evaluation keeps the family polynomial when the delays coalesce at one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {I O : Type} {s : ℕ} (F : Feedback K I O s)

def delayNumerator (z : K) : Matrix O I K :=
  (F.transferDenom.eval 1)⁻¹ • F.transferNumer.map (evalRingHom z)

theorem delayNumerator_one (h : F.Regular) : delayNumerator F 1 = F.matrix := by
  have hn : F.transferDenom.eval 1 ≠ 0 := by rwa [F.eval_one_transferDenom]
  rw [← F.eval_one_rationalTransfer h]
  ext o i
  simp [delayNumerator, F.eval_rationalTransfer_entry hn, div_eq_mul_inv, mul_comm]

private def delayWeight (z : K) := (F.transferDenom.eval 1)⁻¹ * F.transferDenom.eval z

private def delayState (z : K) :=
  (F.transferDenom.eval 1)⁻¹ • (F.readState * (1 - z • F.stateMatrix).adjugate)

private theorem delay_map_eval {m n : Type*} (M : Matrix m n K) (z : K) :
    M.map ((evalRingHom z).comp C) = M := by
  ext; simp

private theorem delay_direct (z : K) :
    delayNumerator F z = delayWeight F z • F.readInput +
      z • (delayState F z * F.inputMatrix) := by
  unfold delayNumerator delayWeight delayState
  rw [F.map_transferNumer, F.map_statePencil]
  simp only [delay_map_eval, coe_evalRingHom, eval_X, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_smul, mul_comm z (F.transferDenom.eval 1)⁻¹]

private theorem delay_recurrence (z : K) :
    delayState F z = delayWeight F z • F.readState + z • (delayState F z * F.stateMatrix) := by
  have eq : delayState F z * (1 - z • F.stateMatrix) = delayWeight F z • F.readState := by
    unfold delayState delayWeight
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, F.eval_transferDenom z]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at eq
  exact sub_eq_iff_eq_add.mp eq

private def walkCoeff (k : ℕ) : Matrix O I K :=
  fun o i => PowerSeries.coeff k (F.delaySeries o i)

private theorem delay_truncate (z : K) (h : ℕ) :
    delayNumerator F z =
      delayWeight F z • (∑ k ∈ Finset.range (h+1), z^k • walkCoeff F k) +
      z^(h+1) • (delayState F z * (F.stateMatrix ^ h * F.inputMatrix)) := by
  induction h with
  | zero =>
    have hz : walkCoeff F 0 = F.readInput := Matrix.ext F.coeff_zero_delaySeries
    simpa [hz] using delay_direct F z
  | succ h ih =>
    have hs : walkCoeff F (h+1) = F.readState * F.stateMatrix ^ h * F.inputMatrix :=
      Matrix.ext (F.coeff_succ_delaySeries h)
    rw [ih, Finset.sum_range_succ _ (h+1), hs, smul_add, add_assoc]
    congr 1
    conv_lhs => rw [delay_recurrence F z]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, smul_add, smul_comm (z^(h+1)) (delayWeight F z),
      ← Matrix.mul_assoc F.readState, smul_smul (z^(h+1)) z, ← pow_succ, Matrix.mul_assoc (delayState F z),
      ← Matrix.mul_assoc F.stateMatrix, ← pow_succ']

variable {d : ℕ} (t : Fin d → K)

private def delayLeft (o : O) : Matrix (Fin d) (Fin s) K :=
  fun a k => (t a)^d * delayState F (t a) o k

private def delayRight (d : ℕ) (i : I) : Matrix (Fin s) (Fin d) K :=
  fun k j => (F.stateMatrix ^ (d - 1 - j.val) * F.inputMatrix) k i

private def delayShort (o : O) (i : I) : Matrix (Fin d) (Fin d) K :=
  fun a j => (delayWeight F (t a) •
    (∑ k ∈ Finset.range (d - 1 - j.val + 1), (t a)^k • walkCoeff F k)) o i * (t a)^j.val

private theorem delay_basis (o : O) (i : I) :
    Matrix.diagonal (fun a => delayNumerator F (t a) o i) * vandermonde t =
      delayLeft F t o * delayRight F d i + delayShort F t o i := by
  ext a j
  rw [Matrix.diagonal_mul, vandermonde_apply, delay_truncate F _ (d - 1 - j.val),
    Matrix.add_apply, add_mul, add_comm, Matrix.add_apply]
  congr 1
  rw [Matrix.smul_apply, smul_eq_mul, mul_right_comm, ← pow_add,
    show d - 1 - j.val + 1 + j.val = d by omega]
  simp only [delayLeft, delayRight, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem delay_interpolate (ht : Function.Injective t) (o : O) (i : I) :
    Matrix.diagonal (fun a => delayNumerator F (t a) o i) =
      delayLeft F t o * (delayRight F d i * (vandermonde t)⁻¹) +
      delayShort F t o i * (vandermonde t)⁻¹ := by
  have hv := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  rw [← Matrix.mul_assoc, ← Matrix.add_mul, ← delay_basis, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hv, Matrix.mul_one]

variable [Fintype I]

private def walkInputs (d : ℕ) (o : O) : Finset I :=
  (Finset.range d).biUnion fun k =>
    (F.outputSupport k (fun _ : Fin 1 => o)).image (fun x => x 0)

private theorem walkInputs_card (d : ℕ) (o : O) :
    (walkInputs F d o).card ≤ d * 2^d := by
  unfold walkInputs
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _k ∈ Finset.range d, 2^d := by
      apply Finset.sum_le_sum
      intro k hk
      exact Finset.card_image_le.trans ((F.card_outputSupport k 1 _).trans
        (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hk).le))
    _ = _ := by simp

private theorem delayShort_zero (o : O) (i : I) (hi : i ∉ walkInputs F d o) :
    delayShort F t o i = 0 := by
  ext a j
  have hz (k : ℕ) (hk : k ∈ Finset.range (d - 1 - j.val + 1)) : walkCoeff F k o i = 0 := by
    by_contra hn
    apply hi
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hk
      omega), Finset.mem_image.mpr ⟨fun _ => i, ?_, rfl⟩⟩
    simpa [Feedback.outputSupport, Fin.prod_univ_one, walkCoeff] using hn
  simp only [delayShort, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.zero_apply]
  rw [Finset.sum_eq_zero (fun k hk => by rw [hz k hk, mul_zero]), mul_zero, zero_mul]

/-- The tails for all d slots share a factor of width s. A short walk can
reach at most d times 2^d inputs, each with d time coordinates. -/
theorem delay_rank_support [Fintype O] (ht : Function.Injective t) :
    ∃ B Z : Matrix (O × Fin d) (I × Fin d) K,
      B.rank ≤ s ∧ matrixEntryCount Z ≤ (Fintype.card O * d) * (d * 2^d * d) ∧
      Matrix.blockDiagonal (fun a => delayNumerator F (t a)) = B + Z := by
  let L : Matrix (O × Fin d) (Fin s) K := fun oa => delayLeft F t oa.1 oa.2
  let R : Matrix (Fin s) (I × Fin d) K := fun k ib =>
    (delayRight F d ib.1 * (vandermonde t)⁻¹) k ib.2
  let Z : Matrix (O × Fin d) (I × Fin d) K := fun oa ib =>
    (delayShort F t oa.1 ib.1 * (vandermonde t)⁻¹) oa.2 ib.2
  refine ⟨L * R, Z, (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width L), ?_, ?_⟩
  · rw [matrixEntryCount_eq_sum]
    calc
      _ ≤ ∑ _oa : O × Fin d, d * 2^d * d := by
        apply Finset.sum_le_sum
        rintro ⟨o,a⟩ _
        apply le_trans (b := ((walkInputs F d o) ×ˢ (Finset.univ : Finset (Fin d))).card)
        · apply Finset.card_le_card
          rintro ⟨i,b⟩ hi
          simp only [Finset.mem_product, Finset.mem_univ, and_true]
          by_contra h
          exact (Finset.mem_filter.mp hi).2 (by simp [Z, delayShort_zero F t o i h])
        · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_right d (walkInputs_card F d o)
      _ = _ := by simp
  · ext ⟨o,a⟩ ⟨i,b⟩
    have h := congrFun (congrFun (delay_interpolate F t ht o i) a) b
    simpa only [Matrix.blockDiagonal_apply', Matrix.diagonal_apply, Matrix.add_apply,
      Matrix.mul_apply] using! h

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/InverseComplexity.lean
section

/-! # Complexity of the inverse character transform

Choose a symmetric identification with the character group. The inverse matrix
is then the forward matrix with permuted indices and a common output scaling,
both free in the binary linear circuit model.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable (G K : Type*) [AddCommGroup G] [Fintype G] [Field K]

/-- Symmetric self-duality reindexes the inverse into a scalar multiple of the forward matrix. -/
theorem exists_reindex_inverseFourierMatrix (h : Admissible G K) :
    ∃ (R : Character G K ≃ G) (E : G ≃ Character G K), inverseFourierMatrix G K =
      (Fintype.card G : K)⁻¹ • Matrix.reindex R E (fourierMatrix G K) := by
  obtain ⟨e, hs⟩ := exists_symmetric_character_equiv G K h
  let E : G ≃ Character G K := Multiplicative.ofAdd.trans e.toEquiv
  let R : Character G K ≃ G := E.symm.trans (Equiv.neg G)
  refine ⟨R, E, ?_⟩
  ext g χ
  change _ * (χ (Multiplicative.ofAdd (-g)) : K) =
      _ * ↑(E (-g) (Multiplicative.ofAdd (E.symm χ)))
  congr 1
  conv_lhs => rw [← E.apply_symm_apply χ]
  exact congrArg Units.val (hs (E.symm χ) (-g))

/-- Equality of the forward and inverse minimum gate counts. -/
theorem complexity_inverseFourierMatrix (h : Admissible G K) :
    complexity (inverseFourierMatrix G K) = complexity (fourierMatrix G K) := by
  obtain ⟨R, E, he⟩ := exists_reindex_inverseFourierMatrix G K h
  rw [he, complexity_smul _ (inv_ne_zero h.1), complexity_reindex]

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedCoordinates.lean
section

/-! # Symmetric coordinates for the transposed input-output list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix NNReal
noncomputable section

universe u v w
variable {K : Type v} {F : Type w} [Field K] [Field F] {n : ℕ}

theorem block_matrix_as_table (B : FourierBlock.{u,v} K n) :
    ∃ (s : K) (row : Fin n ≃ Character B.G K) (col : Fin n ≃ B.G),
      s ≠ 0 ∧ B.matrix = s • (fourierMatrix B.G K).submatrix row col := by
  unfold FourierBlock.matrix
  split
  · obtain ⟨r, c, he⟩ := exists_reindex_inverseFourierMatrix B.G K B.admissible
    rw [he]
    exact ⟨_, B.points.trans r.symm, B.frequencies.trans c.symm, inv_ne_zero B.admissible.1, rfl⟩
  · exact ⟨1, B.frequencies, B.points, one_ne_zero, (one_smul _ _).symm⟩

theorem block_symmetric_coordinates (B : FourierBlock.{u,v} K n) (f : K →+* F) :
    ∃ (e : Shrink.{0} B.G ≃ Character (Shrink.{0} B.G) F)
      (r c : Shrink.{0} B.G ≃ Fin n) (s : F),
      s ≠ 0 ∧
      let H := (fourierMatrix (Shrink.{0} B.G) F).submatrix e id
      Hᵀ = H ∧ (B.matrix.map f)ᵀ.submatrix r c = s • H := by
  let g : B.G ≃+ Shrink.{0} B.G := Shrink.addEquiv.symm
  let h := (B.admissible.map f).of_groupEquiv g
  obtain ⟨self, hself⟩ := exists_symmetric_character_equiv _ _ h
  let e := Multiplicative.ofAdd.trans self.toEquiv
  obtain ⟨s, row, col, hs, he⟩ := block_matrix_as_table B
  let r := g.symm.toEquiv.trans col.symm
  let ext := (characterExtensionEquiv B.admissible f).trans (characterGroupEquiv g)
  let c := e.trans (ext.symm.trans row.symm)
  let H := (fourierMatrix (Shrink.{0} B.G) F).submatrix e id
  have hsymm : Hᵀ = H := by
    ext i j
    exact congrArg Units.val (hself j i)
  refine ⟨e, r, c, f s, by simpa using f.injective.ne hs, hsymm, ?_⟩
  have hforward : (B.matrix.map f).submatrix c r = f s • H := by
    ext i j
    rw [he]
    change f (s * _) = f s * fourierMatrix (Shrink.{0} B.G) F (e i) j
    rw [map_mul]
    congr 1
    rw [← reindex_fourierMatrix (K := F) g]
    change f (fourierMatrix B.G K (row (row.symm (ext.symm (e i)))) (col (col.symm (g.symm j)))) =
      fourierMatrix B.G F ((characterGroupEquiv g).symm (e i)) (g.symm j)
    rw [row.apply_symm_apply, col.apply_symm_apply]
    have hχ : characterExtensionEquiv B.admissible f (ext.symm (e i)) =
        (characterGroupEquiv g).symm (e i) := (characterExtensionEquiv B.admissible f).apply_symm_apply _
    change fourierMatrix B.G F (characterExtensionEquiv B.admissible f (ext.symm (e i))) (g.symm j) = _
    rw [hχ]
  change ((B.matrix.map f).submatrix c r)ᵀ = f s • H
  rw [hforward, Matrix.transpose_smul, hsymm]

variable {R D : Type} [Fintype R] [Fintype D] [DecidableEq R] [DecidableEq D]

theorem listValue_augmented_reindex
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (M Q : Matrix R R K) (H : Matrix D D K) (r c : D ≃ R) (s : K) (hs : s ≠ 0)
    (he : M.submatrix r c = s • H) :
    listValue φ (Q.submatrix r r * Matrix.fromCols (1 : Matrix D D K) H) ≤
      listValue φ (Q * Matrix.fromCols (1 : Matrix R R K) M) := by
  let e := r.sumCongr c
  let A := (Q * Matrix.fromCols (1 : Matrix R R K) M).submatrix r e
  have ha : A = Q.submatrix r r * Matrix.fromCols (1 : Matrix D D K) (s • H) := by
    unfold A
    rw [Matrix.submatrix_mul _ _ r r e r.bijective, ← he]
    congr 1
    ext i j
    cases j <;> simp [e, Matrix.one_apply]
  let scale := Sum.elim (fun _ : D => (1:K)) (fun _ : D => s⁻¹)
  have hscale : Matrix.of (fun i j => 1 * A i j * scale j) =
      Q.submatrix r r * Matrix.fromCols (1 : Matrix D D K) H := by
    rw [ha, Matrix.mul_fromCols, Matrix.mul_fromCols, Matrix.mul_smul]
    ext i j
    cases j <;> simp [scale, mul_right_comm, hs]
  rw [← hscale]
  exact (listValue_scale_le φ A (fun _ => 1) scale).trans_eq (listValue_reindex φ _ r e)

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/LongMove.lean
section

/-! # Moving the two input legs of the first phase to infinity -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

open Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first-order distance correction when the input leg moves out along a unit ray. -/
theorem tendsto_norm_longMove_sub (p X : E) (hp : ‖p‖ = 1) :
    Tendsto (fun R : ℝ ↦ ‖R • p - X‖ - R) atTop (𝓝 (-⟪p, X⟫)) := by
  have hi : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hd : Tendsto (fun R : ℝ ↦ ‖p - R⁻¹ • X‖ + 1) atTop (𝓝 (1 + 1 : ℝ)) := by
    simpa [hp] using ((tendsto_const_nhds.sub (hi.smul_const X)).norm.add_const 1 :
      Tendsto (fun R : ℝ ↦ ‖p - R⁻¹ • X‖ + 1) atTop (𝓝 (‖p - (0 : ℝ) • X‖ + 1)))
  have hn : Tendsto (fun R : ℝ ↦ R⁻¹ * ‖X‖ ^ 2 - 2 * ⟪p, X⟫) atTop (𝓝 (-2 * ⟪p, X⟫)) := by
    simpa using (hi.mul_const (‖X‖ ^ 2)).sub_const (2 * ⟪p, X⟫)
  have hlim := hn.div hd (by norm_num)
  convert hlim.congr' _ using 1
  · simp; ring
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hnorm : ‖p - R⁻¹ • X‖ = R⁻¹ * ‖R • p - X‖ := by
    have hh : p - R⁻¹ • X = R⁻¹ • (R • p - X) := by
      rw [smul_sub, inv_smul_smul₀ hR.ne']
    rw [hh, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hnorm2 := norm_sub_sq_real (R • p) X
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hp, mul_one, real_inner_smul_left] at hnorm2
  have hdpos : 0 < ‖p - R⁻¹ • X‖ + 1 := by positivity
  simp only [Pi.div_apply]
  rw [div_eq_iff hdpos.ne', hnorm]
  field_simp
  nlinarith

/-- Doubling the total copying cost and subtracting the leading `4R` isolates its
finite correction at the original four sites. -/
private theorem tendsto_longMove_cost (p r A B A' B' : E) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) :
    Tendsto (fun R : ℝ ↦
      (‖R • p - A‖ - R) + (‖R • p - A'‖ - R) - ‖A - A'‖ +
      (‖R • r - B‖ - R) + (‖R • r - B'‖ - R) - ‖B - B'‖) atTop
      (𝓝 (-⟪p,A⟫ + -⟪p,A'⟫ - ‖A-A'‖ + -⟪r,B⟫ + -⟪r,B'⟫ - ‖B-B'‖)) :=
  (((((tendsto_norm_longMove_sub p A hp).add
    (tendsto_norm_longMove_sub p A' hp)).sub_const _).add
      (tendsto_norm_longMove_sub r B hr)).add (tendsto_norm_longMove_sub r B' hr)).sub_const _

private theorem exists_unit_direction [Nontrivial E] (x : E) :
    ∃ p : E, ‖p‖ = 1 ∧ ⟪p, x⟫ = ‖x‖ := by
  by_cases hx : x = 0
  · obtain ⟨y, hy⟩ := exists_ne (0 : E)
    exact ⟨NormedSpace.normalize y, NormedSpace.norm_normalize hy, by simp [hx]⟩
  · exact ⟨NormedSpace.normalize x, NormedSpace.norm_normalize hx, by
      simp [NormedSpace.normalize, real_inner_smul_left,
        sq, norm_ne_zero_iff.mpr hx]⟩

omit [InnerProductSpace ℝ E] in
/-- Apply the three-site copying estimate first to the repeated first index
and then to the repeated second index. -/
theorem two_input_copy_bound (P : (Fin 4 → E) → ℝ) (m : ℝ) (A B A' B' : E)
    (h₁ : ∀ x, P ![x, B, A', B'] ≤ P ![A, B, A', B'] +
      m / 2 * (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖))
    (h₂ : ∀ x y, P ![x, y, A', B'] ≤ P ![x, B, A', B'] +
      m / 2 * (‖y - B‖ + ‖y - B'‖ - ‖B - B'‖)) (x y : E) :
    P ![x, y, A', B'] ≤ P ![A, B, A', B'] + m / 2 *
      (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖ + ‖y - B‖ + ‖y - B'‖ - ‖B - B'‖) := by
  linarith only [h₁ x, h₂ x y]

/-- The long-move implication in the price-forced-by-a-swap proposition. The
force bound may use a different sequence of first matrices for each pair of
unit directions. The `price` can thus be the supremum of the family prices. -/
theorem fourLeg_lowerBound_of_force_and_copy [Nontrivial E] (m : ℝ)
    (price : (Fin 4 → E) → ℝ) (A B A' B' : E)
    (force : ∀ p r : E, ‖p‖ = 1 → ‖r‖ = 1 → ∀ R : ℝ, 0 < R →
      m * (2 * R - (1 / 2 : ℝ) * ⟪p + r, A' + B'⟫) ≤ price ![R • p, R • r, A', B'])
    (copy : ∀ x y : E, price ![x, y, A', B'] ≤ price ![A, B, A', B'] + m / 2 *
      (‖x-A‖ + ‖x-A'‖ - ‖A-A'‖ + ‖y-B‖ + ‖y-B'‖ - ‖B-B'‖)) :
    m / 2 * (‖A-A'‖ + ‖B-B'‖ + ‖A-B'‖ + ‖B-A'‖) ≤ price ![A,B,A',B'] := by
  obtain ⟨p, hp, hpX⟩ := exists_unit_direction (A - B')
  obtain ⟨r, hr, hrX⟩ := exists_unit_direction (B - A')
  have hl := ((tendsto_longMove_cost p r A B A' B' hp hr).const_mul (m / 2)).add_const
    (price ![A, B, A', B'])
  have hh := ge_of_tendsto hl (b := - (m / 2) * ⟪p + r, A' + B'⟫) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h := (force p r hp hr R hR).trans (copy (R • p) (R • r))
    change - (m / 2) * ⟪p + r, A' + B'⟫ ≤ _
    linarith only [h])
  rw [inner_sub_right] at hpX hrX
  simp only [inner_add_left, inner_add_right] at hh
  rw [← hpX, ← hrX]
  linarith only [hh]

/-- The four-leg lower bound for a family, from the limiting normalized force
and the pointwise copying bound. Only the original-placement family price
needs a finite upper bound. -/
theorem family_fourLeg_lowerBound [Nontrivial E] {ι : Type*} [Nonempty ι]
    (m : ℝ) (P : ι → (Fin 4 → E) → ℝ) (A B A' B' : E)
    (hb : BddAbove (Set.range fun j ↦ P j ![A, B, A', B']))
    (hforce : ∀ p r : E, ‖p‖ = 1 → ‖r‖ = 1 →
      IsNormalizedForce m (fun x ↦ ⨆ j, P j x)
        ![p, r, -((1 / 2 : ℝ) • (p+r)), -((1 / 2 : ℝ) • (p+r))])
    (hcopy : ∀ j (x y : E), P j ![x, y, A', B'] ≤ P j ![A, B, A', B'] + m / 2 *
      (‖x-A‖ + ‖x-A'‖ - ‖A-A'‖ + ‖y-B‖ + ‖y-B'‖ - ‖B-B'‖)) :
    m / 2 * (‖A-A'‖ + ‖B-B'‖ + ‖A-B'‖ + ‖B-A'‖) ≤ ⨆ j, P j ![A,B,A',B'] := by
  apply fourLeg_lowerBound_of_force_and_copy m (fun x ↦ ⨆ j, P j x)
  · intro p r hp hr R _
    have h := hforce p r hp hr ![R • p, R • r, A', B']
    rw [Fin.sum_univ_four] at h
    change m * (⟪p, R • p⟫ + ⟪r, R • r⟫ + ⟪-((1 / 2 : ℝ) • (p + r)), A'⟫ +
      ⟪-((1 / 2 : ℝ) • (p + r)), B'⟫) ≤ _ at h
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hp, hr, one_pow,
      mul_one, inner_neg_left, real_inner_smul_left] at h
    rw [inner_add_right]
    linarith only [h]
  · intro x y
    exact ciSup_le fun j ↦ (hcopy j x y).trans (add_le_add_left (le_ciSup hb j) _)

/-- A limiting force of family members bounds the supremum of their prices,
even when the selected matrices depend on the approaching sequence. -/
theorem family_isNormalizedForce_of_tendsto {ι κ : Type*} {l : Filter κ} [l.NeBot]
    {m : ℝ} (P : ι → (Fin 4 → E) → ℝ) (hb : ∀ x, BddAbove (Set.range fun j ↦ P j x))
    (j : κ → ι) (g : κ → Fin 4 → E) (G : Fin 4 → E)
    (hforce : ∀ᶠ k in l, IsNormalizedForce m (P (j k)) (g k))
    (hg : ∀ i, Tendsto (fun k ↦ g k i) l (𝓝 (G i))) :
    IsNormalizedForce m (fun x ↦ ⨆ i, P i x) G := by
  intro x
  apply le_of_tendsto (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦
    (hg i).inner tendsto_const_nhds))
  filter_upwards [hforce] with k hk
  exact (hk x).trans (le_ciSup (hb x) (j k))

/-- A semiperimeter upper bound and a unit boundary force place the next
partial sum in the disk having diameter `[0,p]`. -/
theorem force_mem_diameter_disk_of_semiperimeter (p a : E) (hp : ‖p‖ = 1)
    (h : ∀ (R : ℝ), 0 < R → ∀ v : E,
      R + ⟪a, v⟫ ≤ (‖R • p + v‖ + ‖v‖ + R) / 2) :
    ‖a - (1 / 2 : ℝ) • p‖ ≤ 1 / 2 := by
  let v := a - (1 / 2 : ℝ) • p
  have hlim := (tendsto_norm_longMove_sub p (-v) hp).add_const ‖v‖
  have hbound := ge_of_tendsto hlim (b := 2 * ⟪a, v⟫) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [sub_neg_eq_add]
    linarith only [h R hR v])
  simp only [inner_neg_right, neg_neg] at hbound
  have hsq : ‖v‖ ^ 2 = ⟪a, v⟫ - (1/2 : ℝ) * ⟪p, v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold v
    rw [inner_sub_left, real_inner_smul_left]
  change ‖v‖ ≤ 1 / 2
  nlinarith

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/FirstPhase.lean
section

/-! # The first force of an exact two-phase weighted swap

The rank bounds for the two three-site groupings enter only as semiperimeter
inequalities. They give the diameter-disk restrictions on the internal
forces directly by testing a remote placement in the saturated direction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Saturated boundary forces and the two grouped semiperimeter bounds
determine the internal forces. This formulation also applies after passing
to the limit in a sequence of phase constructions. -/
theorem internal_eq_of_grouped_bounds {m : ℝ} (hm : 0 < m) {p r a b : E}
    (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (hfirst : ∀ A U A' : E,
      m * (⟪p,A⟫_ℝ + ⟪r,U⟫_ℝ + ⟪-a,A'⟫_ℝ + ⟪-b,U⟫_ℝ) ≤
      m / 2 * (‖A-A'‖ + ‖A'-U‖ + ‖U-A‖))
    (hsecond : ∀ B U B' : E,
      m * (⟪a,U⟫_ℝ + ⟪b,B⟫_ℝ + ⟪-r,U⟫_ℝ + ⟪-p,B'⟫_ℝ) ≤
      m / 2 * (‖B'-B‖ + ‖B-U‖ + ‖U-B'‖)) :
    a = (1 / 2 : ℝ) • (p + r) ∧ b = (1 / 2 : ℝ) • (p + r) := by
  have hbalance : a + b = p + r := by
    let v := p + r - (a + b)
    have h : ⟪v,v⟫_ℝ ≤ 0 := by
      have hh := hfirst v v v
      simp only [sub_self, norm_zero, add_zero, mul_zero, inner_neg_left] at hh
      change ⟪p + r - (a + b),v⟫_ℝ ≤ 0
      simp only [inner_sub_left, inner_add_left]
      nlinarith only [hh, hm]
    have hv : p + r - (a + b) = 0 := by
      apply (@inner_self_eq_zero ℝ E _ _ _ _).mp
      exact le_antisymm h real_inner_self_nonneg
    exact (sub_eq_zero.mp hv).symm
  have ha := force_mem_diameter_disk_of_semiperimeter p a hp (by
    intro R hR v
    have h := hfirst (R • p) 0 (-v)
    simp only [inner_zero_right, inner_neg_left, inner_neg_right, neg_neg, add_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one, sub_neg_eq_add,
      sub_zero, norm_neg, zero_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h
    nlinarith only [h, hm])
  have hb := force_mem_diameter_disk_of_semiperimeter p b hp (by
    intro R hR v
    have h := hsecond v 0 (-(R • p))
    rw [show -(R • p) - v = -(R • p + v) by abel] at h
    simp only [inner_zero_right, inner_neg_left, inner_neg_right, neg_neg, zero_add, add_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one, sub_zero,
      norm_neg, zero_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h
    nlinarith only [h, hm])
  have hhalf : ‖(1 / 2 : ℝ) • p‖ ≤ 1 / 2 := by simp [norm_smul, hp]
  apply internal_forces_eq_half hp hr hbalance
  · refine ⟨(1 / 2 : ℝ) • p, hhalf, ?_, ?_⟩
    · rwa [show p - (1 / 2 : ℝ) • p = (1 / 2 : ℝ) • p by module]
    · rwa [show p - a - (1 / 2 : ℝ) • p = -(a - (1 / 2 : ℝ) • p) by module, norm_neg]
  · refine ⟨-((1 / 2 : ℝ) • p), by simpa using hhalf, ?_, ?_⟩
    · rwa [show -p - -((1 / 2 : ℝ) • p) = -((1 / 2 : ℝ) • p) by module, norm_neg]
    · rwa [show b - p - -((1 / 2 : ℝ) • p) = b - (1 / 2 : ℝ) • p by module]

/-- Exact weighted-swap case of the first-phase force extraction. The hypotheses
are the price of the weighted swap, the single-leg movement bound, the contraction
price bound, and the two three-legged rank bounds written as triangle prices. -/
theorem exact_swap_first_phase_force [FiniteDimensional ℝ E] {m : ℝ} (hm : 0 < m)
    {T H D : (Fin 4 → E) → ℝ} (hT : SublinearPrice T) (hH : SublinearPrice H)
    (hD : SublinearPrice D) (hleg : ∀ i v, T (Pi.single i v) ≤ m * ‖v‖)
    (hwire : ∀ A B U V C F, T ![A,B,C,F] ≤ H ![A,B,U,V] + D ![U,V,C,F])
    (h₁ : ∀ A U A' : E, H ![A,U,A',U] ≤ m / 2 * (‖A-A'‖ + ‖A'-U‖ + ‖U-A‖))
    (h₂ : ∀ B U B' : E, D ![U,B,U,B'] ≤ m / 2 * (‖B'-B‖ + ‖B-U‖ + ‖U-B'‖))
    {p r : E} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) (hswap : 4 * m ≤ T ![p,r,-r,-p]) :
    IsNormalizedForce m H
      ![p,r,-((1 / 2 : ℝ) • (p + r)),-((1 / 2 : ℝ) • (p + r))] := by
  let u : Fin 4 → E := ![p,r,-r,-p]
  have hne : u ≠ 0 := by
    intro hu
    have hp0 : p = 0 := congrFun hu 0
    simp [hp0] at hp
  obtain ⟨g, hg, hv, hf⟩ := exists_attaining_normalized_force hT hm hleg hne
  have hd i : ‖u i‖ = 1 := by fin_cases i <;> simp [u, hp, hr]
  have hmatch : g = u := boundary_force_eq_of_saturated hg hd (by
    change 4 * m ≤ T u at hswap
    nlinarith)
  obtain ⟨a,b,hA,hB⟩ := lift_two_phase_force hm hH hD hwire hf
  subst g
  have hfirst (A U A' : E) := (hA ![A,U,A',U]).trans (h₁ A U A')
  have hsecond (B U B' : E) := (hB ![U,B,U,B']).trans (h₂ B U B')
  simp only [Fin.sum_univ_four] at hfirst hsecond
  obtain ⟨ha,hb⟩ := internal_eq_of_grouped_bounds hm hp hr hfirst hsecond
  change IsNormalizedForce m H ![p,r,-a,-b] at hA
  simpa only [ha,hb] using hA

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/Saturation.lean
section

/-! # Rectangle saturation for the finite abelian character table

The weighted swap supplied by the two character-table phases fixes their
boundary forces. The copying bounds allow the two input labels of the first
phase to move independently. Together these give the exact rectangle price.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical RealInnerProductSpace

variable {G : Type} {K : Type*} [Field K] [Fintype G] [Nonempty G]

/-- The rank and support endpoints, the network contraction and the weighted
swap all use the same actual field tensor price. The hypotheses here are the
two copying estimates and the planar sublinearity and common-label bounds. -/
theorem rectanglePrice_eq_of_twoPhases (P : SpectralPlacementPrices K Plane)
    {M : Matrix G G K} (hM : M ≠ 0) (hph : TwoPhasesGiveWeightedSwap M)
    (hsub : ∀ T : Raw.{0} (Fin 4) K, SublinearPrice (P.price T))
    (hcommon : ∀ x : Fin 4 → Plane, fourierPhasePrice P M x ≤
      Real.logb 2 (Fintype.card G)/2 *
        (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖))
    (hcopySwap : ∀ (w : G × G → Kˣ) (p r : Plane), ‖p‖ = 1 → ‖r‖ = 1 →
      P.price (copiedSwapRaw fun j ↦ (w j : K)) (fun j ↦ j.elim 0 (![p,r,-r,-p] : Fin 4 → Plane))
        ≤ P.price (swapRaw fun j ↦ (w j : K)) ![p,r,-r,-p])
    (hmove : ∀ A B A' B' x y : Plane, fourierPhasePrice P M ![x,y,A',B'] ≤
      fourierPhasePrice P M ![A,B,A',B'] + Real.logb 2 (Fintype.card G)/2 *
      (‖x-A‖ + ‖x-A'‖ - ‖A-A'‖ + ‖y-B‖ + ‖y-B'‖ - ‖B-B'‖))
    {L W : ℝ} (hL : 0 ≤ L) :
    rectanglePrice (fourierPhasePrice P) M L W =
      (L + Real.sqrt (L^2 + W^2)) * Real.logb 2 (Fintype.card G) := by
  let m := Real.logb 2 (Fintype.card G)
  let H := fourierPhasePrice P M
  have dims (i : Fin 4) : Fintype.card (phaseLeg G G i) = Fintype.card G := by
    fin_cases i <;> rfl
  have hu := rectanglePrice_le_of_common_labels (W := W) hL hcommon
  have hm : 0 ≤ m := Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := G))
  rcases hm.eq_or_lt with hzero | hpos
  · have h := P.transport (phaseRaw M) (rectangleSites L W) (fun _ ↦ 0)
    rw [P.collapsed] at h
    change dist (rectanglePrice (fourierPhasePrice P) M L W) 0 ≤
      ∑ i, dist _ _ * Real.logb 2 (Fintype.card (phaseLeg G G i)) at h
    simp only [dims, ← show (0:ℝ) = Real.logb 2 (Fintype.card G) from hzero,
      mul_zero, Finset.sum_const_zero] at h ⊢
    exact dist_le_zero.mp h
  obtain ⟨w, hnet⟩ := hph.exists_price_le P hM
  let S := swapRaw (fun j ↦ (w j : K))
  have hgroups := grouped_phase_semiperimeters
    (common_labels_le_at_center (hsub (phaseRaw M)).add_le (P.collapsed (phaseRaw M)) hcommon)
  have hforce (p r : Plane) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) :
      IsNormalizedForce m H ![p,r,-((1/2 : ℝ) • (p+r)),-((1/2 : ℝ) • (p+r))] := by
    apply exact_swap_first_phase_force hpos (hsub S) (hsub (phaseRaw M)) (hsub (phaseRaw M))
      (spectralPrice_single_le_of_logCard_le P S (fun i ↦ by
        change Real.logb 2 (Fintype.card (phaseLeg G G i)) ≤ m
        rw [dims])) hnet hgroups.1 hgroups.2 hp hr
    exact weightedSwap_diameter_lower P w hp hr (hcopySwap w p r hp hr)
  apply rectanglePrice_eq_of_four_legs hL hu
  intro x
  let xs : Fin 4 → Plane := ![x 0,x 1,x 2,x 3]
  have he : xs = x := by funext j; fin_cases j <;> rfl
  have hf := family_fourLeg_lowerBound m (fun _ : Unit ↦ H) (x 0) (x 1) (x 2) (x 3)
    (by simp) (by simpa only [ciSup_const] using hforce) (fun _ a b ↦ hmove _ _ _ _ a b)
  change _ ≤ ⨆ _ : Unit, H xs at hf
  simpa only [ciSup_const, he, dist_eq_norm] using hf

end

end FiniteFourier
end LinearAlgebra
end OAI

end

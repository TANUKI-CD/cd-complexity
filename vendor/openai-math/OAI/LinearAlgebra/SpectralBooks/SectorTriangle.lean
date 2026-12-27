-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.StudentThreshold
import OAI.Probability.SpanningForest.CauchyBinet
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.WireRoot
import OAI.LinearAlgebra.SpectralBooks.StudentOptimizer
import OAI.LinearAlgebra.SpectralBooks.Sector

-- OAI/LinearAlgebra/SpectralBooks/Fermion/PascalBinet.lean
section

/-! # Cauchy–Binet factorization of the fermion Gram minors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset Matrix

private theorem stateMinor_of_card (f : ℕ → ℕ → ℤ) {I J : Finset ℕ} {k : ℕ}
    (hI : I.card = k) (hJ : J.card = k) :
    stateMinor f I J =
      (Matrix.of fun i j : Fin k ↦ f (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j)).det := by
  subst k
  rw [stateMinor, dite_eq_left hJ]

private theorem sum_powersetCard_fin_val {M : Type*} [AddCommMonoid M] (N k : ℕ)
    (F : Finset ℕ → M) :
    ∑ S ∈ (univ : Finset (Fin N)).powersetCard k, F (S.map Fin.valEmbedding) =
      ∑ S ∈ (range N).powersetCard k, F S := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
  rfl

/-- Sorted column indices of a subset of `Fin N` agree with the sorted natural indices. -/
private theorem orderEmb_map_val {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k)
    (i : Fin k) :
    (S.orderEmbOfFin hS i : ℕ) =
      (S.map Fin.valEmbedding).orderEmbOfFin ((card_map _).trans hS) i := by
  apply congrFun (orderEmbOfFin_unique _ _ (Fin.val_strictMono.comp (S.orderEmbOfFin hS).strictMono))
  intro j
  exact mem_map.mpr ⟨_, S.orderEmbOfFin_mem hS j, rfl⟩

/-- The fully contracted binomial minor factors through the exterior Pascal matrix.
The cutoff can be chosen using the largest occupied mode of the left state alone. -/
theorem pascal_gram_minor {N : ℕ} {I J : Finset ℕ} (hI : I ⊆ range N) :
    stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J =
      ∑ S ∈ (range N).powerset, pascalMinor I S * pascalMinor J S := by
  classical
  by_cases hJ : J.card = I.card
  · let A : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun i k ↦ ((I.orderEmbOfFin rfl i).choose k : ℤ)
    let B : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun j k ↦ ((J.orderEmbOfFin hJ j).choose k : ℤ)
    have hgram : stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J = (A * B.transpose).det := by
      rw [stateMinor_of_card _ rfl hJ]
      congr 1
      ext i j
      change _ = ∑ k : Fin N, _
      exact ((Fin.sum_univ_eq_sum_range _ _).trans <|
        pascal_gram_entry (j := J.orderEmbOfFin hJ j) (mem_range.mp (hI (I.orderEmbOfFin_mem rfl i)))).symm
    rw [hgram, Problem336.CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
    let F := fun S ↦ pascalMinor I S * pascalMinor J S
    calc
      _ = ∑ S ∈ (univ : Finset (Fin N)).powersetCard I.card, F (S.map Fin.valEmbedding) := by
        apply sum_congr rfl
        intro S hS
        have hc := (mem_powersetCard.mp hS).2
        let e := (S.orderIsoOfFin hc).toEquiv
        let col := fun i : Fin I.card ↦ S.orderEmbOfFin hc i
        have hA : (A.submatrix id col).det = pascalMinor I (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ rfl ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, A, col, orderEmb_map_val]
        have hB : (B.submatrix id col).det = pascalMinor J (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ hJ ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, B, col, orderEmb_map_val]
        rw [← Matrix.det_submatrix_equiv_self e]
        change ((B.transpose * A).submatrix col col).det = _
        rw [← Matrix.submatrix_mul_equiv B.transpose A col (Equiv.refl _) col, Matrix.det_mul]
        change ((B.submatrix id col).transpose).det * (A.submatrix id col).det = _
        rw [Matrix.det_transpose, hA, hB, mul_comm]
      _ = ∑ S ∈ (range N).powersetCard I.card, F S := sum_powersetCard_fin_val ..
      _ = _ := by
        apply sum_subset (by simp [powersetCard_eq_filter])
        intro S hS hout
        have hc : S.card ≠ I.card := fun h ↦ hout (mem_powersetCard.mpr ⟨mem_powerset.mp hS, h⟩)
        simp [F, pascalMinor, stateMinor, hc]
  · rw [stateMinor, dite_eq_right hJ]
    symm
    apply sum_eq_zero
    intro S _
    by_cases hS : S.card = I.card
    · have hSJ : S.card ≠ J.card := fun h ↦ hJ (h.symm.trans hS)
      simp [pascalMinor, stateMinor, hSJ]
    · simp [pascalMinor, stateMinor, hS]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/PascalInverse.lean
section

/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Matrix Finset

private noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

private theorem det_pascalMatrix (H : ℕ) : (pascalMatrix H).det = 1 := by
  classical
  let w (i : Label H) := weight i.val
  have ht : (pascalMatrix H).transpose.BlockTriangular w := by
    intro i j hj
    change pascalMinor j.val i.val = 0
    by_contra hn
    rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
    · simp only [w, he, lt_self_iff_false] at hj
    · exact he.not_gt hj
  have hblock (a : ℕ) : ((pascalMatrix H).transpose.toSquareBlock w a) = 1 := by
    ext i j
    by_cases he : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact pascalMinor_self i.val.val
    · rw [Matrix.one_apply_ne he]
      change pascalMinor j.val.val i.val.val = 0
      by_contra hn
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with hval | hlt
      · exact he (Subtype.ext (Subtype.ext hval.symm))
      · exact hlt.ne (i.property.trans j.property.symm)
  rw [← Matrix.det_transpose, ht.det]
  simp [hblock]

private theorem gram_pairing (H : ℕ) :
    (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) =
      (Matrix.diagonal (fun i : Label H ↦ pairingSign i.val)) *
        (pascalMatrix H * (pascalMatrix H).transpose) := by
  classical
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, pairing, Matrix.mul_apply,
    Matrix.transpose_apply, pascalMatrix]
  congr 1
  have hset {S : Finset ℕ} (hS : S ∈ (states (H : ℤ)).erase ∅) : S ⊆ range H := by
    intro k hk
    exact mem_range.mpr ((mode_lt_weight hk).trans_le (label_weight_le ⟨S,hS⟩))
  rw [pascal_gram_minor (hset i.property)]
  change _ = ∑ a : Label H, pascalMinor i.val a.val * pascalMinor j.val a.val
  rw [Finset.sum_coe_sort ((states (H : ℤ)).erase ∅) (fun S ↦ pascalMinor i.val S * pascalMinor j.val S)]
  symm
  apply sum_subset (fun S hS ↦ mem_powerset.mpr (hset hS))
  intro S _ hS
  by_cases hn : pascalMinor i.val S = 0
  · simp [hn]
  · apply False.elim (hS _)
    apply mem_erase.mpr
    constructor
    · intro h0
      subst S
      have hc : (∅ : Finset ℕ).card ≠ i.val.card := by
        simpa using (label_nonempty i).card_pos.ne
      exact hn (by rw [pascalMinor, stateMinor, dite_eq_right hc])
    · rw [mem_states, Int.ofNat_le]
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
      · exact he ▸ label_weight_le i
      · exact he.le.trans (label_weight_le i)

/-- The finite truncated coefficient pairing admits an integral left inverse
for all energy cutoffs, including an empty label set. -/
theorem pairing_left_inverse (H : ℕ) :
    ∃ A : Matrix (Label H) (Label H) ℤ,
      A * (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) = 1 := by
  classical
  apply IsUnit.exists_left_inv
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [gram_pairing, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_pascalMatrix, mul_one, mul_one, Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  exact fun i ↦ IsUnit.pow _ (isUnit_one.neg)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/FermionCrossing.lean
section

/-! # From the integral field identity to the shifted crossing over every field -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace Fermion

open Filter
open scoped Topology

/-- The two integral channels give the finite crossing in every characteristic. -/
theorem crossing_of_truncated (h : TruncatedIdentity) (H E : ℕ) (s : ℤ)
    (K : Type*) [Field K] :
    Nonempty (ShiftedCrossing.Factorization K (Fintype.card (Label H)) (states E).card
      ((H+1)^3 * (states (E+H+2*s)).card) ((H+1)^3 * (states (E+H-2*s)).card)) := by
  obtain ⟨B, hB⟩ := pairing_left_inverse H
  rw [card_label]
  refine finite_factorization (coefficientIdentity_of_truncated h) ?_ H E s B hB K
  intro i j hij
  simp [pairing, stateMinor, Ne.symm hij]

/-- The two shifted square-root rates follow from the field identity and the
computed asymptotic number of states below each energy. -/
theorem asymptoticFactorizations_of_truncated (h : TruncatedIdentity) (K : Type*) [Field K] :
    ShiftedCrossing.AsymptoticFactorizations K := by
  intro t u δ ht hu hlo hhi
  obtain ⟨H, E, s, hpos, hx, hy, hp, hm⟩ := exists_scaled_dimensions t u δ ht hu hlo hhi
  let rp (n : ℕ) := (H n+1)^3 * (states ((E n : ℤ)+H n+2*s n)).card
  let rm (n : ℕ) := (H n+1)^3 * (states ((E n : ℤ)+H n-2*s n)).card
  refine ⟨fun n ↦ Fintype.card (Label (H n)), fun n ↦ (states (E n)).card, rp, rm,
    fun n ↦ Real.logb 2 (rp n) / n, fun n ↦ Real.logb 2 (rm n) / n, ?_, hx, hy,
    Eventually.of_forall (fun _ ↦ ⟨le_rfl, le_rfl⟩), hp, hm⟩
  filter_upwards [hpos] with n hn
  exact ⟨hn.1, hn.2, crossing_of_truncated h _ _ _ _⟩

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SectorTriangle.lean
section

/-! # The seminorm on the parameter triangle of a bounded sector -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

/-- Convex radius ranges give convex sector domains. -/
theorem convex_sectorDomain {D : Set ℝ} (hD : Convex ℝ D) : Convex ℝ (sectorDomain D) := by
  intro p hp q hq a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  change (a*p.1+b*q.1)+(a*p.2+b*q.2) ∈ D
  rw [show (a*p.1+b*q.1)+(a*p.2+b*q.2) = a*(p.1+p.2)+b*(q.1+q.2) by ring]
  exact hD hp.2.2 hq.2.2 ha hb hab

/-- Every positive-radius sector triangle contains an open rectangle. -/
theorem sectorDomain_Icc_interior_nonempty {R : ℝ} (hR : 0 < R) :
    (interior (sectorDomain (Icc 0 R))).Nonempty := by
  let U := Ioo 0 (R/2) ×ˢ Ioo 0 (R/2)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ sectorDomain (Icc 0 R) := by
    intro p hp
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hp
    exact ⟨hx.le, hy.le, add_nonneg hx.le hy.le, by linarith⟩
  refine ⟨(R/4,R/4), interior_maximal hsub hU ?_⟩
  have hquarter : R/4 ∈ Ioo 0 (R/2) := ⟨by linarith, by linarith⟩
  exact ⟨hquarter, hquarter⟩

variable {X : Type*} [MetricSpace X]

/-- Distances in the bounded sector, including its edges, are given by a single seminorm. -/
theorem sectorMap_triangle_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c*r) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p ∈ sectorDomain (Icc 0 R), ∀ q ∈ sectorDomain (Icc 0 R),
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p-q) := by
  let H := sectorMap g a b
  have hfrac {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R))
      (hq : q ∈ sectorDomain (Icc 0 R)) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Icc _ _) ha hb hsep hp hq ht]
    exact sectorSegment_fraction g _ _ ht
  apply convex_seminorm_of_affine (convex_sectorDomain (convex_Icc _ _))
    (sectorDomain_Icc_interior_nonempty hR) H
  · exact fun _ hp _ hq _ ht ↦ (hfrac hp hq ht).1
  · intro z hz p hp q hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac hz hp ht) (hfrac hz hq ht)

end SpectralBooks
end LinearAlgebra
end OAI

end

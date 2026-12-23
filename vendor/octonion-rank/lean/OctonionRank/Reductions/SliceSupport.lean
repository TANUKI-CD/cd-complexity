module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import OctonionRank.Algebra
public import OctonionRank.LowerBound.EssentialLabels

@[expose] public section

namespace OctonionRank

open scoped BigOperators

variable {F : Type*} [Field F] {m n k r : ℕ}
variable {T : Tensor m n k F}

noncomputable def activeVectorLabels (v : Fin r → Vec m F) (x : Vec m F) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i => dot (v i) x ≠ 0

theorem mem_activeVectorLabels (v : Fin r → Vec m F) (x : Vec m F) (i : Fin r) :
    i ∈ activeVectorLabels v x ↔ dot (v i) x ≠ 0 := by
  classical
  simp [activeVectorLabels]

/-- Positions with nonzero first evaluation. Multiplicities are counted by position. -/
noncomputable def activeLabels (d : Decomposition T r) (x : Vec m F) : Finset (Fin r) :=
  activeVectorLabels d.a x

theorem mem_activeLabels (d : Decomposition T r) (x : Vec m F) (i : Fin r) :
    i ∈ activeLabels d x ↔ dot (d.a i) x ≠ 0 :=
  mem_activeVectorLabels d.a x i

/-- The columns of the slice are its outputs on coordinate basis inputs. -/
def firstSlice (T : Tensor m n k F) (x : Vec m F) : Matrix (Fin k) (Fin n) F :=
  fun o j => eval T x (Pi.single j 1) o

def inputRows (d : Decomposition T r) (S : Finset (Fin r)) :
    Matrix ↥S (Fin n) F := fun i j => d.b i.1 j

def outputColumns (d : Decomposition T r) (S : Finset (Fin r)) :
    Matrix (Fin k) ↥S F := fun o i => d.c i.1 o

noncomputable def activeWeights (d : Decomposition T r) (x : Vec m F) :
    Matrix ↥(activeLabels d x) ↥(activeLabels d x) F := by
  classical
  exact Matrix.diagonal fun i => dot (d.a i.1) x

theorem firstSlice_factorization (d : Decomposition T r) (x : Vec m F) :
    firstSlice T x =
      outputColumns d (activeLabels d x) * activeWeights d x *
        inputRows d (activeLabels d x) := by
  classical
  ext o j
  have hsum : ∑ i ∈ activeLabels d x, dot (d.a i) x * d.b i j * d.c i o =
      ∑ i, dot (d.a i) x * d.b i j * d.c i o := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hz : dot (d.a i) x = 0 := by
      have hn : ¬ dot (d.a i) x ≠ 0 := fun h => hi ((mem_activeLabels d x i).2 h)
      exact not_not.mp hn
    simp [hz]
  have hdot (a : Vec n F) : dot a (Pi.single j 1) = a j := by
    simp [dot, Pi.single_apply, mul_ite]
  have he := congrFun (d.eval_eq x (Pi.single j 1)) o
  change eval T x (Pi.single j 1) o = _
  simp only [hdot] at he
  rw [he, Matrix.mul_apply]
  simp only [activeWeights, Matrix.mul_diagonal, outputColumns, inputRows]
  rw [Finset.sum_coe_sort (activeLabels d x)
    (fun i => d.c i o * dot (d.a i) x * d.b i j)]
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Sylvester's bound, with the middle dimension equal to the number of active labels. -/
theorem activeWeights_det_ne_zero (d : Decomposition T r) (x : Vec m F) :
    (activeWeights d x).det ≠ 0 := by
  classical
  rw [activeWeights, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact (mem_activeLabels d x i.1).1 i.2

theorem firstSlice_active_rank_lower (d : Decomposition T r) (x : Vec m F) :
    (outputColumns d (activeLabels d x)).rank +
      (inputRows d (activeLabels d x)).rank ≤
      (firstSlice T x).rank + (activeLabels d x).card := by
  classical
  rw [firstSlice_factorization d x]
  have h := Matrix.rank_mul_ge
    (outputColumns d (activeLabels d x) * activeWeights d x)
    (inputRows d (activeLabels d x))
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (activeWeights_det_ne_zero d x)] at h
  simpa using h

theorem firstSlice_rank_le_active (d : Decomposition T r) (x : Vec m F) :
    (firstSlice T x).rank ≤ (outputColumns d (activeLabels d x)).rank ∧
      (firstSlice T x).rank ≤ (inputRows d (activeLabels d x)).rank := by
  classical
  rw [firstSlice_factorization]
  exact ⟨(Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _),
    Matrix.rank_mul_le_right _ _⟩

theorem inputRows_rank (d : Decomposition T r) (S : Finset (Fin r)) :
    (inputRows d S).rank = Module.finrank F (labelSpan (F := F) d.b S) := by
  have h : Set.range (inputRows d S).row = d.b '' (S : Set (Fin r)) := by
    ext u
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩,
      fun ⟨i, hi, hu⟩ => ⟨⟨i, hi⟩, hu⟩⟩
  rw [Matrix.rank_eq_finrank_span_row, labelSpan, h]

theorem outputColumns_rank (d : Decomposition T r) (S : Finset (Fin r)) :
    (outputColumns d S).rank = Module.finrank F (labelSpan (F := F) d.c S) := by
  have h : Set.range (outputColumns d S).col = d.c '' (S : Set (Fin r)) := by
    ext u
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩,
      fun ⟨i, hi, hu⟩ => ⟨⟨i, hi⟩, hu⟩⟩
  rw [Matrix.rank_eq_finrank_span_cols, labelSpan, h]

theorem firstSlice_zorn_mulVecLin (x : Vec 8 F) :
    (firstSlice zornTensor x).mulVecLin = zornLeft x := by
  classical
  apply LinearMap.ext
  intro y
  funext o
  have hy : (∑ j, y j • (Pi.single j 1 : Vec 8 F)) = y := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have h := congrFun (congrArg (zornLeft x) hy) o
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  change (∑ j, y j * zorn x (Pi.single j 1) o) = zorn x y o at h
  change (∑ j, eval zornTensor x (Pi.single j 1) o * y j) = zorn x y o
  simpa only [eval_zornTensor, mul_comm] using h

theorem firstSlice_zorn_rank_at_null {x : Vec 8 F} (hx : x ≠ 0) (hn : zornNorm x = 0) :
    (firstSlice zornTensor x).rank = 4 := by
  rw [Matrix.rank, firstSlice_zorn_mulVecLin]
  exact zornLeft_four_at_null hx hn

theorem firstSlice_zorn_rank_at_regular {x : Vec 8 F} (hn : zornNorm x ≠ 0) :
    (firstSlice zornTensor x).rank = 8 := by
  rw [Matrix.rank, firstSlice_zorn_mulVecLin]
  have htop : LinearMap.range (zornLeft x) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro v
    refine ⟨(zornNorm x)⁻¹ • zorn (zornConjugate x) v, ?_⟩
    rw [map_smul]
    change (zornNorm x)⁻¹ • zorn x (zorn (zornConjugate x) v) = v
    rw [zorn_left_conjugate, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end OctonionRank

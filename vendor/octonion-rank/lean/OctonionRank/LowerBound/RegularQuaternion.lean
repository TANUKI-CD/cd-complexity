module

public import OctonionRank.LowerBound.HyperbolicFrames
public import OctonionRank.LowerBound.QuaternionRestriction

@[expose] public section

namespace OctonionRank

variable {F : Type*} [Field F]

def zornStandardQuadFrame : ZornQuadFrame F where
  u₁ := Pi.single 0 1
  v₁ := Pi.single 7 1
  u₂ := Pi.single 1 1
  v₂ := Pi.single 4 (-1)
  nullu₁ := by simp [zornNorm]
  nullv₁ := by simp [zornNorm]
  nullu₂ := by simp [zornNorm]
  nullv₂ := by simp [zornNorm]
  polar₁ := by simp [zornPolar]
  polar₂ := by simp [zornPolar]
  orthou₂ := by simp [zornPolar]
  orthov₂ := by simp [zornPolar]

theorem column_quaternionRestrictionMatrix (j : Fin 4) :
    (quaternionRestrictionMatrix : Matrix (Fin 8) (Fin 4) F).col j =
      ![(zornStandardQuadFrame (F := F)).u₁, zornStandardQuadFrame.u₂,
        -zornStandardQuadFrame.v₂, zornStandardQuadFrame.v₁] j := by
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [quaternionRestrictionMatrix, Matrix.col, zornStandardQuadFrame]

/-- A restriction whose column space is norm-regular of dimension at least
four contains a transported standard quaternion restriction. -/
theorem zorn_regular_restriction_lower [IsAlgClosed F] {n : ℕ}
    (W : Matrix (Fin 8) (Fin n) F)
    (hW : ZornPolarRegular (LinearMap.range W.mulVecLin))
    (hDim : 4 ≤ Module.finrank F (LinearMap.range W.mulVecLin)) :
    14 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) W) := by
  obtain ⟨q, hqu₁, hqv₁, hqu₂, hqv₂⟩ := zorn_exists_quad_frame hW hDim
  obtain ⟨g, hgu₁, hgv₁, hgu₂, hgv₂⟩ := zorn_autotopy_maps_quad_frame zornStandardQuadFrame q
  let D : Matrix (Fin 8) (Fin 4) F := quaternionRestrictionMatrix
  let V : Matrix (Fin 8) (Fin 4) F := fun i j => g.first (D.col j) i
  have hV : ∀ x, V.mulVec x = g.first (D.mulVec x) := by
    intro x
    rw [Matrix.mulVec_eq_sum, Matrix.mulVec_eq_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [op_smul_eq_smul, map_smul]
    rfl
  have hRange : LinearMap.range V.mulVecLin ≤ LinearMap.range W.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change g.first (D.col j) ∈ LinearMap.range W.mulVecLin
    change g.first (quaternionRestrictionMatrix.col j) ∈ LinearMap.range W.mulVecLin
    rw [column_quaternionRestrictionMatrix]
    fin_cases j
    · exact hgu₁ ▸ hqu₁
    · exact hgu₂ ▸ hqu₂
    · change g.first (-zornStandardQuadFrame.v₂) ∈ LinearMap.range W.mulVecLin
      rw [map_neg, hgv₂]
      exact Submodule.neg_mem _ hqv₂
    · exact hgv₁ ▸ hqv₁
  exact (zorn_quaternion_restriction_lower_of_autotopy V g hV).trans
    (tensorRank_restrict_le_of_range_le zornTensor W V hRange)

end OctonionRank

module

public import OctonionRank.LowerBound.NonNullRestriction
public import OctonionRank.LowerBound.RegularQuaternion
public import OctonionRank.Reductions.ScalarTransport

@[expose] public section

/-! Restrictions indexed by subspaces of the first factor. The choice of
basis is used only to express the restriction as a coordinate tensor. -/
namespace OctonionRank
open Module

variable {F : Type*} [Field F]

noncomputable def restrictionMatrix {n : ℕ} (U : Submodule F (Vec 8 F))
    (h : finrank F U = n) : Matrix (Fin 8) (Fin n) F :=
  LinearMap.toMatrix' (U.subtype.comp (finBasisOfFinrankEq F U h).equivFun.symm.toLinearMap)

theorem restrictionMatrix_injective {n : ℕ} (U : Submodule F (Vec 8 F)) (h : finrank F U = n) :
    Function.Injective (restrictionMatrix U h).mulVecLin := by
  have he : (restrictionMatrix U h).mulVecLin =
      U.subtype.comp (finBasisOfFinrankEq F U h).equivFun.symm.toLinearMap :=
    Matrix.toLin'_toMatrix' _
  rw [he]
  exact Subtype.val_injective.comp (finBasisOfFinrankEq F U h).equivFun.symm.injective

@[simp] theorem restrictionMatrix_range {n : ℕ} (U : Submodule F (Vec 8 F))
    (h : finrank F U = n) : (restrictionMatrix U h).mulVecLin.range = U := by
  have he : (restrictionMatrix U h).mulVecLin =
      U.subtype.comp (finBasisOfFinrankEq F U h).equivFun.symm.toLinearMap :=
    Matrix.toLin'_toMatrix' _
  rw [he, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (finBasisOfFinrankEq F U h).equivFun.symm.surjective,
    Submodule.map_top, Submodule.range_subtype]

noncomputable def zornRestriction (U : Submodule F (Vec 8 F)) :=
  restrictTensor (zornTensor : Tensor 8 8 8 F) (restrictionMatrix U rfl)

/-- Coordinates of a vector with respect to the chosen restriction basis. -/
noncomputable def restrictionCoordinates (U : Submodule F (Vec 8 F)) :
    U ≃ₗ[F] Vec (finrank F U) F := (finBasisOfFinrankEq F U rfl).equivFun

@[simp] theorem restrictionMatrix_coordinates (U : Submodule F (Vec 8 F)) (x : U) :
    (restrictionMatrix U rfl).mulVecLin (restrictionCoordinates U x) = x.val := by
  have he : (restrictionMatrix U rfl).mulVecLin =
      U.subtype.comp (restrictionCoordinates U).symm.toLinearMap :=
    Matrix.toLin'_toMatrix' _
  rw [he]
  change ((restrictionCoordinates U).symm (restrictionCoordinates U x)).val = _
  rw [LinearEquiv.symm_apply_apply]

noncomputable def restrictionFactor {U : Submodule F (Vec 8 F)} {r : ℕ}
    (d : Decomposition (zornRestriction U) r) (i : Fin r) : Module.Dual F U :=
  (dotLinear (d.a i)).comp (restrictionCoordinates U).toLinearMap

theorem restrictionFactors_separate {U : Submodule F (Vec 8 F)} {r : ℕ}
    (d : Decomposition (zornRestriction U) r) (x : U) (hx : x ≠ 0) :
    ∃ i, restrictionFactor d i x ≠ 0 :=
  firstFactors_restriction_separate _ (restrictionMatrix_injective U rfl) d
    (fun e => hx ((restrictionCoordinates U).injective (e.trans (map_zero _).symm)))

theorem zornRestriction_capacity_of_le {U V : Submodule F (Vec 8 F)} {r : ℕ}
    (hUV : U ≤ V) (d : Decomposition (zornRestriction V) r) (S : Finset (Fin r))
    (h : ∀ i ∈ S, ∀ x : U, restrictionFactor d i (Submodule.inclusion hUV x) = 0) :
    S.card + tensorRank (zornRestriction U) ≤ r := by
  classical
  let e := (restrictionCoordinates V).toLinearMap.comp
    ((Submodule.inclusion hUV).comp (restrictionCoordinates U).symm.toLinearMap)
  let A := LinearMap.toMatrix' e
  let W := restrictionMatrix V rfl
  let Q := restrictionMatrix U rfl
  have he : A.mulVecLin = e := Matrix.toLin'_toMatrix' e
  have hMul : W * A = Q := by
    apply Matrix.toLin'.injective
    change (W * A).mulVecLin = Q.mulVecLin
    rw [Matrix.mulVecLin_mul, he]
    apply LinearMap.ext
    intro x
    change W.mulVecLin (restrictionCoordinates V
      (Submodule.inclusion hUV ((restrictionCoordinates U).symm x))) = Q.mulVecLin x
    rw [restrictionMatrix_coordinates]
    have hQ := restrictionMatrix_coordinates U ((restrictionCoordinates U).symm x)
    rw [LinearEquiv.apply_symm_apply] at hQ
    exact hQ.symm
  have hS : S ⊆ killedTerms d A := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j => ?_⟩
    change dot (d.a i) (A.col j) = 0
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVecLin_apply, he]
    exact h i hi ((restrictionCoordinates U).symm (Pi.single j 1))
  have hb := capacity_inequality d A _ le_rfl
  change (killedTerms d A).card + tensorRank (restrictTensor
    (restrictTensor (zornTensor : Tensor 8 8 8 F) W) A) ≤ r at hb
  rw [restrictTensor_mul, hMul] at hb
  exact (Nat.add_le_add_right (Finset.card_le_card hS) _).trans hb

theorem zornRestriction_rank_mono {U V : Submodule F (Vec 8 F)} (h : U ≤ V) :
    tensorRank (zornRestriction U) ≤ tensorRank (zornRestriction V) := by
  apply tensorRank_restrict_le_of_range_le zornTensor
  simpa only [restrictionMatrix_range] using h

theorem zornRestriction_rank_ge_of_nonnull [IsAlgClosed F]
    {U : Submodule F (Vec 8 F)} (hd : 3 ≤ finrank F U) {x : Vec 8 F}
    (hx : x ∈ U) (hq : zornNorm x ≠ 0) :
    finrank F U + 9 ≤ tensorRank (zornRestriction U) := by
  let W := restrictionMatrix U rfl
  obtain ⟨t, ht⟩ : x ∈ W.mulVecLin.range := by
    rw [restrictionMatrix_range]
    exact hx
  exact zorn_nonnul_injective_restriction_lower _ W (restrictionMatrix_injective U rfl) hd t
    (by change zornNorm (W.mulVecLin t) ≠ 0; rw [ht]; exact hq)

theorem zornRestriction_rank_ge_quaternion [IsAlgClosed F]
    {U : Submodule F (Vec 8 F)} (hU : ZornPolarRegular U) (hd : 4 ≤ finrank F U) :
    14 ≤ tensorRank (zornRestriction U) := by
  let W := restrictionMatrix U rfl
  have hW : W.mulVecLin.range = U := restrictionMatrix_range U rfl
  exact zorn_regular_restriction_lower W
    ((congrArg ZornPolarRegular hW).mpr hU)
    (hd.trans_eq (congrArg (fun V : Submodule F (Vec 8 F) => finrank F V) hW).symm)

theorem zornRestriction_rank_ge_tangent {U : Submodule F (Vec 8 F)} {u z : Vec 8 F}
    (hu : u ∈ U) (hz : z ∈ U) (huq : zornNorm u ≠ 0) (hz0 : z ≠ 0)
    (hzq : zornNorm z = 0) (huz : zornPolar u z = 0) :
    12 ≤ tensorRank (zornRestriction U) := by
  apply (zorn_tangent_pair_restriction_lower huq hz0 hzq huz).trans
  apply tensorRank_restrict_le_of_range_le zornTensor
  rw [restrictionMatrix_range, Matrix.range_mulVecLin]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hu
  · exact hz

/-- A set of actual labels vanishing on an input subspace all disappear
from the restricted decomposition. -/
theorem zornRestriction_capacity {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (S : Finset (Fin r))
    {U : Submodule F (Vec 8 F)} (h : ∀ i ∈ S, ∀ v ∈ U, dot (d.a i) v = 0) :
    S.card + tensorRank (zornRestriction U) ≤ r := by
  classical
  let W := restrictionMatrix U rfl
  have hS : S ⊆ killedTerms d W := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j => h i hi _ ?_⟩
    have hcol : W.col j ∈ W.mulVecLin.range := by
      refine ⟨Pi.single j 1, ?_⟩
      change W.mulVec (Pi.single j 1) = W.col j
      exact Matrix.mulVec_single_one W j
    exact (congrArg (fun V : Submodule F (Vec 8 F) => W.col j ∈ V)
      (restrictionMatrix_range U rfl)).mp hcol
  exact (Nat.add_le_add_right (Finset.card_le_card hS) _).trans
    (capacity_inequality d W _ le_rfl)

theorem zornRestriction_rank_le_full (U : Submodule F (Vec 8 F)) :
    tensorRank (zornRestriction U) ≤ tensorRank (zornTensor : Tensor 8 8 8 F) :=
  tensorRank_restrict_le _ _

end OctonionRank

module

public import OctonionRank.LowerBound.SubspaceRestriction
public import OctonionRank.LowerBound.Pencils
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace OctonionRank
open Module

variable {F : Type*} [Field F]

/-- An input space of dimension at least five cannot be totally singular. -/
theorem zornRestriction_rank_ge_of_finrank [IsAlgClosed F]
    {U : Submodule F (Vec 8 F)} (hd : 5 ≤ finrank F U) :
    finrank F U + 9 ≤ tensorRank (zornRestriction U) := by
  have hnt : ¬ TotallySingular U := fun h => by
    have hle := totallySingular_finrank_le_four h
    omega
  obtain ⟨x, hx, hq⟩ : ∃ x ∈ U, zornNorm x ≠ 0 := by
    by_contra! h
    exact hnt h
  exact zornRestriction_rank_ge_of_nonnull (by omega) hx hq

theorem zornRank_algebraicClosure_le :
    tensorRank (zornTensor : Tensor 8 8 8 (AlgebraicClosure F)) ≤
    tensorRank (zornTensor : Tensor 8 8 8 F) := by
  have he : mapTensor (algebraMap F (AlgebraicClosure F)) zornTensor = zornTensor := by
    funext i j k
    exact map_zornTensor _ i j k
  rw [← he]
  exact tensorRank_map_le _ _

theorem zorn_rank_ge_seventeen :
    17 ≤ tensorRank (zornTensor : Tensor 8 8 8 F) := by
  apply le_trans _ (zornRank_algebraicClosure_le (F := F))
  let U : Submodule (AlgebraicClosure F) (Vec 8 (AlgebraicClosure F)) := ⊤
  have hd : finrank (AlgebraicClosure F) U = 8 := by
    rw [show U = ⊤ from rfl, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h := (zornRestriction_rank_ge_of_finrank (U := U) (by omega)).trans
    (zornRestriction_rank_le_full U)
  omega

theorem zorn_eighteen_at_most_four_in_three [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hd : finrank F (labelSpan (F := F) d.a S) ≤ 3) : S.card ≤ 4 := by
  let U := labelKernel d.a S
  have hdim := labelKernel_finrank d.a S
  have hu : 5 ≤ finrank F U := by
    change finrank F U + finrank F (labelSpan (F := F) d.a S) = 8 at hdim
    omega
  have hcap := zornRestriction_capacity d S (U := U) (fun i hi v hv =>
    (mem_labelKernel d.a S v).mp hv i hi)
  have hlo := zornRestriction_rank_ge_of_finrank hu
  omega

end OctonionRank

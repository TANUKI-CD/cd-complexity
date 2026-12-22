module

public import specs.Arithmetic.BilinearOperations
public import proofs.Arithmetic.Bilinear

/-! Proofs of the source bilinear-form collection and transport
statements in `specs/Arithmetic/BilinearOperations.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w t u' v' w' s
variable {R : Type u} [CommRing R]

theorem finite_indexed_bilinear_rank {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W] :
    Statements.FiniteIndexedBilinearRank (R := R) (U := U) (V := V) (W := W) := by
  intro κ _ f L M weight hf
  classical
  let e := Fintype.equivFin κ
  refine ⟨fun j => L (e.symm j), fun j => M (e.symm j), fun j => weight (e.symm j), ?_⟩
  intro x y
  rw [hf]
  exact (e.symm.sum_comp (fun j => (L j x * M j y) • weight j)).symm

theorem bilinear_rank_linear_composition {U : Type v} {V : Type w} {W : Type t}
    {U' : Type u'} {V' : Type v'} {W' : Type w'}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module R U] [Module R V] [Module R W]
    [Module R U'] [Module R V'] [Module R W'] :
    Statements.BilinearRankLinearComposition (R := R) (U := U) (V := V) (W := W)
      (U' := U') (V' := V') (W' := W') := by
  intro f r ⟨A, B, weight, hf⟩ L M C
  refine ⟨fun j => (A j).comp L, fun j => (B j).comp M, fun j => C (weight j), ?_⟩
  intro x y
  dsimp only
  rw [hf, map_sum]
  simp only [map_smul, LinearMap.comp_apply]

theorem bilinear_rank_addition {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W] :
    Statements.BilinearRankAddition (R := R) (U := U) (V := V) (W := W) := by
  intro f g r s ⟨A, B, weight, hf⟩ ⟨A', B', weight', hg⟩
  have h := finite_indexed_bilinear_rank (Fin r ⊕ Fin s) (fun x y => f x y + g x y)
    (Sum.elim A A') (Sum.elim B B') (Sum.elim weight weight') (by
      intro x y
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (hf x y) (hg x y))
  simpa only [Fintype.card_sum, Fintype.card_fin] using h

theorem bilinear_rank_restrict_scalars {S : Type s} [CommRing S] [Algebra R S]
    {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module S U] [Module S V] [Module S W]
    [Module R U] [Module R V] [Module R W]
    [IsScalarTower R S U] [IsScalarTower R S V] [IsScalarTower R S W] :
    Statements.BilinearRankRestrictScalars (R := R) (S := S) (U := U) (V := V) (W := W) := by
  intro f r β ⟨L, M, weight, hf⟩ ⟨A, B, c, hc⟩
  dsimp only at hc
  have h := finite_indexed_bilinear_rank (Fin r × Fin β) f
    (fun j => (A j.2).comp ((L j.1).restrictScalars R))
    (fun j => (B j.2).comp ((M j.1).restrictScalars R))
    (fun j => c j.2 • weight j.1) (by
      intro x y
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      rw [hf, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [hc, Finset.sum_smul]
      simp only [smul_assoc])
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

end MachineProofs.Arithmetic.Proofs

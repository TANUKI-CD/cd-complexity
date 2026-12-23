module

public import OctonionRank.RankTwenty.LightCount

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

open Polynomial
variable {τ : Type*} [Fintype τ]


/-- A linear observation of a polynomial list commutes with every
linear functional on the polynomial ring, including the derivative at
a specified point and extraction of the leading coefficient. -/
theorem poly_dual (u : τ → F[X]) (l : Dual F (τ → F)) :
    ∃ p : F[X], ∀ L : Dual F F[X], L p = l (fun i => L (u i)) := by
  classical
  let v : τ → τ → F := fun i j => if i = j then 1 else 0
  refine ⟨∑ i, l (v i) • u i,fun L => ?_⟩
  have he : (fun i => L (u i)) = ∑ i, L (u i) • v i :=
    pi_eq_sum_univ (fun i => L (u i))
  rw [he,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm])

theorem poly_mem {D : Set F} (hi : D.Infinite) (R : Submodule F (τ → F)) (u : τ → F[X])
    (hu : ∀ t ∈ D, (fun i => (u i).eval t) ∈ R) (L : Dual F F[X]) :
    (fun i => L (u i)) ∈ R := by
  by_contra hn
  obtain ⟨l,hl,he⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨p,hp⟩ := poly_dual u l
  have hz : p = 0 := p.eq_zero_of_infinite_isRoot (hi.mono fun t ht => by
    change leval t p = 0
    rw [hp]
    exact mem_ker.mp (he (hu t ht)))
  exact hl ((hp L).symm.trans (by rw [hz,map_zero]))

theorem poly_pair_mem [Infinite F] (R : Submodule F ((τ → F) × (τ → F)))
    (u v : τ → F[X]) (hu : ∀ t : F, ((fun i => (u i).eval t), (fun i => (v i).eval t)) ∈ R)
    (L : Dual F F[X]) : ((fun i => L (u i)), (fun i => L (v i))) ∈ R := by
  by_contra hn
  obtain ⟨l,hl,he⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨p,hp⟩ := poly_dual u (l.comp (LinearMap.inl F _ _))
  obtain ⟨q,hq⟩ := poly_dual v (l.comp (LinearMap.inr F _ _))
  have hh (M : Dual F F[X]) : M (p + q) = l ((fun i => M (u i)),(fun i => M (v i))) := by
    rw [map_add,hp,hq,comp_apply,comp_apply,← map_add]
    simp [LinearMap.inl_apply,LinearMap.inr_apply]
  have hz : p + q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero,← leval_apply,hh]
    exact mem_ker.mp (he (hu t))
  exact hl ((hh L).symm.trans (by rw [hz,map_zero]))


end
end OctonionRank.RankTwenty

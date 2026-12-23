module

public import OctonionRank.RankTwenty.EdgeBounds

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Edge
variable {A B C D : Edge Γ} {F : Index (Γ × ℤ × ℤ)} {k : ℕ} {g : Γ} {n b c m : ℤ}


def incl (Γ : Type*) [AddCommGroup Γ] : Γ →+ Γ × ℤ := AddMonoidHom.inl _ _

def level (n : ℤ) (T : Index (Γ × ℤ)) : Index Γ :=
  subst (incl Γ) (twist (t (0,-n)) T)

theorem value_level (n : ℤ) (T : Index (Γ × ℤ)) (g : Γ) :
    value (level n T) g = value T (g,n) := by
  rw [level,value_subst,value_shift]
  change value T ((g,0)-(0,-n)) = _
  rw [Prod.mk_sub_mk,sub_zero,zero_sub,neg_neg]

theorem level_residue (A : Edge Γ) {l m : ℤ}
    (hl : ∀ i < l, A.1 i = 0 ∧ A.2 i = 0) (hc : A.Corner F m) (n : ℤ) :
    level n A.residue = ∑ i ∈ Finset.Icc (min l (l-n)) (max m (m-n)),
      (level (n+i) (A.1 i) - level i (A.2 (n+i))) := by
  apply index_ext
  intro g
  rw [value_level,value_residue,finsum_eq_sum_of_support_subset _
    (s := Finset.Icc (min l (l-n)) (max m (m-n)))]
  · conv_rhs => unfold value; rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change term A g n i = value _ g
    rw [value_sub,value_level,value_level,term]
  intro i hi
  by_contra hh
  apply hi
  change i ∉ Finset.Icc _ _ at hh
  rw [Finset.mem_Icc] at hh
  unfold term
  by_cases h : i < min l (l-n)
  · rw [(hl i (by omega)).1,(hl (n+i) (by omega)).2]
    exact sub_self (0:ℚ)
  rw [hc.1 _ (by omega),hc.2 _ (by omega),sub_self]

theorem level_twist (r : Twists Γ) (n : ℤ) (T : Index (Γ × ℤ)) :
    level n (twist (send (incl Γ) r) T) = twist r (level n T) := by
  apply LinearMap.ext
  intro p
  simp only [level,subst_apply,twist_apply,map_mul]
  congr 1
  ring

theorem satisfies_level {T : Index (Γ × ℤ)} {D : Set (Twists Γ)} :
    Satisfies T (send (incl Γ) '' D) ↔ ∀ n, Satisfies (level n T) D := by
  refine ⟨fun h n => (h.test _).subst,?_⟩
  rintro h _ ⟨r,hr,rfl⟩
  apply index_ext
  rintro ⟨g,n⟩
  rw [← value_level,level_twist,h n r hr]
  rfl

theorem satisfies_residue {D : Set (Twists Γ)} (hl : A.Lower) (hc : A.Corner F m)
    (ha : ∀ c, Satisfies (A.1 c) (send (incl Γ) '' D))
    (hb : ∀ b, Satisfies (A.2 b) (send (incl Γ) '' D)) :
    Satisfies A.residue (send (incl Γ) '' D) := by
  obtain ⟨l,h⟩ := hl
  rw [satisfies_level]
  intro n
  rw [level_residue _ h hc]
  exact Satisfies.sum fun i _ =>
    (satisfies_level.mp (ha i) _).sub (satisfies_level.mp (hb _) _)

end Edge

end
end OctonionRank.RankTwenty.Hilbert

module

public import OctonionRank.RankTwenty.RowMatch

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {e : I → F}

theorem GeneralCut.no_cover (g : GeneralCut a b x q)
    (hi : i ∈ D) (ha : i ∈ used a (prevKernel x)) (hd : projDim a (prevKernel x) D = 4)
    (h₁ : projDim a (cutRow a (sectionAt x q) i) G ≤ 1)
    (h₂ : projDim a (cutRow a (sectionAt x q) i) (D \ G) ≤ 1) : False := by
  rw [g.row_rank ha] at h₁ h₂
  have hh := projDim_insert ha D
  rw [Finset.insert_eq_of_mem hi,hd] at hh
  have hl := projDim_sub a (cutRow a (prevKernel x) i)
    (show D ⊆ G ∪ (D \ G) from fun j hj => by
      by_cases hm : j ∈ G
      · exact Finset.mem_union_left _ hm
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj,hm⟩))
  have hu := hl.trans (projDim_union_le _ _ _ _)
  omega

theorem GeneralCut.compare (g : GeneralCut a b x q)
    (hi : i ∈ D) (ha : i ∈ used a (prevKernel x)) (hD : projDim a (prevKernel x) D = 4)
    (hY : finrank F Y = 2)
    (hd : d ∈ multiplierSpace a c (cutRow a (sectionAt x q) i) Y I)
    (he : e ∈ multiplierSpace a c (cutRow a (sectionAt x q) i) Y I)
    (hA : D ⊆ used a (prevKernel x)) (hs : lanes I d = D) (ht : lanes I e = D)
    (hj : j ∈ D) (hj' : j ∈ used a (cutRow a (sectionAt x q) i)) :
    ∃ t : F, t ≠ 0 ∧ ∀ k : I, (k : Labels) ∈ D \ group a (prevKernel x) i →
      e k = t * d k := by
  let K := cutRow a (sectionAt x q) i
  let m : I := ⟨j,lanes_sub _ _ (hs.ge hj)⟩
  let t := e m / d m
  have h₀ := (lanes_mem (i := m)).mp (hs.ge hj)
  have h₁ := (lanes_mem (i := m)).mp (ht.ge hj)
  let v := e - t • d
  have hv : v ∈ multiplierSpace a c K Y I :=
    Submodule.sub_mem _ he (Submodule.smul_mem _ _ hd)
  have hm : v m = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ h₀).symm
  have hc : (m : Labels) ∈ used c Y := match_active_at hd (hs.ge hj) hj'
  have h₂ := (match_short_rank (match_cutRow hv hm)).trans
    ((projDim_mono _ (short_le _ _ _ _) _).trans (projDim_le_dim _ _ _))
  have h₃ := cutRow_dim hc
  have hl : projDim a K (lanes I v) ≤ 1 := by omega
  refine ⟨t,div_ne_zero h₁ h₀,fun k hk => ?_⟩
  by_contra hh
  have hk' : (k : Labels) ∈ used a K := by
    rw [show K = cutRow a (sectionAt x q) i from rfl,g.row_used ha]
    exact Finset.mem_sdiff.mpr ⟨hA (Finset.mem_sdiff.mp hk).1,(Finset.mem_sdiff.mp hk).2⟩
  have hr := match_complement hd hv (projDim_pos.mpr
    ⟨_,lanes_mem.mpr (show v k ≠ 0 from sub_ne_zero.mpr hh),hk'⟩)
  rw [hs,hY] at hr
  exact g.no_cover hi ha hD hl (Nat.le_of_lt_succ hr)

end
end OctonionRank.RankTwenty

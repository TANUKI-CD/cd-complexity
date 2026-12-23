module

public import OctonionRank.RankTwenty.FiveRanks

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem match_cutRow (hd : d ∈ multiplierSpace a b W P I)
    {k : I} (hk : d k = 0) : d ∈ multiplierSpace a b W (cutRow b P k) I := by
  apply fits_choose
  intro w hw
  obtain ⟨v,hv,hf⟩ := fit_exists hd hw
  exact ⟨_,⟨hv,mem_ker.mpr (by rw [hf k,hk,zero_mul])⟩,hf⟩

theorem lanes_of_match (ha : I ⊆ used a W) (hd : d ∈ multiplierSpace a b W P I) :
    lanes I d ⊆ used b P ∩ I :=
  (match_live ha hd).ge.trans (Finset.inter_subset_inter (used_mono (short_le _ _ _ _))
    (Finset.Subset.refl _))

theorem subrank_match (hd : d ∈ multiplierSpace a b W P I) (hs : G ⊆ lanes I d) :
    projDim a W G ≤ projDim b P G :=
  (match_subrank hd hs).trans (projDim_mono _ (short_le _ _ _ _) _)

def EveryMatch (a b c : Factors F) (x : Vec 8 F) (I D : LabelSet) (Y : Space F) :=
  ∀ q : Vec 8 F, GeneralCut a b x q →
    ∃ d ∈ multiplierSpace a c (sectionAt x q) Y I, lanes I d = D

namespace Five
variable (h : Five a b c x I)
include h


variable [Infinite F]

omit [Infinite F] in
theorem Q_active (_hv : v ∈ nextKernel x) (hn : v ≠ 0) : (supp c v ∩ I).Nonempty := by
  by_contra hh
  have he : v ∈ (evaluate c I).ker := mem_evaluate_ker.mpr fun _ hi =>
    notMem_supp.mp fun h' => hh ⟨_,Finset.mem_inter.mpr ⟨h',hi⟩⟩
  exact hn ((Submodule.mem_bot F).mp (h.kerC.le he))

theorem heavy_of_light (hu : LightQ c x I u) (hi : i ∈ supp c u ∩ I) : heavyLabel c x I i := by
  obtain ⟨ha,hI⟩ := Finset.mem_inter.mp hi
  refine ⟨Finset.mem_inter.mpr ⟨supp_subset hu.1 ha,hI⟩,fun v hv he => ?_⟩
  exact mem_supp.mp ha (span_nonzero_mem (Submodule.mem_span_singleton.mp
    (h.light_unique hu hv)).choose_spec.symm hv.2.1 (mem_ker.mpr he))

theorem heavy_full (g : GeneralCut a b x q) (hi : heavyLabel c x I i)
    (hd : d ∈ multiplierSpace a c (sectionAt x q) (nextKernel x) I) (hn : d ≠ 0)
    (hk : i ∉ lanes I d) : projDim a (sectionAt x q) (lanes I d) = 3 := by
  have hp := projDim_pos_of_active ((lanes_sub _ d).trans (h.cut_active g).ge) (lanes_nonempty hn)
  have hl := (projDim_le_dim a _ (lanes I d)).trans g.dim.le
  by_contra hh
  have he : projDim a (sectionAt x q) (lanes I d) ≠ 2 := h.no_binary g hd
  have hr : projDim a (sectionAt x q) (lanes I d) = 1 := by omega
  have m := h.plane g hd (by omega)
  rw [g.rank] at hr
  have hs := h.no_triple m.sub (by omega)
  have hv := match_live (h.cut_active g).ge hd
  obtain ⟨v,hm,hv'⟩ := exists_nonzero_of_dim
    (W := shortened c (nextKernel x) I (lanes I d)) (by rw [m.dim]; omega)
  have hs' : supp c v ∩ I ⊆ lanes I d :=
    (Finset.inter_subset_inter (supp_subset hm) (Finset.Subset.refl _)).trans hv.le
  exact hk (hs' (Finset.mem_inter.mpr
    ⟨mem_supp.mpr (hi.2 v ⟨hm.1,hv',(Finset.card_le_card hs').trans hs⟩),
      (Finset.mem_inter.mp hi.1).2⟩))

omit [Infinite F] in
theorem target [IsAlgClosed F] (hi : heavyLabel c x I i) :
    EveryMatch a b c x I (afterRow c (nextKernel x) I i) (cutRow c (nextKernel x) i) := by
  intro q g
  let k : I := ⟨i,(Finset.mem_inter.mp hi.1).2⟩
  obtain ⟨d,hd,hn,hk⟩ := kill_of_two (h.cutC_two h.two h.card g) k
  have h₀ : i ∉ lanes I d := fun he => (lanes_mem (i := k)).mp he hk
  have hr := h.heavy_full g hi hd hn h₀
  have hm := match_cutRow hd hk
  have hh := cutRow_dim (Finset.mem_inter.mp hi.1).1
  rw [next_dim h.base] at hh
  refine ⟨_,hm,Finset.Subset.antisymm (lanes_of_match (h.cut_active g).ge hm) ?_⟩
  apply match_cover hm
  rw [hr]
  exact (projDim_le_dim c (cutRow c (nextKernel x) i) I).trans (by omega)

end Five

end
end OctonionRank.RankTwenty

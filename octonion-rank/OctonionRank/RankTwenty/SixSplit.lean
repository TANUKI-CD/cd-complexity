module

public import OctonionRank.RankTwenty.SixPivot

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem projDim_sup_le (c : Factors F) (Y Z : Space F) (G : LabelSet) :
    projDim c (Y ⊔ Z) G ≤ projDim c Y G + projDim c Z G := by
  unfold projDim
  rw [Submodule.map_sup, ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

theorem projDim_of_zero (h : Y ≤ (evaluate c G).ker) : projDim c Y G = 0 :=
  projDim_zero.mpr (fun _ hy => mem_evaluate_ker.mp (h hy))

theorem matched_group_one {d : s → F} (hs : used a W = s)
    (hd : d ∈ multiplierSpace a c W P s)
    (hr : projDim a W (lanes s d) = 2)
    (he : finrank F (shortened c P s (lanes s d)) ≤ 2)
    (hi : i ∈ used a W) :
    projDim c (shortened c P s (lanes s d)) (group a W i) ≤ 1 := by
  let G := group a W i
  have hw : ∃ w ∈ W ⊓ (evaluate a G).ker, w ∉ (evaluate a (lanes s d)).ker := by
    by_contra! hh
    have hl := projDim_of_cut_eq hh
    change projDim a W (lanes s d) ≤ projDim a W (group a W i) at hl
    rw [hr,group_one_rank hi] at hl
    omega
  obtain ⟨w,hw,hn⟩ := hw
  obtain ⟨v,hv,hf⟩ := fit_exists hd hw.1
  have hne : v ≠ 0 := fun hz => hn (hf.ker.mp (hz.symm ▸ (evaluate c s).ker.zero_mem))
  have hk : v ∈ (evaluate c G).ker := by
    refine mem_evaluate_ker.mpr fun k hk => ?_
    rw [fits_iff.mp hf k (hs.le (group_sub _ _ _ hk)),mem_evaluate_ker.mp hw.2 _ hk,mul_zero]
  have := dim_pos_mem (show v ∈ shortened c P s (lanes s d) ⊓ (evaluate c G).ker
    from ⟨hf.short hv,hk⟩) hne
  have := projDim_add c (shortened c P s (lanes s d)) G
  change projDim c _ G ≤ 1
  omega

theorem SingleC.ne (g : SingleC a c W x s i v) : v ≠ 0 :=
  fun he => g.nonzero (by rw [he,map_zero])

theorem SingleC.separate (g : SingleC a c W x s i v) (he : c i u = 0) :
    v ∉ Submodule.span F {u} := by
  intro hm
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
  exact g.nonzero (by rw [← hr,map_smul,he,smul_zero])

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem C_separate (g : SingleC a c W x s i v) (g' : SingleC a c W x s j u)
    (he : c i u = 0) : Disjoint (group a W i) (group a W j) := by
  apply (group_dichotomy _ _ _ _).resolve_left
  intro hh
  have hv : v ∈ liftC a c W x s j := by unfold liftC; rw [← hh]; exact g.mem
  have hle : Submodule.span F {u} ⊔ Submodule.span F {v} ≤ liftC a c W x s j :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr g'.mem)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  have hd := (Submodule.finrank_mono hle).trans
    (h.C_group_small (group_one_rank (h.active.ge g'.active)).le)
  rw [span_grow (g.separate he),finrank_span_singleton g'.ne] at hd
  omega

theorem C_direct (g : SingleC a c W x s i v) (g' : SingleC a c W x s j u)
    (he : c i u = 0) (hG : finrank F (shortened c (nextKernel x) s G) = 2)
    (hi : i ∉ G) (hj : j ∉ G) :
    shortened c (nextKernel x) s G ⊔ liftC a c W x s j ⊔ liftC a c W x s i = nextKernel x := by
  let R := shortened c (nextKernel x) s G
  let T := R ⊔ liftC a c W x s j
  have h₁ : u ∉ R := fun hu => g'.nonzero ((mem_short.mp hu).2 _ g'.active hj)
  have h₂ : v ∉ T := by
    intro hv
    obtain ⟨m,hm,n,hn,rfl⟩ := Submodule.mem_sup.mp hv
    apply g.nonzero
    rw [map_add,(mem_short.mp hm).2 _ g.active hi,
      (mem_short.mp hn).2 _ g.active (Finset.disjoint_left.mp (h.C_separate g g' he)
        (group_self (h.active.ge g.active))),zero_add]
  have ht := Submodule.finrank_lt_finrank_of_lt (show R < T from
    lt_of_le_of_ne le_sup_left fun he' => h₁ (he'.ge (Submodule.mem_sup_right g'.mem)))
  have hf := Submodule.finrank_lt_finrank_of_lt (show T < T ⊔ liftC a c W x s i from
    lt_of_le_of_ne le_sup_left fun he' => h₂ (he'.ge (Submodule.mem_sup_right g.mem)))
  change finrank F R = 2 at hG
  apply Submodule.eq_of_le_of_finrank_le (sup_le
    (sup_le (short_le _ _ _ _) (short_le _ _ _ _)) (short_le _ _ _ _))
  rw [next_dim h.flag.first]
  change 4 ≤ finrank F ↥(T ⊔ liftC a c W x s i)
  omega

theorem C_split_rank (p : PivotsOn a c W (nextKernel x) s 3) {k : Fin 3}
    (hk : projDim a W (lanes s (p.d k)) = 2) (hi : i ∈ used a W) :
    projDim c (nextKernel x) (group a W i) ≤ 1 := by
  obtain ⟨j,l,hkj,hkl,hjl⟩ := three_away k
  obtain ⟨hdj,v,gv,hv⟩ := h.C_lane_extra p hkj hkl.symm hjl.symm hk
  obtain ⟨hdl,u,gu,hu⟩ := h.C_lane_extra p hkl hkj.symm hjl hk
  let L := lanes s (p.d k)
  let R := shortened c (nextKernel x) s L
  let U := liftC a c W x s (p.p l)
  let V := liftC a c W x s (p.p j)
  let G := group a W i
  have h₂ : finrank F R = 2 := le_antisymm (h.C_line_small hk.le)
    (hk.ge.trans ((match_short_rank (p.mem k)).trans (projDim_le_dim _ _ _)))
  have he : R ⊔ U ⊔ V = nextKernel x :=
    h.C_direct gv gu hu h₂ (p.p_notin hkj.symm) (p.p_notin hkl.symm)
  have hr : projDim c R G ≤ 1 := matched_group_one h.active (p.mem k) hk h₂.le hi
  have hs : G ⊆ s := (group_sub _ _ _).trans h.active.le
  have hU : projDim c U G ≤ 1 := (projDim_le_dim _ _ _).trans
    (h.C_group_small (group_one_rank (h.active.ge gu.active)).le)
  have hV : projDim c V G ≤ 1 := (projDim_le_dim _ _ _).trans
    (h.C_group_small (group_one_rank (h.active.ge gv.active)).le)
  have hle : projDim c (nextKernel x) G ≤ projDim c R G + projDim c U G + projDim c V G := by
    rw [← he]
    exact (projDim_sup_le _ _ _ _).trans (Nat.add_le_add_right (projDim_sup_le _ _ _ _) _)
  refine hle.trans ?_
  rcases group_dichotomy a W i (p.p j) with hgi|hgi
  · have hgr : Disjoint G L := by unfold G; rw [hgi]; exact hdj
    have hgu : Disjoint G (group a W (p.p l)) := by unfold G; rw [hgi]; exact h.C_separate gv gu hu
    have : projDim c R G = 0 := projDim_of_zero (short_kernel hs hgr)
    have : projDim c U G = 0 := projDim_of_zero (short_kernel hs hgu)
    omega
  have : projDim c V G = 0 := projDim_of_zero (short_kernel hs hgi)
  rcases group_dichotomy a W i (p.p l) with hgi'|hgi'
  · have hgr : Disjoint G L := by unfold G; rw [hgi']; exact hdl
    have : projDim c R G = 0 := projDim_of_zero (short_kernel hs hgr)
    omega
  have : projDim c U G = 0 := projDim_of_zero (short_kernel hs hgi')
  omega

end SixCut

end
end OctonionRank.RankTwenty

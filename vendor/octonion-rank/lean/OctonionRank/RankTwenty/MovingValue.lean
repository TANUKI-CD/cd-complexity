module

public import OctonionRank.RankTwenty.MovingCut

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem NullFlag.match_B (f : NullFlag W x z) (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hs : used a W = I) (hd : d ∈ multiplierSpace a b W P I)
    (hw : w ∈ W) (hf : Fits a b d w v) : v ∈ prevKernel z := by
  subst I
  obtain ⟨e⟩ := frame_exists W f.sing f.dim
  obtain ⟨t,rfl⟩ := e.obtain_A hw
  obtain ⟨X,hX,hfit⟩ := fit_frame_cols e e.B hd
  have hx := (h.in_frame e).four_atInput h2 hX t
  have hm := e.four_B (Submodule.mem_map_of_mem (show atInput t X ∈ four from hx))
  rw [(kernel_span_eq (e.commonP_eq.symm.trans f.lineC)).2] at hm
  have he := f.fourB h (Finset.Subset.refl _) (hf.diff (hfit t))
  exact (sub_add_cancel v (e.B (atInput t X))) ▸ (prevKernel z).add_mem he hm

theorem NullFlag.change_B (f : NullFlag W x z) (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hs : used a W = I) (hd : d ∈ multiplierSpace a b W P I) :
    d ∈ multiplierSpace a b W (prevKernel z) I := by
  apply fits_choose
  intro w hw
  obtain ⟨u,_,hf⟩ := fit_exists hd hw
  exact ⟨_,f.match_B h h2 hs hd hw hf,hf⟩

def tangentLabels (b : Factors F) (x : Vec 8 F) (I : LabelSet) :=
  used b (tangent x) ∩ I

structure MovingValue (a b : Factors F) (x z : Vec 8 F) (I : LabelSet) (d : I → F) : Prop where
  cut : MovingCut a b x z I
  mem : d ∈ multiplierSpace a b (sectionAt x z) (prevKernel z) I
  ne : d ≠ 0

structure RootAt (a b : Factors F) (x z : Vec 8 F) (I : LabelSet) (d : I → F)
    (y : Vec 8 F) : Prop extends MovingValue a b x z I d where
  neY : y ≠ 0
  line : cutKer a x (lanes I d) = Submodule.span F {y}

namespace SilentFour
variable (h : SilentFour a b c x I)
include h

theorem moving_dim (g : MovingCut a b x z I) :
    projDim b (prevKernel z) I = 3 := by
  have hh := (h.moving_flag g).localB h.law (h.moving_active g).le
  rw [h.ranks.1] at hh
  omega

theorem moving_nonzero (e : MovingValue a b x z I d) :
    ∃ w ∈ sectionAt x z, ∃ u ∈ prevKernel z, Fits a b d w u ∧ u ∉ Submodule.span F {x} := by
  obtain ⟨i,hi⟩ := lanes_nonempty e.ne
  obtain ⟨his,hn⟩ := mem_lanes.mp hi
  obtain ⟨w,hw,ha⟩ := mem_used.mp ((h.moving_active e.cut).ge his)
  obtain ⟨u,hu,hf⟩ := fit_exists e.mem hw
  exact ⟨_,hw,u,hu,hf,fun hc => mul_ne_zero hn ha ((fits_iff.mp hf i his).symm.trans
    (mem_evaluate_ker.mp (h.kerB.ge hc) _ his))⟩

theorem moving_kernel (e : MovingValue a b x z I d) :
    cutKer a x (lanes I d) ≤ nextKernel z := by
  obtain ⟨w,hw,u,hu,hf,hn⟩ := h.moving_nonzero e
  intro v hv
  apply Pencil.product e.cut.tip.1 (mem_prev.mpr (mem_next.mp e.cut.inc)) h.base.1 hu hn hv.1
  apply mem_prev.mpr
  apply h.law.disjoint
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  exact mem_supp.mp hj (mem_evaluate_ker.mp hv.2 _
    (short_local (hf.short hu) (Finset.mem_inter.mpr ⟨hj',h.H_labels hv.1 hj⟩)))

theorem moving_root (e : MovingValue a b x z I d) (hi : i ∈ tangentLabels b x I)
    (hn : i ∉ lanes I d) : ∃ y, RootAt a b x z I d y := by
  have hm := e.cut.small _ (h.moving_kernel e)
  by_cases hb : cutKer a x (lanes I d) = ⊥
  · have he : sectionAt x z ⊓ (evaluate a (lanes I d)).ker = ⊥ :=
      bot_unique ((inf_le_inf (h.moving_flag e.cut).left le_rfl).trans hb.le)
    have hr := projDim_add a (sectionAt x z) (lanes I d)
    rw [he,finrank_bot,(h.moving_flag e.cut).dim,add_zero] at hr
    obtain ⟨u,hu,hn'⟩ := mem_used.mp (e.cut.rows hi)
    obtain ⟨_,_,hf⟩ := fit_onto e.mem ((h.moving_dim e.cut).le.trans hr.ge) hu
    exact (hn (short_local (hf.short hu)
      (Finset.mem_inter.mpr ⟨mem_supp.mpr hn',(Finset.mem_inter.mp hi).2⟩))).elim
  obtain ⟨y,hy,hn'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  exact ⟨_,e,hn',line_eq_of_one hy hn' (le_antisymm hm (dim_pos_mem hy hn'))⟩

end SilentFour

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.SixNoFull

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem Fits.linear_combo (hf : Fits a c d w u) (hg : Fits a c e w v) (t : F) :
    Fits a c (d-t • e) w (u-t • v) := by
  intro i
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,hf i,hg i,smul_eq_mul,smul_eq_mul]
  ring

theorem singular_axis (f : NullFlag Z y x) (hf : v ∈ nextKernel x) :
    v ∈ Z ↔ zorn v y = 0 := by
  rw [f.space]
  exact ⟨fun h => h.1,fun h => ⟨h,hf⟩⟩

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem C_pick (ht : 2 ≤ matchDim a c W (nextKernel x) s) (hw : w ∈ W) :
    ∃ d ∈ multiplierSpace a c W (nextKernel x) s, d ≠ 0 ∧ ∃ v ∈ Z, Fits a c d w v := by
  rw [← h.active] at ht
  obtain ⟨p⟩ := pick_on ht
  rw [h.active] at p
  obtain ⟨v,hv,hf⟩ := fit_exists (p.mem 0) hw
  by_cases hm : v ∈ Z
  · exact ⟨_,p.mem 0,fun he => (lanes_mem.mp (p.p_in 0)) (by rw [he]; rfl),v,hm,hf⟩
  obtain ⟨u,hu,hg⟩ := fit_exists (p.mem 1) hw
  obtain ⟨t,ht⟩ := hyperplane_diff h.right (by rw [h.pair.dimZ,next_dim h.flag.first]) hv hm hu
  refine ⟨p.d 1 - t • p.d 0,Submodule.sub_mem _ (p.mem _) (Submodule.smul_mem _ _ (p.mem _)),
    ?_,_,ht,hg.linear_combo hf t⟩
  intro he
  have hh := congrFun he (p.p 1)
  simp [p.at_p] at hh

variable (f : NullFlag Z y x)
include f


theorem axis_noncentral (hd : d ∈ multiplierSpace a c W (nextKernel x) s)
    (hn : d ≠ 0) (hf : Fits a c d y v) : v ∉ Submodule.span F {z} := by
  intro hc
  apply h.C_not_in_Z hn
  intro w hw
  obtain ⟨u,hu,hg⟩ := fit_exists hd hw
  exact mem_source.mpr ⟨hw,u,(singular_axis f hu).mpr
    (h.central_fit (h.y_mem f) hc hf hw hg),hg⟩

theorem inside_zero (g : SupportedB a b W z s i) (hi : a i y = 0)
    (hd : d ∈ multiplierSpace a c W (nextKernel x) s) (hn : d ≠ 0)
    (hv : v ∈ Z) (hf : Fits a c d y v)
    (hw : w ∈ W) (he : zorn v w = 0) : a i w = 0 := by
  by_contra hh
  exact h.axis_noncentral f hd hn hf
    (center_of_plane h.flag (h.off_fit g hv (h.y_mem f) hf hi) hw hh he)

theorem outside_kill (g : SupportedB a b W z s i) (hi : a i y ≠ 0) (hv : v ∈ Z)
    (hk : v ∈ (evaluate c (group a W i)).ker) : v ∈ Submodule.span F {z} :=
  center_of_plane h.flag (h.off_B g hv hk) (h.y_mem f) hi (f.left hv)

theorem outside_value (g : SupportedB a b W z s i) (hi : a i y ≠ 0) (hv : v ∈ Z)
    (hw : w ∈ W) (hh : a i w = 0) (hf : Fits a c d w v) :
    v ∈ Submodule.span F {z} :=
  h.outside_kill f g hi hv (hf.kill_group h.active.le hw hh)

theorem pair_outside (ht : 2 ≤ matchDim a c W (nextKernel x) s)
    (g : SupportedB a b W z s i) (g' : SupportedB a b W z s j)
    (hd : Disjoint (group a W i) (group a W j)) : a i y ≠ 0 ∨ a j y ≠ 0 := by
  obtain ⟨d,hd',hn,v,hv,hf⟩ := h.C_pick ht (h.y_mem f)
  obtain ⟨w,hw,hi,hj⟩ := separate_groups g.active g'.active hd
  by_contra! hh
  exact hi (h.inside_zero f g hh.1 hd' hn hv hf hw
    (h.off_fit g' hv (h.y_mem f) hf hh.2 ⟨hw,hj⟩))


end SixCut

end
end OctonionRank.RankTwenty

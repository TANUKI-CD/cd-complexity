module

public import OctonionRank.RankTwenty.SixRegularThree

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem Fits.kill_group (hf : Fits a c e w v) (hs : used a W ⊆ s)
    (hw : w ∈ W) (he : a i w = 0) : v ∈ (evaluate c (group a W i)).ker := by
  apply mem_evaluate_ker.mpr
  intro k hk
  rw [fits_iff.mp hf k (hs (group_sub _ _ _ hk)),group_kill hw he hk,mul_zero]

def cNull (a c : Factors F) (W : Space F) (x : Vec 8 F) (i : Labels) : Space F :=
  nextKernel x ⊓ (evaluate c (group a W i)).ker

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem supported_null_dim (hz : z ∉ Z) (g : SupportedB a b W z s i) :
    finrank F (cNull a c W x i) ≤ 2 := by
  have := (h.B_group_rank hz g).trans (projDim_mono c h.right _)
  have := projDim_add c (nextKernel x) (group a W i)
  have := next_dim h.flag.first
  unfold cNull
  omega

omit [Infinite F] in
theorem pair_image (hi : i ∈ used a W) (hj : j ∈ used a W)
    (hsep : Disjoint (group a W i) (group a W j))
    (hd : d ∈ multiplierSpace a c W (nextKernel x) s) :
    fitImage a c W (nextKernel x) s d ≤ cNull a c W x i ⊔ cNull a c W x j := by
  intro v hv
  obtain ⟨hv,w,hw,hf⟩ := mem_fitImage.mp hv
  obtain ⟨p,hp,hn,hj'⟩ := separate_groups hi hj hsep
  obtain ⟨u,hu,he⟩ := fit_exists hd hp
  let q := a i w / a i p
  have h₁ : a i (w - q • p) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,⟨(nextKernel x).sub_mem hv ((nextKernel x).smul_mem q hu),
    (hf.sub_mul he q).kill_group h.active.le (W.sub_mem hw (W.smul_mem q hp)) h₁⟩,
    q • u,Submodule.smul_mem _ _ (show u ∈ cNull a c W x j from
      ⟨hu,he.kill_group h.active.le hp hj'⟩),sub_add_cancel _ _⟩

theorem pair_image_dim (hz : z ∉ Z) (g : SupportedB a b W z s i)
    (f : SupportedB a b W z s j) (hd : d ∈ multiplierSpace a c W (nextKernel x) s)
    (hr : 3 ≤ projDim a W (lanes s d)) :
    finrank F ↥(cNull a c W x i ⊔ cNull a c W x j) ≤ 3 := by
  obtain ⟨w,hw,hn,hi,hj⟩ := pair_zero_first h.flag.dim a i j
  obtain ⟨v,hv,he⟩ := fit_exists hd hw
  have hh : v ∈ cNull a c W x i ⊓ cNull a c W x j :=
    ⟨⟨hv,he.kill_group h.active.le hw hi⟩,hv,he.kill_group h.active.le hw hj⟩
  have := dim_pos_mem hh (fit_nonzero hw hn he (h.flag.dim.le.trans hr))
  have := Submodule.finrank_sup_add_finrank_inf_eq (cNull a c W x i) (cNull a c W x j)
  have := h.supported_null_dim hz g
  have := h.supported_null_dim hz f
  omega

theorem pair_pivot (hz : z ∉ Z) (g : SupportedB a b W z s i)
    (f : SupportedB a b W z s j) (hsep : Disjoint (group a W i) (group a W j))
    (p : PivotsOn a c W (nextKernel x) s 2) (m : Fin 2) :
    projDim a W (lanes s (p.d m)) ≤ 2 := by
  by_contra! hr
  have he := Submodule.eq_of_le_of_finrank_le
    (h.pair_image g.active f.active hsep (p.mem m))
    (by rw [fitImage_dim (p.mem m) h.C_ker]
        exact (h.pair_image_dim hz g f (p.mem m) hr).trans hr)
  obtain ⟨n,hn⟩ : ∃ n : Fin 2, n ≠ m := by fin_cases m <;> decide
  obtain ⟨w,hw,hnw⟩ := mem_used.mp (h.active.ge (p.p n).property)
  obtain ⟨v,hv,hv'⟩ := fit_exists (p.mem n) hw
  have hm := he.ge (h.pair_image g.active f.active hsep (p.mem n)
    (mem_fitImage.mpr ⟨hv,w,hw,hv'⟩))
  have hh := (mem_short.mp (fitImage_short _ _ _ _ _ _ hm)).2 _
    (p.p n).property (p.p_notin hn)
  rw [hv' (p.p n)] at hh
  exact mul_ne_zero (lanes_mem.mp (p.p_in n)) hnw hh


end SixCut

end
end OctonionRank.RankTwenty

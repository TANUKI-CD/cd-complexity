module

public import OctonionRank.RankTwenty.PlaneH

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem Law.ker_suppC (h : Law a b c) (hs : supp c v ⊆ G) :
    (evaluate b G).ker ≤ prevKernel v :=
  fun _ hu => h.rot.disjoint ((supp_disjoint.mpr hu).mono_right hs)

theorem Law.ker_usedC (h : Law a b c) (hs : used c Z ⊆ G) :
    (evaluate b G).ker ≤ commonP Z := fun _ hu =>
  mem_P.mpr fun _ hz => mem_prev.mp (h.ker_suppC ((supp_subset hz).trans hs) hu)

theorem prev_inf_dim (hv : v ≠ 0) (hz : z ∈ nextKernel x) (hz' : z ≠ 0)
    (hw : v ∈ nextKernel x) (hx : Point x) :
    2 ≤ finrank F ↥(prevKernel z ⊓ prevKernel v) := by
  by_cases hm : v ∈ Submodule.span F {z}
  · have hl : prevKernel z ≤ prevKernel v := by
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hm
      intro u hu
      rw [mem_prev,zorn_smul_right,mem_prev.mp hu,smul_zero]
    rw [inf_eq_left.mpr hl,prev_dim ⟨hz',(next_singular hx.1) _ hz⟩]
    decide
  let R := Submodule.span F {z} ⊔ Submodule.span F {v}
  have hr : R ≤ nextKernel x := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
  have hp : Pencil R := ⟨(next_singular hx.1).restrict hr,by
    unfold R
    rw [span_grow hm,finrank_span_singleton hz']⟩
  rw [← hp.prev.dim]
  exact Submodule.finrank_mono (le_inf
    (commonP_le (Submodule.mem_sup_left (Submodule.mem_span_singleton_self z)))
    (commonP_le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))))

namespace SilentFour
variable (r : SilentFour a b c x I)
include r

theorem H_lower (hs : supp c v ⊆ G) (hn : v ≠ 0) (hv : v ∈ nextKernel x) :
    3 ≤ projDim b (tangent x) G := by
  have hh := Submodule.finrank_mono
    (show tangent x ⊓ (evaluate b G).ker ≤ prevKernel v from inf_le_right.trans (r.law.ker_suppC hs))
  rw [prev_dim ⟨hn,next_singular r.base.1 _ hv⟩] at hh
  have hr := projDim_add b (tangent x) G
  rw [tangent_dim r.base.1] at hr
  omega

theorem H_general (hs : supp c v ⊆ G) (hn : v ≠ 0) (hv : v ∈ nextKernel x)
    (g : GeneralCut a b x z) (hl : projDim b (tangent x) G ≤ 3) :
    projDim b (prevKernel z) G ≤ 2 := by
  have hr := projDim_add b (tangent x) G
  rw [tangent_dim r.base.1] at hr
  have he : tangent x ⊓ (evaluate b G).ker = prevKernel v :=
    Submodule.eq_of_le_of_finrank_le (inf_le_right.trans (r.law.ker_suppC hs))
      (by rw [prev_dim ⟨hn,next_singular r.base.1 _ hv⟩]; omega)
  have hh := Submodule.finrank_mono
    (inf_le_inf (le_refl (prevKernel z)) (he.ge.trans inf_le_right))
  have hi := prev_inf_dim hn g.incident g.tip.1 hv r.base
  have ht := projDim_add b (prevKernel z) G
  rw [prev_dim g.tip] at ht
  omega

theorem H_five (hi : 13 ≤ I.card) (hs : used c (nextKernel x) ∩ I ⊆ G) :
    5 ≤ projDim b (tangent x) G := by
  have hd : 2 ≤ finrank F (evaluate c Iᶜ).ker := by
    have := localRank_add8 c Iᶜ
    have := localRank_le c Iᶜ
    have := card19 I
    omega
  obtain ⟨Y,hy,hd⟩ := choose_space _ hd
  have hp : Pencil Y := ⟨(next_singular r.base.1).restrict (hy.trans r.shortC),hd⟩
  have hsub : used c Y ⊆ G := fun _ hu => hs (Finset.mem_inter.mpr
    ⟨used_mono (hy.trans r.shortC) hu,ker_on_compl c I (used_mono hy hu)⟩)
  have hh := Submodule.finrank_mono
    (show tangent x ⊓ (evaluate b G).ker ≤ commonP Y from inf_le_right.trans (r.law.ker_usedC hsub))
  rw [hp.prev.dim] at hh
  have hr := projDim_add b (tangent x) G
  rw [tangent_dim r.base.1] at hr
  omega

theorem H_six (hi : 14 ≤ I.card) (hs : used c (evaluate c Iᶜ).ker ⊆ G) :
    6 ≤ projDim b (tangent x) G := by
  have hd : 3 ≤ finrank F (evaluate c Iᶜ).ker := by
    have := localRank_add8 c Iᶜ
    have := localRank_le c Iᶜ
    have := card19 I
    omega
  have hh := Submodule.finrank_mono
    (show tangent x ⊓ (evaluate b G).ker ≤ commonP (evaluate c Iᶜ).ker from
      inf_le_right.trans (r.law.ker_usedC hs))
  rw [commonP_three ((next_singular r.base.1).restrict r.shortC) hd
    (mem_P_iff.mpr r.shortC) r.base.1,finrank_span_singleton r.base.1] at hh
  have hr := projDim_add b (tangent x) G
  rw [tangent_dim r.base.1] at hr
  omega

theorem H_three_lower (hi : I.card = 13)
    (hl : 3 ≤ finrank F (shortened c (nextKernel x) I G)) :
    ∃ v ∈ nextKernel x, v ≠ 0 ∧ supp c v ⊆ G := by
  have hd : 2 ≤ finrank F (evaluate c Iᶜ).ker := by
    have := localRank_add8 c Iᶜ
    have := localRank_le c Iᶜ
    have := card19 I
    omega
  have hi' := dim_inf_in (short_le c (nextKernel x) I G) r.shortC
  rw [next_dim r.base] at hi'
  obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim (W :=
    shortened c (nextKernel x) I G ⊓ (evaluate c Iᶜ).ker) (by omega)
  exact ⟨v,hv.1.1,hn,short_support hv.1 hv.2⟩

end SilentFour

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.NoPlane

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem projDim_of_cut_eq (h : W ⊓ (evaluate a H).ker ≤ (evaluate a G).ker) :
    projDim a W G ≤ projDim a W H := by
  have := Submodule.finrank_mono (le_inf
    (show W ⊓ (evaluate a H).ker ≤ W from inf_le_left) h)
  have := projDim_add a W G
  have := projDim_add a W H
  omega

theorem projDim_one_kill {i : Labels} (hi : i ∈ G) (ha : i ∈ used a W)
    (hd : projDim a W G ≤ 1) (hu : u ∈ W) (hz : a i u = 0) : u ∈ (evaluate a G).ker := by
  have hm : 0 < projDim a W {i} := projDim_pos.mpr ⟨i,by simp,ha⟩
  have he : W ⊓ (evaluate a G).ker = W ⊓ (evaluate a {i}).ker := by
    apply Submodule.eq_of_le_of_finrank_le
      (inf_le_inf le_rfl (ker_mono a (Finset.singleton_subset_iff.mpr hi)))
    have := projDim_add a W {i}
    have := projDim_add a W G
    omega
  exact (he.ge (show u ∈ W ⊓ (evaluate a {i}).ker from
    ⟨hu,mem_evaluate_ker.mpr (by simpa)⟩)).2

theorem match_cover {d : I → F} (hd : d ∈ multiplierSpace a b W P I)
    (hf : projDim b P I ≤ projDim a W (lanes I d)) :
    used b P ∩ I ⊆ lanes I d := by
  have he := Submodule.eq_of_le_of_finrank_le (matching_iff.mp hd) (by
    rw [← lanes_rank (s := I) (a := a) (W := W) (d := d)]
    exact hf)
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hi
  obtain ⟨u,hu,hb⟩ := mem_used.mp h₁
  obtain ⟨w,hw⟩ := he.ge (Submodule.mem_map_of_mem hu)
  apply mem_lanes.mpr
  refine ⟨h₂,?_⟩
  intro hz
  have hh := congrFun hw ⟨i,h₂⟩
  rw [scaleRows_apply,hz,zero_mul,evaluate_apply] at hh
  exact hb hh.symm

namespace SilentFour
variable (r : SilentFour a b c x I) (g : GeneralCut a b x z)
include r g

theorem cutB_rows (hb : 1 ≤ matchDim a b (sectionAt x z) (prevKernel z) I)
    (hs : G ⊆ I) :
    projDim a (sectionAt x z) (G ∩ used b (tangent x)) ≤ projDim b (prevKernel z) G := by
  obtain ⟨d,hd,hn⟩ := exists_nonzero_of_dim hb
  have hc := match_cover hd (by rw [r.cutB_full g hd hn,r.cutB_dim g])
  have hl : G ∩ used b (tangent x) ⊆ lanes I d := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hi
    exact hc (Finset.mem_inter.mpr ⟨g.rows h₂,hs h₁⟩)
  exact (match_subrank hd hl).trans ((projDim_mono b (short_le _ _ _ _) _).trans
    (projDim_sub b _ Finset.inter_subset_left))

variable [Infinite F] (hi : I.card = 13) (h2 : (2 : F) ≠ 0)
include hi h2

theorem pivot_hit (p : CPivots a c x z I 3)
    (hfull : 3 ≤ projDim b (tangent x) p.allLanes) (i : Fin 3) :
    ∃ j ∈ lanes I (p.d i), j ∈ used b (tangent x) := by
  by_contra! hn
  let J := (Finset.univ : Finset (Fin 3)).erase i
  have hle : used b (tangent x) ∩ p.allLanes ⊆ J.biUnion (fun j => lanes I (p.d j)) := by
    intro l hl
    obtain ⟨hu,hl⟩ := Finset.mem_inter.mp hl
    obtain ⟨j,hj,hlj⟩ := Finset.mem_biUnion.mp hl
    have hne : j ≠ i := fun he => hn _ (he ▸ hlj) hu
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨hne,hj⟩,hlj⟩
  have hh := hfull.trans ((projDim_trim hle).trans (r.lanes_H_bound hi h2 g p le_rfl J))
  simp [J] at hh

theorem pivot_forces_three (p : CPivots a c x z I 3)
    (hfull : 3 ≤ projDim b (tangent x) p.allLanes) :
    3 ≤ projDim a (sectionAt x z) (p.allLanes ∩ used b (tangent x)) := by
  rw [g.rank]
  refine le_min ((p.allLanes_rank.trans (r.short_Q _)).trans (projDim_of_cut_eq ?_)) le_rfl
  intro u hu
  apply mem_evaluate_ker.mpr
  intro l hl
  obtain ⟨i,_,hli⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨j,hj,hbj⟩ := r.pivot_hit g hi h2 p hfull i
  have ha := r.active.ge (lanes_sub _ _ hj)
  have hz := mem_evaluate_ker.mp hu.2 j (Finset.mem_inter.mpr ⟨p.allLanes_sub i hj,hbj⟩)
  exact mem_evaluate_ker.mp (projDim_one_kill hj ha (r.pivot_one hi h2 g p le_rfl i)
    hu.1 hz) l hli

omit g in
theorem no_thirteen : False := by
  obtain ⟨z,g⟩ := choose_general r.base a b
  have := r.cut_koszul h2 g
  have := r.cutB_one g
  have := r.cutC_three hi h2 g
  have h1 : 1 ≤ matchDim a b (sectionAt x z) (prevKernel z) I := by omega
  have h3 : 3 ≤ matchDim a c (sectionAt x z) (nextKernel x) I := by omega
  obtain ⟨p⟩ := r.picks g h3
  obtain ⟨v,hv,hn,hs⟩ := r.H_three_lower hi p.allLanes_rank
  have ha := r.pivot_forces_three g hi h2 p (r.H_lower hs hn hv)
  have hb := r.cutB_rows g h1 p.allLanes_in
  have hc := r.H_general hs hn hv g (r.lanes_H_all hi h2 g p le_rfl)
  omega

end SilentFour

theorem Law.prev_fourteen [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (hx : Point x) :
    14 ≤ (used a (prevKernel x)).card := by
  have := h.weight_four h2 (prev_singular hx.1) (prev_dim hx)
  by_contra! hn
  have he : (used a (prevKernel x)).card = 13 := by omega
  exact (h.thirteen_silent h2 hx rfl he).no_thirteen he h2

end
end OctonionRank.RankTwenty

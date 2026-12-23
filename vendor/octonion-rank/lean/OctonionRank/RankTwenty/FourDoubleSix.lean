module

public import OctonionRank.RankTwenty.FourLineSupport

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}

theorem Law.kernel_rank (h : Law a b c) (hl : W ≤ nextKernel z) :
    projDim a W (supp c z) + localRank b (supp c z) ≤ (supp c z).card := by
  have hh := h.orth_subspaces (W := W) (P := ⊤) (Finset.Subset.refl (supp c z))
    (fun _ hw u _ => (cyc_rot z _ u).symm.trans
      ((cyc_zero_iff _ _).mpr (mem_next.mp (hl hw)) u))
    (fun _ _ _ _ _ hi _ _ => hi)
  unfold projDim at hh
  rw [Submodule.map_top] at hh
  exact hh

theorem tangent_product (hx : Point x) (ht : u ∈ tangent x) (hv : v ∈ nextKernel x) :
    partner u v ∈ prevKernel x := by
  rw [← (prev_singular hx.1).perp_eq (prev_dim hx)]
  exact partner_orth fun _ hw => pair_vanish hx hw hv ht

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem center_seven (hs : s.card = 13) (hz : supp c z ⊆ s) : 7 ≤ (supp c z).card := by
  have hh := h.four.C_six (mem_next.mpr h.flag.product) h.flag.last.1
  by_contra! hn
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (supp c z).card from by omega)
  have hk := h.whole.law.kernel_rank h.flag.right
  have hr := (h.whole.law.rot.rot.six_ranks h.two h.flag.last (by omega)).2
  have hg := rank_one_in_group (hz.trans h.active.ge) hi (by omega)
  have := Finset.card_le_card hg
  have := h.group_bound (h.active.ge (hz hi))
  omega

theorem last_weight (hs : s.card = 13) (hz : supp c z ⊆ G ∩ s)
    (hy : y ∈ W ⊓ (evaluate a G).ker) (hn : y ≠ 0) :
    (supp a y).card = 6 := by
  have hl := h.center_seven hs (hz.trans Finset.inter_subset_right)
  have he := disjoint_card ((supp_subset hy.1).trans h.active.le) (hz.trans Finset.inter_subset_right)
    ((supp_disjoint.mpr (show y ∈ (evaluate a G).ker from hy.2)).mono_right
      (hz.trans Finset.inter_subset_left))
  have := h.four.A_six (h.flag.left hy.1) hn
  omega

theorem last_impossible (hs : s.card = 13) (g : SingleC a c W x s i u)
    (hy : y ∈ W) (hi : a i y ≠ 0) (hn : u ∉ Submodule.span F {z})
    (hw : (supp a y).card = 6) : False := by
  have hy' : Point y := ⟨fun he => hi (by rw [he,map_zero]),h.flag.sing _ hy⟩
  let P := (evaluate b (supp a y)).ker
  have hl : P ≤ nextKernel y := fun _ hp =>
    h.whole.law.disjoint (supp_disjoint.mpr hp).symm
  have hd : finrank F P = 3 := by
    have := (h.whole.law.six_ranks h.two hy' hw).1
    have := localRank_add8 b (supp a y)
    unfold P
    omega
  have ht (p) (hp : p ∈ P) : partner p u ∈ omittedSpace a x (I \ s) := by
    refine h.whole.law.product_mem ?_
      (tangent_product h.flag.first (next_le_tangent (h.flag.left hy) hy'.1 (hl hp)) g.mem.1)
    intro j hj
    obtain ⟨hb,hc⟩ := Finset.mem_inter.mp hj
    refine Finset.mem_sdiff.mpr ⟨h.four.C_supp g.mem.1 hc,fun hj' => mem_supp.mp hb ?_⟩
    exact mem_evaluate_ker.mp hp _
      (group_subset_supp hy (mem_supp.mpr hi) (short_local g.mem (Finset.mem_inter.mpr ⟨hc,hj'⟩)))
  have := small_image_kernel (partnerR u) (h.small_omitted hs.ge) ht
  obtain ⟨p,hp,hp'⟩ := away_line (P := P ⊓ (partnerR u).ker) (by omega) h.flag.first.1
  exact h.C_outside g hn hy hi (Pencil.product g.ne (mem_prev.mpr (mem_next.mp g.mem.1))
    h.flag.first.1 (mem_prev.mpr (mem_next.mp ((partner_eq_zero _ _).mp hp.2))) hp'
    (h.flag.left hy) (mem_prev.mpr (mem_next.mp (hl hp.1))))

end FourCut

end
end OctonionRank.RankTwenty

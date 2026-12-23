module

public import OctonionRank.RankTwenty.LabelBasis

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


structure CThree (a c : Factors F) (W Z : Space F) (x : Vec 8 F) (s : LabelSet)
    (l : Fin 3 → Labels) (r t : Fin 3 → Vec 8 F) : Prop where
  basis : LabelBasis a W l r
  single : ∀ i, SingleC a c W x s (l i) (t i)
  off : ∀ i j, i ≠ j → c (l i) (t j) = 0
  diff : ∀ i j, t i - t j ∈ Z

variable {l : Fin 3 → Labels} {r t : Fin 3 → Vec 8 F}

theorem CThree.distinct (g : CThree a c W Z x s l r t) {i j : Fin 3} (hne : i ≠ j) :
    t i - t j ≠ 0 := fun he =>
  (g.single i).nonzero (by rw [sub_eq_zero.mp he,g.off i j hne])

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem C_basis (p : PivotsOn a c W (nextKernel x) s 3) :
    ∃ r, LabelBasis a W (fun i => (p.p i : Labels)) r := by
  apply label_basis _ _ _ h.flag.dim
  intro w hw hh
  have hr : projDim a W p.allLanes = finrank F W := by
    have he := projDim_le_dim a W p.allLanes
    rw [h.flag.dim] at he ⊢
    by_contra! hm
    have := h.C_line_small (G := p.allLanes) (by omega)
    have := p.allLanes_rank
    omega
  apply joint_zero hr hw
  intro j hj
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hj
  exact mem_evaluate_ker.mp (projDim_one_kill (p.p_in k)
    (h.active.ge (p.p k).property) (h.C_pivot_small p k) hw (hh k)) j hk

theorem C_three (ht : 3 ≤ matchDim a c W (nextKernel x) s) :
    ∃ l r t, CThree a c W Z x s l r t := by
  rw [← h.active] at ht
  obtain ⟨p⟩ := pick_on ht
  rw [h.active] at p
  obtain ⟨r,hr⟩ := h.C_basis p
  choose u hu he using fun i => h.single_from_pivot p i (h.C_pivot_small p i)
  have hd : finrank F Z + 1 = finrank F (nextKernel x) := by rw [h.pair.dimZ,next_dim h.flag.first]
  choose m hm hm' using fun i => scale_same_coset h.right hd (hu 0).mem.1
    (h.single_out (hu 0)) (hu i).mem.1 (h.single_out (hu i))
  refine ⟨_,r,fun i => m i • u i,hr,fun i => (hu i).scale (hm i),?_,?_⟩
  · intro i j hij
    rw [map_smul,he j i hij,smul_zero]
  intro i j
  simpa only [sub_sub_sub_cancel_right] using Z.sub_mem (hm' i) (hm' j)

theorem short_into_Z (hh : 2 ≤ finrank F (shortened c (nextKernel x) s G)) :
    ∃ v ∈ Z, v ≠ 0 ∧ supp c v ⊆ G := by
  have := h.pair.short_to h.right (next_dim h.flag.first) G
  obtain ⟨v,hv,hv'⟩ := exists_nonzero_of_dim (W := shortened c Z s G) (by omega)
  exact ⟨v,hv.1,hv',fun _ hk => short_local hv
    (Finset.mem_inter.mpr ⟨hk,h.Z_full.le (supp_subset hv.1 hk)⟩)⟩

theorem C_pair_group (g : CThree a c W Z x s l r t) {i j : Fin 3} (hne : i ≠ j) :
    6 ≤ (group a W (l i) ∪ group a W (l j)).card := by
  obtain ⟨v,hv,hn,hsub⟩ := h.short_into_Z (two_singles (g.single i) (g.single j) (g.off i j hne))
  exact (h.pair.lowC v ⟨hn,h.pair.right _ hv⟩).trans (Finset.card_le_card hsub)

end SixCut

end
end OctonionRank.RankTwenty

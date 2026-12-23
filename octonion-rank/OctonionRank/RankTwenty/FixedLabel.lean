module

public import OctonionRank.RankTwenty.FixedPlane

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace Five
variable (h : Five a b c x I)
include h

variable [IsAlgClosed F]


theorem heavy_plane (hi : heavyLabel c x I i)
    (hc : 8 < (afterRow c (nextKernel x) I i).card) :
    projDim a (prevKernel x) (afterRow c (nextKernel x) I i) ≤ 3 := by
  have hd := cutRow_dim (Finset.mem_inter.mp hi.1).1
  rw [next_dim h.base] at hd
  exact h.fixed_plane Finset.inter_subset_right hc (h.target hi) (by omega)

theorem no_light_group (hn : ¬ ∃ u, LightQ c x I u) (hi : i ∈ used c (nextKernel x) ∩ I) :
    ((used c (nextKernel x) ∩ I) ∩ group c (nextKernel x) i).card ≤ 2 := by
  let Q := nextKernel x
  let B := used c Q ∩ I
  let H := B ∩ group c Q i
  have ha := (Finset.mem_inter.mp hi).1
  have hh := group_one_rank ha
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp
    (show ¬ B ⊆ group c Q i from fun he => by
      have hl := projDim_trim (show used c Q ∩ I ⊆ group c Q i from he)
      rw [h.C_dim,hh] at hl
      omega)
  have hg : heavyLabel c x I j := ⟨hj,fun v hv => (hn ⟨_,hv⟩).elim⟩
  obtain ⟨q,g⟩ := choose_general h.base a b
  obtain ⟨d,hd,he⟩ := h.target hg q g
  have hsub : H ⊆ lanes I d := by
    rw [he,afterRow_eq (Finset.mem_inter.mp hj).1]
    intro k hk
    obtain ⟨hk,hh⟩ := Finset.mem_inter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hk,fun h₀ => hj' ?_⟩
    exact mem_group.mpr ⟨(Finset.mem_inter.mp hj).1,
      (mem_group.mp h₀).2.symm.trans (mem_group.mp hh).2⟩
  have hr := (subrank_match hd hsub).trans ((projDim_mono c
    (show cutRow c Q j ≤ Q from inf_le_left) H).trans
    ((projDim_sub c Q Finset.inter_subset_right).trans hh.le))
  rw [g.rank] at hr
  change H.card ≤ 2
  exact h.no_triple (G := H) (hsub.trans (lanes_sub _ _)) (by omega)

theorem light_exists : ∃ u, LightQ c x I u := by
  by_contra hn
  obtain ⟨i,hi,hk⟩ := removable_group h.B_spans (prev_dim h.base) Finset.inter_subset_left
    ((by decide : 8 < 12).trans_le h.Q_many) (fun i => h.no_light_group hn)
  have hg : heavyLabel c x I i := ⟨hi,fun v hv => (hn ⟨_,hv⟩).elim⟩
  have hm := Finset.card_inter_add_card_sdiff (used c (nextKernel x) ∩ I) (group c (nextKernel x) i)
  have := h.no_light_group hn hi
  have := h.Q_many
  have hf := h.heavy_plane hg (by rw [afterRow_eq (Finset.mem_inter.mp hi).1]; omega)
  rw [afterRow_eq (Finset.mem_inter.mp hi).1,hk] at hf
  omega

end Five

end
end OctonionRank.RankTwenty

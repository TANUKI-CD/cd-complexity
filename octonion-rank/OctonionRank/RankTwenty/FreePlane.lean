module

public import OctonionRank.RankTwenty.FreeCut

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


def flat (a : Factors F) (I : LabelSet) (y : Vec 8 F) := I \ supp a y

theorem mem_flat : i ∈ flat a I y ↔ i ∈ I ∧ a i y = 0 := by
  rw [flat,Finset.mem_sdiff,notMem_supp]

theorem flat_sub : flat a I y ⊆ I := Finset.sdiff_subset

structure FreePlane (a b c : Factors F) (x z y : Vec 8 F) (I : LabelSet) (i : Labels) : Prop
    extends FreeCut a b c x z I i where
  plane : ∃ δ : (I.erase i) → F, PlaneB a b (cutRow a (prevKernel x) i) z δ y

theorem Four.free_plane [IsAlgClosed F] (h : Four a b c x I) (hi : FreeAt a c x I i) :
    ∃ z y, FreePlane a b c x z y I i := by
  obtain ⟨z,g⟩ := h.free_cut hi
  obtain ⟨δ,hd,hn⟩ := exists_nonzero_of_dim (Nat.zero_lt_one.trans_le g.match_counts.1.ge)
  have hr := g.B_rank hd hn
  let W := cutRow a (prevKernel x) i
  have hh := projDim_add a W (lanes (I.erase i) δ)
  rw [hr,g.flag.dim] at hh
  obtain ⟨y,hy,hy'⟩ := exists_nonzero_of_dim (W := W ⊓ (evaluate a (lanes (I.erase i) δ)).ker)
    (by omega)
  exact ⟨z,y,g,δ,hd,hr,hy,hy'⟩


namespace FreePlane
variable [IsAlgClosed F] (h : FreePlane a b c x z y I i)
include h


local notation "J" => I.erase i
local notation "W₀" => cutRow a (prevKernel x) i

omit [IsAlgClosed F] in
theorem baseY : y ∈ W₀ := by obtain ⟨_,m⟩ := h.plane; exact m.kill.1

omit [IsAlgClosed F] in
theorem pointY : Point y := by
  obtain ⟨_,m⟩ := h.plane
  exact ⟨m.ne,h.flag.sing _ m.kill.1⟩

omit [IsAlgClosed F] in
theorem own : i ∈ flat a I y := mem_flat.mpr ⟨h.free.1,h.baseY.2⟩

omit [IsAlgClosed F] in
theorem core_dim : finrank F (coreB y z) = 3 :=
  coreB_dim h.pointY (mem_prev.mpr (mem_next.mp (h.flag.right h.baseY))) h.flag.last.1

omit [IsAlgClosed F] in
theorem core_map {δ : J → F} (m : PlaneB a b W₀ z δ y) :
    shortened b (prevKernel z) J (lanes J δ) = coreB y z := by
  apply Submodule.eq_of_le_of_finrank_le _ (h.core_dim.le.trans (h.plane_dim m).ge)
  exact fun _ hu => ⟨hu.1,mem_P.mp (m.kernel h.whole.law h.active) _ hu⟩

omit [IsAlgClosed F] in
theorem core_sub (hu : u ∈ coreB y z) : supp b u ∩ I ⊆ flat a I y := by
  obtain ⟨δ,m⟩ := h.plane
  have hl := (h.core_map m).ge hu
  intro j hj
  obtain ⟨hb,hj⟩ := Finset.mem_inter.mp hj
  by_cases he : j = i
  · exact he.symm ▸ h.own
  exact mem_flat.mpr ⟨hj,mem_evaluate_ker.mp m.kill.2 _
    (short_local hl (Finset.mem_inter.mpr ⟨hb,Finset.mem_erase.mpr ⟨he,hj⟩⟩))⟩

theorem upper : (flat a I y).card ≤ 8 := by
  have hh := h.four.A_supp h.baseY.1
  have := h.four.A_seven h.baseY.1 h.pointY.1
  have := h.four.card
  have := Finset.card_sdiff_add_card_eq_card hh
  unfold flat
  omega

theorem lower : 7 ≤ (flat a I y).card := by
  obtain ⟨R,hr,hd,he⟩ := cut_space (d := 2) _ h.core_dim.ge (b i)
  obtain ⟨u,hu,hn⟩ := away_line hd.ge h.flag.first.1
  have hh : supp b u ∩ I ⊆ (flat a I y).erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun h' => mem_supp.mp (Finset.mem_inter.mp hj).1
      (by rw [h']; exact he _ hu),h.core_sub (hr hu) hj⟩
  have ht := (h.long (hr hu).1 hn).trans (Finset.card_le_card hh)
  rw [Finset.card_erase_of_mem h.own] at ht
  omega


end FreePlane

end
end OctonionRank.RankTwenty

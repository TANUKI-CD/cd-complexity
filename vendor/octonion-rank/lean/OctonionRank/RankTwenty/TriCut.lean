module

public import OctonionRank.RankTwenty.InnerCut

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


structure TriCut (a b c : Factors F) (x z : Vec 8 F) (I s : LabelSet)
    (W Z : Space F) : Prop extends InnerCut a b c x z I s W where
  card : I.card = 14
  size : s.card = 11
  Zsub : Z ≤ cutBy c I
  dimZ : finrank F Z = 3

namespace TriCut
variable (h : TriCut a b c x z I s W Z)
include h


theorem five : Five a b c x I := ⟨h.whole,h.two,h.card⟩

theorem missing : (I \ s).card = 3 := by
  have := Finset.card_sdiff_add_card_eq_card h.sub
  have := h.size
  have := h.card
  omega

theorem right : Z ≤ nextKernel x := h.Zsub.trans h.whole.shortC

theorem faithful : Z ⊓ (evaluate c s).ker = ⊥ := h.five.Z_faithful h.Zsub h.sub h.size.ge

theorem Zdim : projDim c Z s = 3 := (h.five.Z_rank h.Zsub h.sub h.size.ge).trans h.dimZ

theorem Zused : used c Z ⊆ I := (used_mono h.Zsub).trans (cutBy_used _ _)

theorem Zlive [Infinite F] : 9 ≤ (used c Z ∩ s).card := by
  have := h.five.Z_large h.Zsub h.dimZ
  have := Finset.card_union_add_card_inter (used c Z) s
  have := Finset.card_le_card (Finset.union_subset h.Zused h.sub)
  have := h.size
  have := h.card
  omega

theorem rankC [Infinite F] : localRank c s = 7 := by
  obtain ⟨e⟩ := frame_exists _ h.flag.sing h.flag.dim
  rw [← h.active]
  exact (h.whole.law.eleven_ranks h.two e (h.active ▸ h.size)).2

theorem center [Infinite F] : z ∈ (evaluate c s).ker :=
  (h.flag.rankC h.whole.law h.active.le).2.mp h.rankC

theorem off_center [Infinite F] (hv : v ∈ Z) (hv' : v ≠ 0) :
    v ∉ Submodule.span F {z} := by
  intro he
  exact hv' ((Submodule.mem_bot F).mp (h.faithful.le
    ⟨hv,(Submodule.span_singleton_le_iff_mem _ _).mpr h.center he⟩))

theorem Cdim [Infinite F] : projDim c (nextKernel x) s = 3 := by
  have := h.flag.localC h.whole.law h.active.le
  rw [h.rankC] at this
  omega

theorem Cchange [Infinite F] :
    multiplierSpace a c W (nextKernel x) s = multiplierSpace a c W Z s := by
  have he := Submodule.eq_of_le_of_finrank_le (Submodule.map_mono (f := evaluate c s) h.right)
    (h.Cdim.le.trans h.Zdim.ge)
  unfold multiplierSpace
  rw [he]

theorem total [Infinite F] :
    5 ≤ matchDim a b W (prevKernel z) s + matchDim a c W Z s := by
  have hh := h.flag.koszul h.whole.law h.two h.active
  rw [h.rankB,h.rankC,h.size] at hh
  have he : matchDim a c W (nextKernel x) s = matchDim a c W Z s := by
    unfold matchDim
    rw [h.Cchange]
  omega

theorem C_two [Infinite F] : 2 ≤ matchDim a c W Z s := by
  have := (matchDim_proj b (prevKernel z) h.active).trans h.Bdim.le
  have := h.total
  omega

end TriCut

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.PencilFan

@[expose] public section

/-! Ranks on a pencil and at roots of its active labels. -/
namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P : Space F}
  {s : Finset Labels} {x : Vec 8 F}

theorem Pencil.root (h : Pencil W) (a : Factors F) (i : Labels) :
    ∃ x ∈ W, Point x ∧ supp a x ⊆ (used a W).erase i := by
  obtain ⟨W',h',hd,hz⟩ := cut_space (d := 1) W h.dim.ge (a i)
  obtain ⟨x,hx,hn⟩ := exists_nonzero_of_dim (W := W') (by omega)
  refine ⟨x,h' hx,⟨hn,h.sing _ (h' hx)⟩,fun j hj => ?_⟩
  exact Finset.mem_erase.mpr ⟨fun he => mem_supp.mp hj (he.symm ▸ hz _ hx),supp_subset (h' hx) hj⟩

theorem Law.commonN_ker (h : Law a b c) (W : Space F) :
    (evaluate b (used a W)).ker ≤ commonN W :=
  fun _ hy => mem_N_iff.mpr (h.commonB hy)

theorem Law.commonP_ker (h : Law a b c) (W : Space F) :
    (evaluate c (used a W)).ker ≤ commonP W :=
  fun _ hy => mem_P_iff.mpr (h.commonC hy)

theorem Law.pencil_ranks (h : Law a b c) (hw : Pencil W) :
    6 ≤ localRank b (used a W) ∧ 6 ≤ localRank c (used a W) := by
  have hb := Submodule.finrank_mono (h.commonN_ker W)
  have hc := Submodule.finrank_mono (h.commonP_ker W)
  rw [hw.next.dim] at hb
  rw [hw.prev.dim] at hc
  have := localRank_add8 b (used a W)
  have := localRank_add8 c (used a W)
  omega

theorem Law.pencil_eq_N (h : Law a b c) (hw : Pencil W)
    (hr : localRank b (used a W) = 6) :
    (evaluate b (used a W)).ker = commonN W := by
  apply Submodule.eq_of_le_of_finrank_le (h.commonN_ker W)
  rw [hw.next.dim]
  have := localRank_add8 b (used a W)
  omega

theorem Law.pencil_eq_P (h : Law a b c) (hw : Pencil W)
    (hr : localRank c (used a W) = 6) :
    (evaluate c (used a W)).ker = commonP W := by
  apply Submodule.eq_of_le_of_finrank_le (h.commonP_ker W)
  rw [hw.prev.dim]
  have := localRank_add8 c (used a W)
  omega

theorem Law.fan_ranks (h : Law a b c) (hw : Pencil W) :
    finrank F ((fanN W).map (evaluate b (used a W))) + 2 = localRank b (used a W) ∧
    finrank F ((fanP W).map (evaluate c (used a W))) + 2 = localRank c (used a W) := by
  have hh := dim_map_of_le _ ((h.commonN_ker W).trans hw.in_fanN)
  have hg := dim_map_of_le _ ((h.commonP_ker W).trans hw.in_fanP)
  rw [hw.fanN_dim] at hh
  rw [hw.fanP_dim] at hg
  have := localRank_add8 b (used a W)
  have := localRank_add8 c (used a W)
  omega

theorem redundant {ι V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [DecidableEq ι] (a : ι → Dual F V) {s : Finset ι} (h : localRank a s < s.card) :
    ∃ i ∈ s, localRank a (s.erase i) = localRank a s := by
  by_contra! hn
  have hs : Function.Surjective (evaluate a s) := by
    apply singleton_surjective
    intro i hi
    have hk : (evaluate a s).ker < (evaluate a (s.erase i)).ker := by
      refine lt_of_le_of_ne (ker_mono a (Finset.erase_subset _ _)) ?_
      intro he
      have h₁ := localRank_add a s
      have h₂ := localRank_add a (s.erase i)
      rw [he] at h₁
      exact hn i hi (by omega)
    obtain ⟨v,hv,hv'⟩ := IsConcreteLE.exists_of_lt hk
    have hu (j : ι) (hj : j ∈ s) (he : j ≠ i) :=
      mem_evaluate_ker.mp hv j (Finset.mem_erase.mpr ⟨he,hj⟩)
    refine ⟨v,?_,hu⟩
    intro hz
    apply hv'
    apply mem_evaluate_ker.mpr
    intro j hj
    by_cases he : j = i
    · rwa [he]
    exact hu j hj he
  rw [localRank,range_eq_top.mpr hs,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe] at h
  omega

variable [Infinite F]

theorem Law.pencil_nine (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hw : Pencil W) : 9 ≤ (used a W).card :=
  (h.seven_eight h2 hm).cut h hw.sing hw.dim.ge

/-- A redundant label can be chosen on either side since the pencil uses
at least nine terms. Taking its root gives a uniform upper bound. -/
theorem Law.pencil_upper (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hw : Pencil W) :
    localRank b (used a W) + 3 ≤ (used a W).card ∧
    localRank c (used a W) + 3 ≤ (used a W).card := by
  have hn := h.pencil_nine h2 hm hw
  constructor
  · obtain ⟨i,hi,hr⟩ := redundant b (s := used a W) (by have := localRank_le8 b (used a W); omega)
    obtain ⟨x,_,hx,hs⟩ := hw.root a i
    have := localRank_step b hs
    have := Finset.card_erase_of_mem hi
    have := (h.null_ranks hx.1 hx.2).2.2
    have := (h.seven_ranks h2 hm hx).2
    omega
  · obtain ⟨i,hi,hr⟩ := redundant c (s := used a W) (by have := localRank_le8 c (used a W); omega)
    obtain ⟨x,_,hx,hs⟩ := hw.root a i
    have := localRank_step c hs
    have := Finset.card_erase_of_mem hi
    have := (h.null_ranks hx.1 hx.2).2.2
    have := (h.seven_ranks h2 hm hx).1
    omega

theorem Law.pencil_ten (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7) :
    Capacity a 2 10 := by
  intro W hsing hd
  have hw : Pencil W := ⟨hsing,hd⟩
  by_contra! hlt
  have hr := h.pencil_ranks hw
  have hu := h.pencil_upper h2 hm hw
  have hn : (used a W).card = 9 := by omega
  have hN := h.pencil_eq_N hw (by omega)
  have hP := h.pencil_eq_P hw (by omega)
  have hs := used_ker_bound b (used a W)
  rw [hN,hn,show Fintype.card Labels = 19 from Fintype.card_fin _] at hs
  have hlow := h.rot.pencil_nine h2 hm.rot hw.next
  have hhigh := (h.rot.pencil_upper h2 hm.rot hw.next).1
  have hsub := h.rot.commonN_ker (commonN W)
  rw [hw.NN,← hP] at hsub
  obtain ⟨z,hz,hz'⟩ := exists_nonzero_of_dim (W := (evaluate c (used b (commonN W))).ker)
    (by have := localRank_add8 c (used b (commonN W)); omega)
  have hh : Disjoint (used b (commonN W)) (used a W) := used_disjoint.mpr hN.ge
  have hz₁ : z ∈ (evaluate c (used b (commonN W) ∪ used a W)).ker := by
    rw [ker_union]
    exact ⟨hz,hsub hz⟩
  have ht := supp_ker_bound hz₁
  rw [Finset.card_union_of_disjoint hh,hn, show Fintype.card Labels = 19 from Fintype.card_fin _] at ht
  have := h.rot.rot.weight hz'
  omega

theorem Law.pencil_seven (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hw : Pencil W) (hn : 10 ≤ (used a W).card) :
    7 ≤ localRank b (used a W) ∧ 7 ≤ localRank c (used a W) := by
  have hb := (h.rot.pencil_ten h2 hm.rot).rank
    (hw.next.sing.restrict (h.commonN_ker _)) (by omega)
  have hc := (h.rot.rot.pencil_ten h2 hm.rot.rot).rank
    (hw.prev.sing.restrict (h.commonP_ker _)) (by omega)
  omega

theorem Law.ten_ranks (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hw : Pencil W) (hn : (used a W).card = 10) :
    localRank b (used a W) = 7 ∧ localRank c (used a W) = 7 := by
  have := h.pencil_seven h2 hm hw hn.ge
  have := h.pencil_upper h2 hm hw
  omega

end
end OctonionRank.RankTwenty

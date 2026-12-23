module

public import OctonionRank.RankTwenty.Outside

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- Incidence data for a pair of opposing pencils at a point of
weight eight. The formulation also handles the reverse order. -/
structure Cross (a b c : Factors F) (Y Z P Q : Space F) (I : LabelSet) : Prop where
  side : Side b a Y P
  other : Pencil Z
  cap : Capacity a 2 10
  low : Lower b 8
  many : 10 ≤ (used b Y).card
  card : I.card = 11
  first : used b Y ⊆ I
  second : used c Z ⊆ I
  diff : ¬P ≤ Q
  ker : (evaluate a (used b Y)).ker ≤ Q
  inside : ∀ {u z}, z ∈ Z → z ≠ 0 → Disjoint (supp a u) (supp c z) → u ∈ Q
  separate : ∀ {u}, u ∈ P → Disjoint (supp a u) (used c Z) →
    u ∈ (evaluate a (used b Y)).ker
  orth : ∀ G ∈ groups b Y, ∃ w : G → F, (∀ i, w i ≠ 0) ∧
    ∀ u ∈ P, ∀ z ∈ Z, weighted w (evaluate a G u) (evaluate c G z) = 0
  double : ∀ G ∈ live b a Y P, G.card = 2 → projDim c Z G ≤ 1

variable {Q : Space F} {i o : Labels}

theorem intersect_supp (h : ¬Disjoint (supp a u) (supp c z)) :
    ∃ i, a i u ≠ 0 ∧ c i z ≠ 0 := by
  simpa using Finset.not_disjoint_iff.mp h

theorem Pencil.kill (h : Pencil Z) (c : Factors F) (i : Labels) :
    ∃ z ∈ Z, z ≠ 0 ∧ c i z = 0 := by
  obtain ⟨z,hz,hp,he⟩ := h.root c i
  exact ⟨z,hz,hp.1,notMem_supp.mp fun hi => Finset.notMem_erase _ _ (he hi)⟩

namespace Cross
variable (h : Cross a b c Y Z P Q I)
include h

theorem outside : ∃ G ∈ live b a Y P, ∃ u ∈ (evaluate a (used b Y \ G)).ker, u ∉ Q :=
  h.side.outside h.ker h.diff

theorem bound : I.card ≤ (used b Y).card + 1 := by have := h.many; rw [h.card]; omega

theorem overlap (hu : u ∉ Q) (hz : z ∈ Z) (hn : z ≠ 0) :
    ∃ i ∈ I, a i u ≠ 0 ∧ c i z ≠ 0 := by
  obtain ⟨i,hi,hj⟩ := intersect_supp fun hd => hu (h.inside hz hn hd)
  exact ⟨i,h.second (supp_subset hz (mem_supp.mpr hj)),hi,hj⟩

theorem two (hg : G ∈ live b a Y P) (hu : u ∈ (evaluate a (used b Y \ G)).ker)
    (hz : z ∈ Z) (hi : i ∈ used b Y) (hai : a i u ≠ 0) (hci : c i z ≠ 0)
    {J : LabelSet} (hj : supp c z ⊆ J) : 2 ≤ (G ∩ J).card := by
  have hi' : i ∈ G := by
    by_contra hn
    exact hai (mem_evaluate_ker.mp hu i (Finset.mem_sdiff.mpr ⟨hi,hn⟩))
  obtain ⟨w,hw,he⟩ := h.orth _ (mem_live.mp hg).1
  have hp := (h.side.block _ (mem_live.mp hg).1).inside hu
  obtain ⟨j,hj',hne,_,hcj⟩ := weighted_two hw (he _ hp z hz) hi' hai hci
  exact subset_two (Finset.mem_inter.mpr ⟨hj',hj (mem_supp.mpr hcj)⟩)
    (Finset.mem_inter.mpr ⟨hi',hj (mem_supp.mpr hci)⟩) hne

/-- At most two labels in the group. After killing one, the overlap
of this lift with the opposite root is confined to the omitted label. -/
theorem find_omission (hg : G ∈ live b a Y P) (hs : G.card ≤ 2)
    (hv : v ∈ (evaluate a (used b Y \ G)).ker) (hn : v ∉ Q) :
    ∃ o ∈ I, o ∉ used b Y ∧ ∃ z ∈ Z, z ≠ 0 ∧ c o z ≠ 0 ∧
      ∀ i ∈ used b Y, a i v ≠ 0 → c i z = 0 := by
  obtain ⟨i,hi⟩ := groups_nonempty (mem_live.mp hg).1
  obtain ⟨z,hz,h₀,hiz⟩ := h.other.kill c i
  have he : ∀ j ∈ used b Y, a j v ≠ 0 → c j z = 0 := by
    intro j hj haj
    by_contra hcj
    have hh := h.two hg hv hz hj haj hcj (Finset.Subset.refl _)
    have hle : G ∩ supp c z ⊆ G.erase i := by
      intro k hk
      obtain ⟨hk₁,hk₂⟩ := Finset.mem_inter.mp hk
      exact Finset.mem_erase.mpr ⟨fun hki => mem_supp.mp hk₂ (hki.symm ▸ hiz),hk₁⟩
    have := Finset.card_le_card hle
    have := Finset.card_erase_of_mem hi
    omega
  obtain ⟨o,ho,ha,hc⟩ := h.overlap hn hz h₀
  exact ⟨o,ho,fun hm => hc (he o hm ha),z,hz,h₀,hc,he⟩

theorem ten_omit (hs : (used b Y).card = 10) :
    ∃ o ∈ I, o ∉ used b Y ∧ ∃ v ∉ Q, ∃ z ∈ Z, z ≠ 0 ∧ c o z ≠ 0 ∧
      ∀ i ∈ used b Y, a i v ≠ 0 → c i z = 0 := by
  obtain ⟨G,hg,v,hv,hn⟩ := h.outside
  have := h.side.pencil.group_bound h.low (mem_live.mp hg).1
  obtain ⟨o,ho,ho',z,hz,he⟩ := h.find_omission hg (by omega) hv hn
  exact ⟨o,ho,ho',v,hn,z,hz,he⟩

/-- A group with no overlap could cancel the omitted coordinate,
forcing the outside lift back into Q. -/
theorem ten_hit (hs : (used b Y).card = 10) (hu : u ∈ P) (hi : i ∈ used b Y)
    (ha : a i u ≠ 0) : ∃ z ∈ Z, ∃ j ∈ used b Y, a j u ≠ 0 ∧ c j z ≠ 0 := by
  obtain ⟨o,ho,ho',v,hv,z,hz,hn,_,he⟩ := h.ten_omit hs
  by_contra! hh
  have hd (t : Vec 8 F) (ht : t ∈ Z) (j : Labels) (hj : j ≠ o) (haj : a j u ≠ 0) :
      c j t = 0 := by
    by_contra hcj
    have hj' := h.second (supp_subset ht (mem_supp.mpr hcj))
    exact hj (unique_omit h.first h.bound hj' (fun hu' => hcj (hh t ht j hu' haj)) ho ho')
  obtain ⟨t,ht,htn,hto⟩ := h.other.kill c o
  have huQ := h.inside ht htn (disjoint_of_no_overlap (a := a) (u := u) (by
    intro j hj
    by_cases hm : j = o
    · rwa [hm]
    exact hd t ht j hm hj))
  have hau : a o u ≠ 0 := by
    intro h₀
    apply ha
    apply mem_evaluate_ker.mp (h.separate hu _) i hi
    apply Finset.disjoint_left.mpr
    intro j haj hcj
    obtain ⟨t,ht,he'⟩ := mem_used.mp hcj
    by_cases hm : j = o
    · exact mem_supp.mp haj (hm.symm ▸ h₀)
    exact he' (hd t ht j hm (mem_supp.mp haj))
  let r := a o v / a o u
  have hvQ : v - r • u ∈ Q := by
    apply h.inside hz hn
    apply disjoint_of_no_overlap
    intro j hj
    rw [map_sub,map_smul,smul_eq_mul] at hj
    by_cases hm : j = o
    · subst j
      exact False.elim (hj (by rw [show r * a o u = a o v from div_mul_cancel₀ _ hau,sub_self]))
    by_contra hcj
    have hj' := h.second (supp_subset hz (mem_supp.mpr hcj))
    have hjs : j ∈ used b Y := by
      by_contra hm'
      exact hm (unique_omit h.first h.bound hj' hm' ho ho')
    have h₁ : a j v = 0 := by by_contra h₁; exact hcj (he j hjs h₁)
    have h₂ : a j u = 0 := by by_contra h₂; exact hcj (hh z hz j hjs h₂)
    exact hj (by rw [h₁,h₂,mul_zero,sub_zero])
  exact hv (by simpa using Q.add_mem hvQ (Q.smul_mem r huQ))

theorem ten_size (hs : (used b Y).card = 10) (hg : G ∈ live b a Y P) :
    2 ≤ G.card ∧ G ⊆ used c Z := by
  have hr := h.side.block G (mem_live.mp hg).1
  obtain ⟨u,hu,i,hi,hai⟩ := hr.lift_nonzero (mem_live.mp hg).2
  obtain ⟨z,hz,j,hj,haj,hcj⟩ := h.ten_hit hs (hr.inside hu) (hr.sub hi) hai
  have h₁ := h.two hg hu hz hj haj hcj (show supp c z ⊆ used c Z from supp_subset hz)
  have := h.side.pencil.group_bound h.low (mem_live.mp hg).1
  have h₂ := Finset.card_le_card (Finset.inter_subset_left (s₁ := G) (s₂ := used c Z))
  have hh := Finset.eq_of_subset_of_card_le
    (show G ∩ used c Z ⊆ G from Finset.inter_subset_left) (by omega)
  exact ⟨by omega,hh.ge.trans Finset.inter_subset_right⟩

theorem size (hg : G ∈ live b a Y P) : 2 ≤ G.card := by
  by_cases hs : (used b Y).card = 10
  · exact (h.ten_size hs hg).1
  have := h.side.size h.cap hg
  have := h.many
  omega

theorem one_full (hr : Cross a c b Z Y Q P I) :
    used b Y = I ∨ used c Z = I := by
  by_contra! hh
  have h₁ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.first,hh.1⟩)
  have h₂ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.second,hh.2⟩)
  have := h.card
  have := h.many
  have := hr.many
  have hs : (used b Y).card = 10 := by omega
  obtain ⟨o,ho,ho',_,_,z,hz,_,he,_⟩ := h.ten_omit hs
  have hsub : (live b a Y P).biUnion (fun G => G) ⊆ (used c Z).erase o := by
    intro i hi
    obtain ⟨G,hg,hj⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_erase.mpr ⟨fun hio => ho' (hio ▸ groups_sub (mem_live.mp hg).1 hj),
      (h.ten_size hs hg).2 hj⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion (live_pw _ _ _ _),Finset.card_erase_of_mem
    (supp_subset hz (mem_supp.mpr he))] at hc
  have hl := Finset.sum_le_sum (s := live b a Y P) (fun _ hg => h.size hg)
  rw [Finset.sum_const,h.side.count,smul_eq_mul] at hl
  omega

end Cross

end
end OctonionRank.RankTwenty

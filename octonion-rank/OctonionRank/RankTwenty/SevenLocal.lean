module

public import OctonionRank.RankTwenty.SmallCounts

@[expose] public section

/-! At minimum at least seven, rule out eleven active labels on a
three-space, then force both evaluations to have rank seven at twelve. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P : Space F} {s : Finset Labels}

theorem Law.three_sub_B (h : Law a b c) (e : Frame W) :
    (evaluate b (used a W)).ker ≤ prevKernel e.Z :=
  (h.three_kerB e).trans ((Submodule.span_singleton_le_iff_mem _ _).mpr e.incident)

theorem Law.three_sub_C (h : Law a b c) (e : Frame W) :
    (evaluate c (used a W)).ker ≤ nextKernel e.X :=
  (h.three_kerC e).trans ((Submodule.span_singleton_le_iff_mem _ _).mpr e.incident)

variable [Infinite F]

theorem Law.seven_twelve (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7) :
    Capacity a 3 12 := by
  intro W hw hd
  have h₁ := h.weight_three h2 hw hd
  by_contra! hlt
  have hn : (used a W).card = 11 := by omega
  obtain ⟨e⟩ := frame_exists W hw hd
  obtain ⟨hb,hc⟩ := h.eleven_ranks h2 e hn
  obtain ⟨hsubB,hkerB⟩ := h.rot.rot.short_kerC h2 hm.third e.Z_point ((h.Z_silent e).mp hc)
  obtain ⟨hsubC,hkerC⟩ := h.rot.short_kerB h2 hm.second e.X_point ((h.X_silent e).mp hb)
  have hub := h.local_fourB e
  have huc := h.local_fourC e
  have htb := eleven_no_split hm.first hm.second hw hd hn
    (prev_singular e.Z_ne) (prev_dim e.Z_point) (by omega) hsubB hkerB (h.three_sub_B e)
  have htc := eleven_no_split hm.first hm.third hw hd hn
    (next_singular e.X_ne) (next_dim e.X_point) (by omega) hsubC hkerC (h.three_sub_C e)
  have := h.koszul h2 e
  omega

theorem Law.seven_two (h : Law a b c) (ha : Lower a 7)
    (hw : Singular W) (hd : finrank F W = 3) (hn : (used a W).card = 12)
    {v : Factors F} (hv : Capacity v 3 12) (hp : Singular P)
    (hdp : finrank F P = 4) (hle : (evaluate v (used a W)).ker ≤ P)
    (hr : localRank v (used a W) = 7) : matchDim a v W P (used a W) ≤ 2 := by
  have := dim_local_four hdp hle
  apply no_three_pivots (P := P) (b := v) h ha hw hd hn (by omega)
  intro G hG
  have := short_rank hle G
  have := localRank_add8 v (used a W)
  have := hv.short (s := used a W) hp G (by omega)
  omega

omit [Infinite F] in
theorem seven_three (ha : Lower a 7) (hb : Lower b 7)
    (hw : Singular W) (hd : finrank F W = 3) (hn : (used a W).card = 12)
    (hp : Singular P) (hdp : finrank F P = 4) (hle : (evaluate b (used a W)).ker ≤ P)
    (hr : localRank b (used a W) = 8)
    (hsub : (evaluate b (used a W)ᶜ).ker ≤ P)
    (hk : (used a W).card ≤ finrank F (evaluate b (used a W)ᶜ).ker + 10) :
    matchDim a b W P (used a W) ≤ 3 := by
  have := dim_local_four hdp hle
  apply no_four_pivots ha hw hd (by omega) (by omega)
  exact fun G hg => hb.short_intersection hp hsub G (by omega)

theorem Law.seven_twelve_ranks (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hw : Singular W) (hd : finrank F W = 3) (hn : (used a W).card = 12) :
    localRank b (used a W) = 7 ∧ localRank c (used a W) = 7 := by
  obtain ⟨e⟩ := frame_exists W hw hd
  have hkb := h.koszul h2 e
  have hsum := h.rank_sum_three h2 e
  obtain ⟨h₁,h₂⟩ := h.three_ranks e
  have hb7 (hb : localRank b (used a W) = 7) := h.seven_two hm.first hw hd hn
    (h.rot.seven_twelve h2 hm.rot) (prev_singular e.Z_ne) (prev_dim e.Z_point)
    (h.three_sub_B e) hb
  have hc7 (hc : localRank c (used a W) = 7) := h.seven_two hm.first hw hd hn
    (h.rot.rot.seven_twelve h2 hm.rot.rot) (next_singular e.X_ne) (next_dim e.X_point)
    (h.three_sub_C e) hc
  by_cases hb : localRank b (used a W) = 7
  · by_cases hc : localRank c (used a W) = 7
    · exact ⟨hb,hc⟩
    obtain ⟨hsub,hker⟩ := h.rot.short_kerB h2 hm.second e.X_point ((h.X_silent e).mp hb)
    have ht₁ := hb7 hb
    have ht₂ := seven_three hm.first hm.third hw hd hn
      (next_singular e.X_ne) (next_dim e.X_point) (h.three_sub_C e) (by omega) hsub hker
    omega
  · have hc : localRank c (used a W) = 7 := by omega
    obtain ⟨hsub,hker⟩ := h.rot.rot.short_kerC h2 hm.third e.Z_point ((h.Z_silent e).mp hc)
    have ht₁ := hc7 hc
    have ht₂ := seven_three hm.first hm.second hw hd hn
      (prev_singular e.Z_ne) (prev_dim e.Z_point) (h.three_sub_B e) (by omega) hsub hker
    omega

end
end OctonionRank.RankTwenty

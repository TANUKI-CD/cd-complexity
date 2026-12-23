module

public import OctonionRank.RankTwenty.SevenLocal

@[expose] public section

/-! Exclusion of global minimum seven. This deduction uses only the
intrinsic thirteen-term bound on a singular four-space. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P : Space F} {s : Finset Labels}
  {x z : Vec 8 F}

theorem Lower.exact_compl {n : ℕ} (h : Lower a n) (hx : Point x)
    (hs : x ∈ (evaluate a s).ker) (he : s.card + n = 19) :
    supp a x = sᶜ := by
  apply Finset.eq_of_subset_of_card_le (supp_ker_subset hs)
  rw [Finset.card_compl,show Fintype.card Labels = 19 from Fintype.card_fin _]
  have := h x hx
  omega

theorem disjoint_false (hz : (supp c z).card ≥ 7) (he : supp c z = sᶜ)
    (hc : sᶜ ⊆ used b W) (hs : z ∈ (evaluate c (used b W)).ker) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (supp c z).card by omega)
  exact mem_supp.mp hi (mem_evaluate_ker.mp hs i (hc (he.le hi)))

theorem twelve_match_one (ha : Lower a 7)
    (hw : Singular W) (hd : finrank F W = 3) (hn : (used a W).card = 12)
    (hp : Singular P) (hdp : finrank F P = 4) (hb4 : Capacity b 4 13)
    (hle : (evaluate b (used a W)).ker ≤ P) (hr : localRank b (used a W) = 7)
    (hu : ∀ U : Space F, U ≤ P → (evaluate b (used a W)).ker ≤ U →
      finrank F U = 3 → 13 ≤ (used b U).card) :
    matchDim a b W P (used a W) ≤ 1 := by
  have hdim := dim_local_four hdp hle
  by_contra! ht
  obtain ⟨G,hg,hs⟩ := two_on_line (b := b) (P := P) ha hw hd (by omega) ht
  let R := shortened b P (used a W) G
  have hcap := localRank_add8 b (used a W)
  have hsr := short_rank hle G
  have hlow : 3 ≤ finrank F R := by unfold R; omega
  have hleR : R ≤ P := short_le _ _ _ _
  have hk : (evaluate b (used a W)).ker ≤ R := ker_short hle G
  have hglobal : 13 ≤ (used b R).card := by
    by_cases he : finrank F R = 3
    · exact hu R hleR hk he
    exact hb4.mono (hp.restrict hleR) (by omega)
  have hcard := short_card b P (used a W) G
  rw [show Fintype.card Labels = 19 from Fintype.card_fin _] at hcard
  unfold R at hglobal
  omega

variable [Infinite F]

theorem Law.seven_thirteen (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7) :
    Capacity a 3 13 := by
  intro W hw hd
  have hu := h.seven_twelve h2 hm W hw hd
  by_contra! hlt
  have hn : (used a W).card = 12 := by omega
  obtain ⟨e⟩ := frame_exists W hw hd
  obtain ⟨hb,hc⟩ := h.seven_twelve_ranks h2 hm hw hd hn
  have hx := (h.X_silent e).mp hb
  have hz := (h.Z_silent e).mp hc
  have heX := hm.second.exact_compl e.X_point hx (by omega)
  have heZ := hm.third.exact_compl e.Z_point hz (by omega)
  have htb : matchDim a b W (prevKernel e.Z) (used a W) ≤ 1 := by
    apply twelve_match_one hm.first hw hd hn (prev_singular e.Z_ne) (prev_dim e.Z_point)
      (h.rot.cap4 h2) (h.three_sub_B e) hb
    intro U hu hku hdu
    have hu' := (prev_singular e.Z_ne).restrict hu
    have hl := h.rot.seven_twelve h2 hm.rot U hu' hdu
    by_contra! hlow
    have hr := (h.rot.seven_twelve_ranks h2 hm.rot hu' hdu (by omega)).1
    obtain ⟨f⟩ := frame_exists U hu' hdu
    exact disjoint_false (hm.third _ e.Z_point) heZ (heX.ge.trans (supp_subset (hku hx)))
      (h.rot.silent_commonB f hu hr)
  have htc : matchDim a c W (nextKernel e.X) (used a W) ≤ 1 := by
    apply twelve_match_one hm.first hw hd hn (next_singular e.X_ne) (next_dim e.X_point)
      (h.rot.rot.cap4 h2) (h.three_sub_C e) hc
    intro U hu hku hdu
    have hu' := (next_singular e.X_ne).restrict hu
    have hl := h.rot.rot.seven_twelve h2 hm.rot.rot U hu' hdu
    by_contra! hlow
    have hr := (h.rot.rot.seven_twelve_ranks h2 hm.rot.rot hu' hdu (by omega)).2
    obtain ⟨f⟩ := frame_exists U hu' hdu
    exact disjoint_false (hm.second _ e.X_point) heX (heZ.ge.trans (supp_subset (hku hz)))
      (h.rot.rot.silent_commonC f hu hr)
  have := h.koszul h2 e
  omega

theorem Law.seven_eight (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7) : Lower a 8 := by
  intro x hx
  have hl := hm.first x hx
  have hr := h.opp_ranks hx.1 (h.rot.seven_thirteen h2 hm.rot)
    (h.rot.rot.seven_thirteen h2 hm.rot.rot) (by omega)
  have := (h.null_ranks hx.1 hx.2).2.2
  omega

theorem Law.seven_floor (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7) :
    Floor a b c 8 :=
  ⟨h.seven_eight h2 hm,h.rot.seven_eight h2 hm.rot,h.rot.rot.seven_eight h2 hm.rot.rot⟩

/-- No nineteen-term law can have global minimum null support seven. -/
theorem no_seven (h2 : (2 : F) ≠ 0) : ¬ AtMinimum F 7 := by
  rintro ⟨a,b,c,h,hm,x,hx,hs⟩
  have := h.seven_eight h2 hm x hx
  omega

theorem Law.seven_fourteen (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7) :
    Capacity a 3 14 := by
  intro W hw hd
  have hl := h.seven_thirteen h2 hm W hw hd
  by_contra! hlt
  have hn : (used a W).card = 13 := by omega
  obtain ⟨e⟩ := frame_exists W hw hd
  have hm' := h.seven_floor h2 hm
  have hb := hm'.second.rank_on_many
    ((prev_singular e.Z_ne).restrict (h.three_sub_B e)) (by omega)
  have hc := hm'.third.rank_on_many
    ((next_singular e.X_ne).restrict (h.three_sub_C e)) (by omega)
  have hub := h.local_fourB e
  have huc := h.local_fourC e
  have htb : matchDim a b W (prevKernel e.Z) (used a W) ≤ 3 := by
    apply no_four_pivots hm'.first hw hd (by omega) (by omega)
    intro G hg
    have := (h.rot.seven_thirteen h2 hm.rot).short (prev_singular e.Z_ne) G hg
    omega
  have htc : matchDim a c W (nextKernel e.X) (used a W) ≤ 3 := by
    apply no_four_pivots hm'.first hw hd (by omega) (by omega)
    intro G hg
    have := (h.rot.rot.seven_thirteen h2 hm.rot.rot).short (next_singular e.X_ne) G hg
    omega
  have := h.koszul h2 e
  omega

theorem Law.seven_fifteen (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7) :
    Capacity a 4 15 := (h.seven_fourteen h2 hm).next (by decide)

theorem Law.seven_ranks (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hx : Point x) : 6 ≤ localRank b (supp a x) ∧ 6 ≤ localRank c (supp a x) := by
  have := hm.first _ hx
  have := h.opp_ranks hx.1 (h.rot.seven_fourteen h2 hm.rot)
    (h.rot.rot.seven_fourteen h2 hm.rot.rot) (by omega)
  omega

theorem Law.eight_ranks (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hx : Point x) (hs : (supp a x).card = 8) :
    localRank b (supp a x) = 6 ∧ localRank c (supp a x) = 6 := by
  have := h.seven_ranks h2 hm hx
  have := (h.null_ranks hx.1 hx.2).2.2
  omega

end
end OctonionRank.RankTwenty

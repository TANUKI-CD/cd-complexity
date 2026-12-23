module

public import OctonionRank.RankTwenty.WeightEight

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- Every group has a nonzero vector of a pencil killing that
group when the pencil lies in the rank-seven fan. -/
theorem Side.group_zero (h : Side a b W P) (hy : Pencil Y) (hle : Y ≤ P)
    (hg : G ∈ groups a W) : ∃ v ∈ Y, v ≠ 0 ∧ v ∈ (evaluate b G).ker := by
  have := projDim_add b Y G
  have := (projDim_mono b hle G).trans (h.line G hg)
  have := hy.dim
  obtain ⟨v,hv,hv'⟩ := exists_nonzero_of_dim (W := Y ⊓ (evaluate b G).ker) (by omega)
  exact ⟨v,hv.1,hv',hv.2⟩

theorem disjoint_group_ker (hs : supp b y ⊆ I) (hy : y ∈ (evaluate b G).ker)
    (hz : z ∈ (evaluate c (I \ G)).ker) : Disjoint (supp b y) (supp c z) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact mem_supp.mp hj (mem_evaluate_ker.mp hz i (Finset.mem_sdiff.mpr
    ⟨hs hi,fun hg => mem_supp.mp hi (mem_evaluate_ker.mp hy i hg)⟩))

theorem ker_both (h : Law a b c) (hs : supp a x ⊆ I) (hx : x ∈ (evaluate a I).ker) :
    x = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (supp a x).card from
    lt_of_lt_of_le (by decide) (h.weight hn))
  exact mem_supp.mp hi (mem_evaluate_ker.mp hx i (hs hi))

theorem Side.kernel_point (h : Side a b W P) (hwb : Singular (evaluate b (used a W)).ker) :
    ∃ y ∈ (evaluate b (used a W)).ker, Point y := by
  have := localRank_add8 b (used a W)
  have := h.rank
  obtain ⟨y,hy,hn⟩ := exists_nonzero_of_dim (W := (evaluate b (used a W)).ker) (by omega)
  exact ⟨y,hy,hn,hwb _ hy⟩

/-- A second pencil on the same ten labels would force the opposing
fans to coincide by disjointness at each group. -/
theorem Law.not_shared_N (h : Law a b c) (hw : Pencil W)
    (hb : Side a b W (fanN W)) (hc : Side a c W (fanP W))
    (hy : Pencil Y) (hsub : used b Y ⊆ used a W) (hle : Y ≤ fanN W) : False := by
  have hn : ¬fanP W ≤ fanN Y := by
    intro hle'
    have he := Submodule.eq_of_le_of_finrank_le hle' (by rw [hw.fanP_dim,hy.fanN_dim])
    have hy' : Y ≤ commonN W := fun v hv => mem_N.mpr fun w hw' =>
      hw.otherN hy (perp_inj he) _ hw' _ hv
    have he' := Submodule.eq_of_le_of_finrank_le hy' (by rw [hw.next.dim,hy.dim])
    obtain ⟨y,hy₀,hp⟩ := hb.kernel_point (hw.next.sing.restrict (h.commonN_ker _))
    have hy₁ := he'.ge (h.commonN_ker W hy₀)
    exact hp.1 (ker_both h.rot ((supp_subset hy₁).trans hsub) hy₀)
  have hk := (ker_mono c hsub).trans ((h.rot.commonN_ker Y).trans hy.in_fanN)
  obtain ⟨G,hg,z,hz,hnz⟩ := hc.outside hk hn
  obtain ⟨v,hv,hv',he⟩ := hb.group_zero hy hle (mem_live.mp hg).1
  exact hnz (next_le_fan hv hv' (mem_next.mpr
    (h.rot.disjoint (disjoint_group_ker ((supp_subset hv).trans hsub) he hz))))

theorem Law.not_shared_P (h : Law a b c) (hw : Pencil W)
    (hb : Side a b W (fanN W)) (hc : Side a c W (fanP W))
    (hz : Pencil Z) (hsub : used c Z ⊆ used a W) (hle : Z ≤ fanP W) : False := by
  have hn : ¬fanN W ≤ fanP Z := by
    intro hle'
    have he := Submodule.eq_of_le_of_finrank_le hle' (by rw [hw.fanN_dim,hz.fanP_dim])
    have hz' : Z ≤ commonP W := fun v hv => mem_P.mpr fun w hw' =>
      hz.otherN hw (perp_inj he.symm) _ hv _ hw'
    have he' := Submodule.eq_of_le_of_finrank_le hz' (by rw [hw.prev.dim,hz.dim])
    obtain ⟨z,hz₀,hp⟩ := hc.kernel_point (hw.prev.sing.restrict (h.commonP_ker _))
    have hz₁ := he'.ge (h.commonP_ker W hz₀)
    exact hp.1 (ker_both h.rot.rot ((supp_subset hz₁).trans hsub) hz₀)
  have hk := (ker_mono b hsub).trans ((h.rot.rot.commonP_ker Z).trans hz.in_fanP)
  obtain ⟨G,hg,y,hy,hny⟩ := hb.outside hk hn
  obtain ⟨v,hv,hv',he⟩ := hc.group_zero hz hle (mem_live.mp hg).1
  exact hny (prev_le_fan hv hv' (mem_prev.mpr
    (h.rot.disjoint (disjoint_group_ker ((supp_subset hv).trans hsub) he hy).symm)))

theorem Pencil.fanN_of_prev (hw : Pencil W) (hz : z ∈ commonP W) (hn : z ≠ 0) :
    prevKernel z ≤ fanN W :=
  (prev_singular hn).le_perp.trans (perp_anti (fun _ hy => mem_prev.mpr (hw.incident hy hz)))

theorem Pencil.fanP_of_next (hw : Pencil W) (hy : y ∈ commonN W) (hn : y ≠ 0) :
    nextKernel y ≤ fanP W :=
  (next_singular hn).le_perp.trans (perp_anti (fun _ hz => mem_next.mpr (hw.incident hy hz)))

theorem Law.complN (h : Law a b c) (hz : z ∈ (evaluate c I).ker) :
    (evaluate b Iᶜ).ker ≤ prevKernel z := fun _ hv => mem_prev.mpr
  (h.rot.disjoint ((supp_disjoint.mpr hz).symm.mono_left
    (show supp b _ ⊆ I by simpa using supp_ker_subset hv)))

theorem Law.complP (h : Law a b c) (hy : y ∈ (evaluate b I).ker) :
    (evaluate c Iᶜ).ker ≤ nextKernel y := fun _ hv => mem_next.mpr
  (h.rot.disjoint ((supp_disjoint.mpr hy).mono_right
    (show supp c _ ⊆ I by simpa using supp_ker_subset hv)))

end
end OctonionRank.RankTwenty

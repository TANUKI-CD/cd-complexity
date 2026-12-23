module

public import OctonionRank.RankTwenty.Weighted

@[expose] public section

/-! Splitting into direction groups from the rank drops at their roots.
No choice of an interpolation parameter is needed. -/
namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P : Space F}
  {s G H : LabelSet} {x y z : Vec 8 F}

structure FullBlock (b : Factors F) (P : Space F) (s G : LabelSet) : Prop where
  sub : G ⊆ s
  inside : (evaluate b (s \ G)).ker ≤ P
  image : blockImage b s G = P.map (evaluate b G)

theorem FullBlock.lift (h : FullBlock b P s G) (hy : y ∈ P) :
    ∃ v ∈ (evaluate b (s \ G)).ker, ∀ i ∈ G, b i v = b i y := by
  have hv : evaluate b G y ∈ blockImage b s G := h.image.ge (Submodule.mem_map_of_mem hy)
  obtain ⟨v,hv,he⟩ := hv
  exact ⟨v,hv,fun i hi => congrFun he ⟨i,hi⟩⟩

theorem FullBlock.dim (h : FullBlock b P s G) :
    projDim b P G + localRank b (s \ G) = localRank b s := by
  rw [projDim,← h.image]
  exact block_dim b h.sub

theorem FullBlock.ker_dim (h : FullBlock b P s G) :
    finrank F (evaluate b (s \ G)).ker = projDim b P G + finrank F (evaluate b s).ker := by
  have := h.dim
  have := localRank_add8 b (s \ G)
  have := localRank_add8 b s
  omega

theorem FullBlock.lift_nonzero (h : FullBlock b P s G) (hd : 0 < projDim b P G) :
    ∃ v ∈ (evaluate b (s \ G)).ker, ∃ i ∈ G, b i v ≠ 0 := by
  obtain ⟨i,hi,h₀⟩ := projDim_pos.mp hd
  obtain ⟨v,hv,h₁⟩ := mem_used.mp h₀
  obtain ⟨u,hu,he⟩ := h.lift hv
  exact ⟨u,hu,i,hi,by rwa [he i hi]⟩

def Tight (a b c : Factors F) (W : Space F) : Prop :=
  localRank b (used a W) + localRank c (used a W) = (used a W).card + 4

theorem Law.group_balance [Infinite F] (h : Law a b c) (hw : Pencil W)
    (ht : Tight a b c W) (hg : G ∈ groups a W) :
    FullBlock b (fanN W) (used a W) G ∧ FullBlock c (fanP W) (used a W) G ∧
      projDim b (fanN W) G + projDim c (fanP W) G = G.card := by
  have hsub := groups_sub hg
  obtain ⟨hb,hc⟩ := h.group_fans hw hg
  have hB : blockImage b (used a W) G ≤ (fanN W).map (evaluate b G) := Submodule.map_mono hb
  have hC : blockImage c (used a W) G ≤ (fanP W).map (evaluate c G) := Submodule.map_mono hc
  have hbb : finrank F (blockImage b (used a W) G) ≤ projDim b (fanN W) G := Submodule.finrank_mono hB
  have hcc : finrank F (blockImage c (used a W) G) ≤ projDim c (fanP W) G := Submodule.finrank_mono hC
  obtain ⟨x,_,hx,he⟩ := hw.group_root hg
  have hs := (h.null_ranks hx.1 hx.2).2.2
  rw [he] at hs
  have := block_dim b hsub
  have := block_dim c hsub
  have := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨_,_⟩ := h.group_bound hw hg
  unfold Tight at ht
  refine ⟨⟨hsub,hb,Submodule.eq_of_le_of_finrank_le hB ?_⟩,
    ⟨hsub,hc,Submodule.eq_of_le_of_finrank_le hC ?_⟩,?_⟩
  · change projDim b (fanN W) G ≤ _
    omega
  · change projDim c (fanP W) G ≤ _
    omega
  · omega

theorem Law.group_orthogonal [Infinite F] (h : Law a b c) (hw : Pencil W)
    (ht : Tight a b c W) (hg : G ∈ groups a W) (hx : x ∈ W)
    (hy : y ∈ fanN W) (hz : z ∈ fanP W) :
    weighted (weights a x G) (evaluate b G y) (evaluate c G z) = 0 := by
  obtain ⟨v,hv,he⟩ := (h.group_balance hw ht hg).1.lift hy
  have he' : evaluate b G v = evaluate b G y := funext fun i => he i i.property
  rw [← he']
  exact h.ortho_group hw hx ((h.group_fans hw hg).1 hv) hz (Or.inl hv)

theorem Law.group_one [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hm : Floor a b c 7) (hw : Pencil W) (ht : Tight a b c W) (hg : G ∈ groups a W) :
    (localRank b (used a W) = 7 → projDim b (fanN W) G ≤ 1) ∧
    (localRank c (used a W) = 7 → projDim c (fanP W) G ≤ 1) := by
  obtain ⟨x,_,hx,he⟩ := hw.group_root hg
  obtain ⟨hb,hc,_⟩ := h.group_balance hw ht hg
  have h₁ := h.seven_ranks h2 hm hx
  rw [he] at h₁
  have := hb.dim
  have := hc.dim
  omega

theorem Law.double_balance [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hm : Floor a b c 7) (hw : Pencil W) (hn : (used a W).card = 10)
    (hg : G ∈ groups a W) (hd : G.card = 2) :
    projDim b (fanN W) G = 1 ∧ projDim c (fanP W) G = 1 := by
  obtain ⟨hb,hc⟩ := h.ten_ranks h2 hm hw hn
  have ht : Tight a b c W := by unfold Tight; omega
  obtain ⟨h₁,h₂⟩ := h.group_one h2 hm hw ht hg
  have := (h.group_balance hw ht hg).2.2
  omega

theorem Law.tight_ten [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hm : Floor a b c 7) (hw : Pencil W) (hn : (used a W).card = 10) : Tight a b c W := by
  have := h.ten_ranks h2 hm hw hn
  unfold Tight
  omega

end
end OctonionRank.RankTwenty

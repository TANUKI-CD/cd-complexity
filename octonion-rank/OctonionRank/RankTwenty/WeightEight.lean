module

public import OctonionRank.RankTwenty.Opposite

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem Side.ker_line (h : Side b a Y P) (hx : x ∈ (evaluate a (used b Y)).ker) (hn : x ≠ 0) :
    (evaluate a (used b Y)).ker = Submodule.span F {x} :=
  line_eq_of_one hx hn (by have := localRank_add8 a (used b Y); have := h.rank; omega)

theorem seven_if (ha : 7 ≤ localRank a s) (hs : s ⊆ I) (hx : x ∈ (evaluate a I).ker)
    (hn : x ≠ 0) : localRank a s = 7 := by
  have := dim_pos_mem (ker_mono a hs hx) hn
  have := localRank_add8 a s
  omega

theorem separate_of_pencil (hp : Pencil P) (hx : x ∈ P) (hn : x ≠ 0) (hxw : x ∈ W)
    (hneq : ¬P ≤ W) (hs : x ∈ (evaluate a s).ker) (hu : u ∈ P) (hw : u ∈ W) :
    u ∈ (evaluate a s).ker := by
  have hmem : u ∈ P ⊓ W := ⟨hu,hw⟩
  rw [hp.inf_line hx hn hxw hneq] at hmem
  exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hs) hmem

variable [Infinite F]

theorem Law.tight_near (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hw : Pencil W) (he : used a W ⊆ I) (hi : I.card = 11)
    (hr : localRank b (used a W) + localRank c (used a W) = 15 ∨ used a W ≠ I) :
    Tight a b c W := by
  have := h.pencil_ten h2 hm W hw.sing hw.dim
  by_cases hs : used a W = I
  · unfold Tight
    rw [hr.resolve_right (not_not.mpr hs),hs,hi]
  have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨he,hs⟩)
  exact h.tight_ten h2 hm hw (by omega)

theorem Law.cross_at (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hx : Point x) (hxi : x ∈ (evaluate a I).ker) (hi : I.card = 11)
    (hy : Pencil Y) (hz : Pencil Z) (hxY : x ∈ commonP Y) (hxZ : x ∈ commonN Z)
    (hY : used b Y ⊆ I) (hZ : used c Z ⊆ I)
    (hn : ¬commonN Z ≤ fanP Y) (hrb : localRank b I = 8) (hrc : localRank c I = 8) :
    Cross a b c Y Z (fanP Y) (fanN Z) I ∧ Cross a c b Z Y (fanN Z) (fanP Y) I := by
  have hn' : ¬commonP Y ≤ fanN Z := fun he => hn (perp_flip he)
  have hyi := h.rot.pencil_ten h2 hm.rot _ hy.sing hy.dim
  have hzi := h.rot.rot.pencil_ten h2 hm.rot.rot _ hz.sing hz.dim
  have hry := seven_if (h.rot.pencil_seven h2 hm.rot hy hyi).2 hY hxi hx.1
  have hrz := seven_if (h.rot.rot.pencil_seven h2 hm.rot.rot hz hzi).1 hZ hxi hx.1
  have hty := h.rot.tight_near h2 hm.rot hy hY hi (or_iff_not_imp_right.mpr (by
    intro hn
    rw [hry,not_not.mp hn,hrc]))
  have htz := h.rot.rot.tight_near h2 hm.rot.rot hz hZ hi (or_iff_not_imp_right.mpr (by
    intro hn
    rw [hrz,not_not.mp hn,hrb]))
  have hby := h.rot.sideP h2 hm.rot hy hty hry
  have hcz := h.rot.rot.sideN h2 hm.rot.rot hz htz hrz
  have hky := ker_mono a hY hxi
  have hkz := ker_mono a hZ hxi
  obtain ⟨hzf,hyf⟩ := opposite_fans hy hz hx hxY hxZ
  constructor
  · refine ⟨hby,hz,h.pencil_ten h2 hm,h.rot.seven_eight h2 hm.rot,hyi,hi,hY,hZ,
      fun he => hn' (hy.in_fanP.trans he),?_,?_,?_,?_,?_⟩
    · rw [hby.ker_line hky hx.1]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (hz.in_fanN hxZ)
    · intro u z hzz hnz hd
      exact next_le_fan hzz hnz (mem_next.mpr (h.rot.rot.disjoint hd.symm))
    · intro u hu hd
      apply separate_of_pencil hz.next hxZ hx.1 (hy.in_fanP hxY) hn hky _ hu
      exact mem_N.mpr fun z hzz => h.rot.rot.disjoint (hd.symm.mono_left (supp_subset hzz))
    · intro G hg
      obtain ⟨y,hyy,_,he⟩ := h.rot.generic hy.ne
      refine ⟨weights b y G,fun i => mem_supp.mp (he.ge (groups_sub hg i.property)),?_⟩
      intro u hu z hzz
      rw [weighted_symm]
      exact h.rot.group_orthogonal hy hty hg hyy (hzf hzz) hu
    · intro G hg hd
      have := (h.rot.group_balance hy hty (mem_live.mp hg).1).2.2
      have := hby.one hg
      have := projDim_mono c hzf G
      omega
  · refine ⟨hcz,hy,h.pencil_ten h2 hm,h.rot.rot.seven_eight h2 hm.rot.rot,hzi,hi,hZ,hY,
      fun he => hn (hz.in_fanN.trans he),?_,?_,?_,?_,?_⟩
    · rw [hcz.ker_line hkz hx.1]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (hy.in_fanP hxY)
    · intro u y hyy hny hd
      exact prev_le_fan hyy hny (mem_prev.mpr (h.disjoint hd))
    · intro u hu hd
      apply separate_of_pencil hy.prev hxY hx.1 (hz.in_fanN hxZ) hn' hkz _ hu
      exact mem_P.mpr fun y hyy => h.disjoint (hd.mono_right (supp_subset hyy))
    · intro G hg
      obtain ⟨z,hzz,_,he⟩ := h.rot.rot.generic hz.ne
      refine ⟨weights c z G,fun i => mem_supp.mp (he.ge (groups_sub hg i.property)),?_⟩
      intro u hu y hyy
      exact h.rot.rot.group_orthogonal hz htz hg hzz hu (hyf hyy)
    · intro G hg hd
      have := (h.rot.rot.group_balance hz htz (mem_live.mp hg).1).2.2
      have := hcz.one hg
      have := projDim_mono b hyf G
      omega

theorem Law.weight_eight (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hx : Point x) (he : supp a x = D) (hd : D.card = 8)
    (hyy : y ∈ (evaluate b D).ker) (hy' : y ≠ 0) (hzz : z ∈ (evaluate c D).ker)
    (h0 : zorn y z = 0) (hd₁ : y ∉ commonP (evaluate c D).ker)
    (hd₂ : z ∉ commonN (evaluate b D).ker) :
    localRank b Dᶜ < 8 ∨ localRank c Dᶜ < 8 := by
  by_contra! hg
  obtain ⟨hy,hz⟩ := h.eight_pencils h2 hm hx he hd
  have hxY : x ∈ commonP (evaluate b D).ker := by
    rw [← he]
    exact mem_P.mpr fun _ hv => h.kerB hv
  have hxZ : x ∈ commonN (evaluate c D).ker := by
    rw [← he]
    exact mem_N.mpr fun _ hv => h.kerC hv
  have hn := not_orthogonal hy hz hxY hxZ hx.1 hyy hy' hzz h0 hd₁ hd₂
  have hi : Dᶜ.card = 11 := by have := card19 D; omega
  obtain ⟨h₁,h₂⟩ := h.cross_at h2 hm hx (ker_of_subset he.le) hi hy hz hxY hxZ
    (used_ker_subset le_rfl) (used_ker_subset le_rfl) hn
    (le_antisymm (localRank_le8 _ _) hg.1) (le_antisymm (localRank_le8 _ _) hg.2)
  exact h₁.impossible h₂

end
end OctonionRank.RankTwenty

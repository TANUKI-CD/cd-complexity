module

public import OctonionRank.RankTwenty.Fourteen

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- Any two independent shortenings in the opposing modes have
disjoint supports. This is the basic constraint for low-rank matches. -/
theorem disjoint_short (a c : Factors F) (W Z : Space F) (hs : used a W = s) (G : LabelSet) :
    Disjoint (used a (W ⊓ (evaluate a G).ker)) (used c (shortened c Z s G)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hm := Finset.mem_sdiff.mp (used_inf_ker a G W hi)
  exact hm.2 (used_shortened c Z s G (Finset.mem_inter.mpr ⟨hj,hs.le hm.1⟩))

theorem disjoint_card (hs : s ⊆ I) (hg : G ⊆ I) (hd : Disjoint s G) :
    s.card + G.card ≤ I.card := by
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset hs hg)

theorem short_union (hs : used a W = s) (hw : s ⊆ I) (hz : used c Z ⊆ I) (G : LabelSet) :
    (used a (W ⊓ (evaluate a G).ker)).card + (used c (shortened c Z s G)).card ≤ I.card :=
  disjoint_card ((used_mono inf_le_left).trans (hs.le.trans hw))
    ((used_mono (short_le _ _ _ _)).trans hz) (disjoint_short a c W Z hs G)

theorem Lower.mono {n : ℕ} (h : Lower a n) (hw : Singular W) (hd : 0 < finrank F W) :
    n ≤ (used a W).card := by
  obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim hd
  exact (h _ ⟨hn,hw _ hv⟩).trans (Finset.card_le_card (supp_subset hv))

/-- A weight-six pair of three-spaces in thirteen labels. -/
structure ShortPair (a c : Factors F) (W Z : Space F) (I s : LabelSet) : Prop where
  left : Singular W
  right : Singular Z
  dimW : finrank F W = 3
  dimZ : finrank F Z = 3
  active : used a W = s
  sub : s ⊆ I
  other : used c Z ⊆ I
  card : I.card = 13
  lowA : Lower a 6
  lowC : Lower c 6
  twoA : Capacity a 2 8
  twoC : Capacity c 2 8

namespace ShortPair
variable (p : ShortPair a c W Z I s)
include p

theorem line (hr : projDim a W G ≤ 2) :
    finrank F (shortened c Z s G) ≤ 1 := by
  have hh := projDim_add a W G
  rw [p.dimW] at hh
  have ha := p.lowA.mono (p.left.restrict
    (show W ⊓ (evaluate a G).ker ≤ W from inf_le_left)) (by omega)
  by_contra! hn
  have hc := p.twoC.mono (p.right.restrict (short_le c Z s G)) hn
  have := short_union p.active p.sub p.other G
  have := p.card
  omega

theorem group (hr : projDim a W G ≤ 1) : shortened c Z s G = ⊥ := by
  have hh := projDim_add a W G
  rw [p.dimW] at hh
  have ha := p.twoA.mono (p.left.restrict
    (show W ⊓ (evaluate a G).ker ≤ W from inf_le_left)) (by omega)
  apply Submodule.finrank_eq_zero.mp
  by_contra! hn
  have hc := p.lowC.mono (p.right.restrict (short_le c Z s G)) (Nat.pos_of_ne_zero hn)
  have := short_union p.active p.sub p.other G
  have := p.card
  omega

theorem injective : Z ⊓ (evaluate c s).ker = ⊥ := by
  have hh := p.group (G := ∅) ((projDim_zero.mpr (by simp)).le.trans (by decide))
  rwa [shortened, show s \ ∅ = s by ext; simp] at hh

theorem dim : projDim c Z s = 3 := by
  have := projDim_add c Z s
  rwa [p.injective,finrank_bot,add_zero,p.dimZ] at this

theorem full {d : s → F} (hd : d ∈ multiplierSpace a c W Z s) (hn : d ≠ 0) :
    projDim a W (lanes s d) = 3 := by
  have hh := (match_short_rank hd).trans (projDim_le_dim _ _ _)
  have hl := projDim_le_dim a W (lanes s d)
  rw [p.dimW] at hl
  by_contra! hne
  have ht := hh.trans (p.line (by omega))
  have hb := p.group ht
  rw [hb,finrank_bot] at hh
  have := projDim_pos_of_active ((lanes_sub s d).trans p.active.ge) (lanes_nonempty hn)
  omega

theorem one : matchDim a c W Z s ≤ 1 := by
  by_contra! hn
  have h : 2 ≤ matchDim a c W Z (used a W) := by rw [p.active]; exact hn
  obtain ⟨q⟩ := pick_on h
  rw [p.active] at q
  have hh := q.first_dim 0
  change projDim a _ _ + 2 ≤ projDim c _ _ + 1 at hh
  rw [p.dim,p.full (q.mem 0) (q.d_ne 0)] at hh
  omega

theorem one_of (hle : Z ≤ P) (hd : projDim c P s = 3) :
    matchDim a c W P s ≤ 1 := by
  have he := Submodule.eq_of_le_of_finrank_le (Submodule.map_mono hle (f := evaluate c s))
    (hd.le.trans p.dim.ge)
  unfold matchDim multiplierSpace
  rw [← he]
  exact p.one

theorem short_to (hle : Z ≤ P) (hd : finrank F P = 4) (G : LabelSet) :
    finrank F (shortened c P s G) ≤ finrank F (shortened c Z s G) + 1 := by
  have hh := dim_inf_in hle (short_le c P s G)
  rw [p.dimZ,hd,shortened,← inf_assoc,inf_eq_left.mpr hle] at hh
  unfold shortened
  omega

end ShortPair

end
end OctonionRank.RankTwenty

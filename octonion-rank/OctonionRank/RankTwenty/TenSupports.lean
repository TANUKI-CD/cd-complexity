module

public import OctonionRank.RankTwenty.TenLines

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


structure OnTen (a : Factors F) (P : Space F) (I : LabelSet) (x : Vec 8 F) : Prop where
  large : 8 ≤ (supp a x).card
  sub : supp a x ⊆ I
  mem : x ∈ P
  line : (evaluate a Iᶜ).ker = Submodule.span F {x}

theorem on_ten_of_one (h : Lower a 8) (hk : Singular (evaluate a Iᶜ).ker)
    (hl : (evaluate a Iᶜ).ker ≤ P) (hr : localRank a Iᶜ ≤ 7)
    (hno : ∀ W, Pencil W → used a W ⊆ I → W ≤ P → False) :
    ∃ x, OnTen a P I x := by
  have hh := localRank_add8 a Iᶜ
  have hd : finrank F (evaluate a Iᶜ).ker = 1 := by
    by_contra hn
    obtain ⟨W,hw,he⟩ := choose_space (d := 2) (evaluate a Iᶜ).ker (by omega)
    exact hno W ⟨hk.restrict hw,he⟩ ((used_mono hw).trans (ker_on_compl a I)) (hw.trans hl)
  obtain ⟨x,hx,hn⟩ := exists_nonzero_of_dim (W := (evaluate a Iᶜ).ker) (by omega)
  exact ⟨x,h _ ⟨hn,hk _ hx⟩,(supp_subset hx).trans (ker_on_compl a I),hl hx,
    line_eq_of_one hx hn hd⟩

theorem OnTen.full (h : OnTen a P I x) {i : Labels} (hi : i ∈ supp a x)
    (hd : D ⊆ I) (hn : i ∉ D) : localRank a Dᶜ = 8 := by
  have hh : (evaluate a Dᶜ).ker = ⊥ := by
    apply bot_unique
    intro v hv
    have hle := ker_mono a (Finset.compl_subset_compl.mpr hd) hv
    rw [h.line] at hle
    change v = 0
    by_contra hv'
    exact hn (ker_on_compl a D (supp_subset hv ((supp_span_eq a hv' hle).ge hi)))
  have := localRank_add8 a Dᶜ
  rwa [hh,finrank_bot,add_zero] at this

theorem OnTen.six {Q : Space F} (h : OnTen a P I x) (h' : OnTen b Q I y) (hi : I.card = 10) :
    6 ≤ (supp a x ∩ supp b y).card := by
  have := h.large
  have := h'.large
  have := Finset.card_le_card (Finset.union_subset h.sub h'.sub)
  have := Finset.card_union_add_card_inter (supp a x) (supp b y)
  omega

theorem Law.on_ten [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hw : Pencil W) (hi : (used a W).card = 10)
    (hb : Side a b W (fanN W)) (hc : Side a c W (fanP W))
    (hy : y ∈ (evaluate b (used a W)).ker) (hyp : Point y)
    (hz : z ∈ (evaluate c (used a W)).ker) (hzp : Point z) :
    (∃ u, OnTen b (fanN W) (used a W) u) ∧ (∃ v, OnTen c (fanP W) (used a W) v) := by
  have := card19 (used a W)
  constructor
  · have hk := h.complN hz
    have hle := hk.trans (hw.fanN_of_prev (h.commonP_ker W hz) hzp.1)
    refine on_ten_of_one (h.rot.seven_eight h2 hm.rot) ((prev_singular hzp.1).restrict hk)
      hle ?_ (fun _ hp => h.not_shared_N hw hb hc hp)
    have := (h.rot.rot.seven_ranks h2 hm.rot.rot hzp).1
    have := (h.rot.rot.null_ranks hzp.1 hzp.2).2.2
    have := localRank_step b (supp_ker_subset hz)
    omega
  · have hk := h.complP hy
    have hle := hk.trans (hw.fanP_of_next (h.commonN_ker W hy) hyp.1)
    refine on_ten_of_one (h.rot.rot.seven_eight h2 hm.rot.rot) ((next_singular hyp.1).restrict hk)
      hle ?_ (fun _ hp => h.not_shared_P hw hb hc hp)
    have := (h.rot.seven_ranks h2 hm.rot hyp).2
    have := (h.rot.null_ranks hyp.1 hyp.2).2.2
    have := localRank_step c (supp_ker_subset hy)
    omega

end
end OctonionRank.RankTwenty

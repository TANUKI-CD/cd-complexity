module

public import OctonionRank.RankTwenty.PivotShort

@[expose] public section

/-! Global capacities and ranks of punctured evaluations. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {s t : Finset Labels}
  {P W : Space F} {x : Vec 8 F} {d n : ℕ}

def Capacity (a : Factors F) (d n : ℕ) : Prop :=
  ∀ W : Space F, Singular W → finrank F W = d → n ≤ (used a W).card

theorem Capacity.mono (h : Capacity a d n) (hp : Singular P) (hd : d ≤ finrank F P) :
    n ≤ (used a P).card := by
  obtain ⟨W,hw,hwd⟩ := choose_space P hd
  exact (h _ (hp.restrict hw) hwd).trans (Finset.card_le_card (used_mono hw))

theorem Capacity.rank (h : Capacity a d n) (hs : Singular (evaluate a s).ker)
    (hc : 19 < s.card + n) : 8 < localRank a s + d := by
  have hh := localRank_add8 a s
  by_contra! hle
  have hw := h.mono hs (by omega)
  have hu := used_ker_bound a s
  change _ ≤ Fintype.card (Fin 19) at hu
  rw [Fintype.card_fin] at hu
  omega

theorem Capacity.next (h : Capacity a d n) (hn : 0 < n) : Capacity a (d+1) (n+1) := by
  intro W hw hd
  have hh := h.mono hw (by omega)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (used a W).card)
  obtain ⟨U,hu,hdu,hz⟩ := cut_space W hd.ge (a i)
  have hl := h U (hw.restrict hu) hdu
  have hle : used a U ⊆ (used a W).erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_,used_mono hu hj⟩
    intro he
    subst j
    exact notMem_used.mpr hz hj
  have he := Finset.card_le_card hle
  rw [Finset.card_erase_of_mem hi] at he
  omega

theorem Capacity.short (h : Capacity a d n) (hp : Singular P) (G : Finset Labels)
    (hd : d ≤ finrank F (shortened a P s G)) : n + s.card ≤ G.card + 19 := by
  have hh := h.mono (hp.restrict (short_le _ _ _ _)) hd
  have hc := short_card a P s G
  change _ ≤ G.card + Fintype.card (Fin 19) at hc
  rw [Fintype.card_fin] at hc
  omega

theorem Law.cap2 [Infinite F] (h : Law a b c) : Capacity a 2 8 :=
  fun _ _ hd => h.weight_two hd.ge

theorem Law.cap3 [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) : Capacity a 3 11 :=
  fun _ hw hd => h.weight_three h2 hw hd

theorem Law.cap4 [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) : Capacity a 4 13 :=
  fun _ hw hd => h.weight_four h2 hw hd

theorem Law.opp_ranks (h : Law a b c) (hx : x ≠ 0) (hb : Capacity b d n) (hc : Capacity c d n)
    (hw : 19 < (supp a x).card + n) :
    8 < localRank b (supp a x) + d ∧ 8 < localRank c (supp a x) + d :=
  ⟨hb.rank (h.singularB hx) hw,hc.rank (h.singularC hx) hw⟩

theorem Law.null_five [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (hx : x ≠ 0)
    (hw : 7 ≤ (supp a x).card) :
    5 ≤ localRank b (supp a x) ∧ 5 ≤ localRank c (supp a x) := by
  have := h.opp_ranks hx (h.rot.cap4 h2) (h.rot.rot.cap4 h2) (by omega)
  omega

theorem Law.null_extended [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (hx : Point x)
    (hw : 7 ≤ (supp a x).card) (hs : supp a x ⊆ s) :
    localRank b s + 1 ≤ s.card ∧ localRank c s + 1 ≤ s.card := by
  have := (h.null_ranks hx.1 hx.2).2.2
  have := h.null_five h2 hx.1 hw
  have := localRank_step b hs
  have := localRank_step c hs
  omega

theorem Law.short_kerB [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (ha : Lower a 7) (hx : Point x) (hs : x ∈ (evaluate a s).ker) :
    (evaluate b sᶜ).ker ≤ nextKernel x ∧
    s.card ≤ finrank F (evaluate b sᶜ).ker + 10 := by
  have hsub := supp_ker_subset hs
  refine ⟨fun _ hy => h.kerB (ker_mono b hsub hy),?_⟩
  have hh := (h.null_extended h2 hx (ha _ hx) hsub).1
  rw [Finset.card_compl] at hh
  have hh' : Fintype.card Labels = 19 := Fintype.card_fin _
  have := localRank_add8 b sᶜ
  have := Finset.card_le_univ s
  omega

theorem Law.short_kerC [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (ha : Lower a 7) (hx : Point x) (hs : x ∈ (evaluate a s).ker) :
    (evaluate c sᶜ).ker ≤ prevKernel x ∧
    s.card ≤ finrank F (evaluate c sᶜ).ker + 10 := by
  have hsub := supp_ker_subset hs
  refine ⟨fun _ hz => h.kerC (ker_mono c hsub hz),?_⟩
  have hh := (h.null_extended h2 hx (ha _ hx) hsub).2
  rw [Finset.card_compl] at hh
  have hh' : Fintype.card Labels = 19 := Fintype.card_fin _
  have := localRank_add8 c sᶜ
  have := Finset.card_le_univ s
  omega

theorem Lower.short_intersection (h : Lower a n) (hp : Singular P)
    (hk : (evaluate a sᶜ).ker ≤ P) (G : Finset Labels)
    (hr : finrank F P < finrank F (shortened a P s G) + finrank F (evaluate a sᶜ).ker) :
    n ≤ G.card := by
  have := dim_inf_in (short_le a P s G) hk
  obtain ⟨v,hv,hv'⟩ := exists_nonzero_of_dim
    (W := shortened a P s G ⊓ (evaluate a sᶜ).ker) (by omega)
  exact (h v ⟨hv',hp v hv.1.1⟩).trans (Finset.card_le_card (short_support hv.1 hv.2))

theorem Lower.rank_on_many (h : Lower a n) (hs : Singular (evaluate a s).ker)
    (hc : 19 < s.card + n) : localRank a s = 8 := by
  have hh := localRank_add8 a s
  by_contra hn
  obtain ⟨v,hv,hv'⟩ := exists_nonzero_of_dim (W := (evaluate a s).ker) (by omega)
  have hu := supp_ker_bound hv
  change _ ≤ Fintype.card (Fin 19) at hu
  rw [Fintype.card_fin] at hu
  have := h v ⟨hv',hs v hv⟩
  omega

end
end OctonionRank.RankTwenty

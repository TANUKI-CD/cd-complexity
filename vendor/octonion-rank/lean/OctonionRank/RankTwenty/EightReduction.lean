module

public import OctonionRank.RankTwenty.Triangle

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem card19 (s : LabelSet) : sᶜ.card + s.card = 19 := by
  rw [Finset.card_compl, show Fintype.card Labels = 19 from Fintype.card_fin _]
  have hh := Finset.card_le_univ s
  rw [show Fintype.card Labels = 19 from Fintype.card_fin _] at hh
  omega

theorem ker_of_subset (hx : supp a x ⊆ s) : x ∈ (evaluate a sᶜ).ker :=
  supp_disjoint.mp (Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp hj (hx hi))

theorem ker_on_compl (a : Factors F) (s : LabelSet) : used a (evaluate a sᶜ).ker ⊆ s := by
  simpa using used_ker_subset (le_refl (evaluate a sᶜ).ker)

theorem Capacity.fill {n : ℕ} (h : Capacity a 2 n) (hp : Pencil (evaluate a s).ker)
    (hs : s.card + n = 19) : used a (evaluate a s).ker = sᶜ := by
  apply Finset.eq_of_subset_of_card_le (used_ker_subset le_rfl)
  have := h _ hp.sing hp.dim
  have := card19 s
  omega

theorem Lower.obtain_on_compl {n : ℕ} (h : Lower a n) (hs : s.card = n)
    (hker : Singular (evaluate a sᶜ).ker) (hr : localRank a sᶜ ≤ 7) :
    ∃ x, Point x ∧ supp a x = s := by
  have := localRank_add8 a sᶜ
  obtain ⟨x,hx,hn⟩ := exists_nonzero_of_dim (W := (evaluate a sᶜ).ker) (by omega)
  have hp : Point x := ⟨hn,hker _ hx⟩
  exact ⟨x,hp,(h.exact_compl hp hx (by have := card19 s; omega)).trans (compl_compl _)⟩

theorem Law.shared_product (h : Law a b c) (hw : Pencil (evaluate a s).ker)
    (hy : supp b y ⊆ s) (hz : supp c z ⊆ s) : zorn y z = 0 :=
  hw.incident (h.commonN_ker _ (ker_mono b (used_ker_subset le_rfl) (ker_of_subset hy)))
    (h.commonP_ker _ (ker_mono c (used_ker_subset le_rfl) (ker_of_subset hz)))

variable [Infinite F]

theorem Law.eight_pencils (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hx : Point x) (hs : supp a x = D) (hd : D.card = 8) :
    Pencil (evaluate b D).ker ∧ Pencil (evaluate c D).ker := by
  subst D
  have := h.eight_ranks h2 hm hx hd
  have := localRank_add8 b (supp a x)
  have := localRank_add8 c (supp a x)
  exact ⟨⟨h.singularB hx.1,by omega⟩,⟨h.singularC hx.1,by omega⟩⟩

theorem Law.eleven_low (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hb : Capacity b 2 11) (hc : Capacity c 2 11)
    (hw : Pencil W) (hn : (used a W).card = 11) :
    localRank b (used a W) = 7 ∧ localRank c (used a W) = 7 := by
  have := h.pencil_seven h2 hm hw (by omega)
  have := h.generic_ranks hw.sing hw.ne
  by_contra hf
  have ht : Tight a b c W := by unfold Tight; omega
  by_cases hr : localRank b (used a W) = 7
  · have := (h.sideN h2 hm hw ht hr).size_all hb
    omega
  have := (h.sideP h2 hm hw ht (by omega)).size_all hc
  omega

/-- After excluding ten-label pencils, a weight-eight input forces a
shared eight-label support and hence the skew-symmetry contradiction. -/
theorem Law.no_eight_of_eleven (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (ha : Capacity a 2 11) (hb : Capacity b 2 11) (hc : Capacity c 2 11)
    (hx : Point x) (hs : supp a x = D) (hd : D.card = 8) : False := by
  obtain ⟨hY,hZ⟩ := h.eight_pencils h2 hm hx hs hd
  have hI : Dᶜ.card = 11 := by have := card19 D; omega
  have hB := hb.fill hY (by omega)
  have hC := hc.fill hZ (by omega)
  have hrc := (h.rot.eleven_low h2 hm.rot hc ha hY (by rw [hB,hI])).1
  have hrb := (h.rot.rot.eleven_low h2 hm.rot.rot ha hb hZ (by rw [hC,hI])).2
  have hkp := h.rot.rot.commonP_ker (evaluate c D).ker
  have hkn := h.rot.commonN_ker (evaluate b D).ker
  rw [hB] at hrc hkn
  rw [hC] at hrb hkp
  obtain ⟨y,hy,he⟩ := (h.rot.seven_eight h2 hm.rot).obtain_on_compl hd
    (hZ.prev.sing.restrict hkp) hrb.le
  obtain ⟨z,hz,hf⟩ := (h.rot.rot.seven_eight h2 hm.rot.rot).obtain_on_compl hd
    (hY.next.sing.restrict hkn) hrc.le
  have hX := (h.rot.eight_pencils h2 hm.rot hy he hd).2
  exact h.no_triangle h2 hm hx hy hz (h.rot.rot.shared_product hZ hs.le he.le)
    (h.shared_product hX he.le hf.le) (h.rot.shared_product hY hf.le hs.le) hs he hf hd

theorem Law.ten_of_eleven (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (ha : Capacity a 2 11) (hb : Capacity b 2 11) (hc : Capacity c 2 11) :
    Lower a 10 := by
  intro x hx
  have := h.seven_eight h2 hm _ hx
  by_cases he : (supp a x).card = 8
  · exact False.elim (h.no_eight_of_eleven h2 hm ha hb hc hx rfl he)
  have := h.opp_ranks hx.1 hb hc (by omega)
  have := (h.null_ranks hx.1 hx.2).2.2
  omega

end
end OctonionRank.RankTwenty

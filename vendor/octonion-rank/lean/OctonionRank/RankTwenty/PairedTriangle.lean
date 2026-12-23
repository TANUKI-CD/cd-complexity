module

public import OctonionRank.RankTwenty.FreeTrace

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem card_pair_le {i j : Labels} (hi : i ∈ G) (hj : j ∈ G)
    (hne : i ≠ j) : 2 ≤ G.card := by
  have hh : ({i,j} : LabelSet) ⊆ G := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  simpa [hne] using Finset.card_le_card hh

theorem union_three_lower (hg : G.card = 4) (hh : H.card = 4) (hd : D.card = 4)
    (h₁ : (G ∩ H).card ≤ 1) (h₂ : (G ∩ D).card ≤ 1) (h₃ : (H ∩ D).card ≤ 1) :
    9 ≤ (G ∪ H ∪ D).card := by
  have := Finset.card_union_add_card_inter G H
  have ht := Finset.card_union_add_card_inter (G ∪ H) D
  rw [show (G ∪ H) ∩ D = G ∩ D ∪ H ∩ D by ext; simp; tauto] at ht
  have := Finset.card_union_le (G ∩ D) (H ∩ D)
  omega

namespace Four
variable (h : Four a b c x I)
include h

variable [IsAlgClosed F]


theorem paired_inter (e : Paired a c x I G) (f : Paired a c x I H)
    (hne : G ≠ H) : (G ∩ H).card ≤ 1 := by
  by_contra! hh
  exact hne (h.paired_unique e f hh)

theorem paired_triangle (e : Paired a c x I G) (f : Paired a c x I H)
    (g : Paired a c x I D) (h₁ : G ≠ H) (h₂ : G ≠ D) (h₃ : H ≠ D)
    (h₄ : (G ∩ H).Nonempty) (h₅ : (G ∩ D).Nonempty) :
    Disjoint H D := by
  have hl := union_three_lower e.card f.card g.card (h.paired_inter e f h₁)
    (h.paired_inter e g h₂) (h.paired_inter f g h₃)
  have hcommon (i) (hi : i ∈ G) (hj : i ∈ H) (hk : i ∈ D) : False := by
    obtain ⟨u,m⟩ := h.mark (e.sub hi)
    have hu : G ∪ H ∪ D ⊆ flat c I u := Finset.union_subset
      (Finset.union_subset (flat_eval e.sub (e.on_mark m hi)) (flat_eval f.sub (f.on_mark m hj)))
      (flat_eval g.sub (g.on_mark m hk))
    have := h.C_seven m.mem m.ne
    have := hl.trans (Finset.card_le_card hu)
    have := Finset.card_sdiff_add_card_eq_card (h.C_supp m.mem)
    have := h.card
    unfold flat at *
    omega
  obtain ⟨i,hi⟩ := h₄
  obtain ⟨j,hj⟩ := h₅
  obtain ⟨hig,hih⟩ := Finset.mem_inter.mp hi
  obtain ⟨hjg,hjd⟩ := Finset.mem_inter.mp hj
  apply Finset.disjoint_left.mpr
  intro k hkh hkd
  have hij : i ≠ j := fun he => hcommon i hig hih (he.symm ▸ hjd)
  have hik : i ≠ k := fun he => hcommon i hig hih (he.symm ▸ hkd)
  have hjk : j ≠ k := fun he => hcommon j hjg (he.symm ▸ hkh) hjd
  let T : LabelSet := {i,j,k}
  have hc : T.card = 3 := by simp [T,hij,hik,hjk]
  have := (projDim_le_card a (prevKernel x) T).trans hc.le
  have := projDim_add a (prevKernel x) T
  have := prev_dim h.base
  obtain ⟨w,hw,hn⟩ := exists_nonzero_of_dim
    (W := prevKernel x ⊓ (evaluate a T).ker) (by omega)
  have ht : T ⊆ flat a I w := flat_eval (Finset.insert_subset (e.sub hig)
    (Finset.insert_subset (e.sub hjg) (Finset.singleton_subset_iff.mpr (g.sub hkd)))) hw.2
  have hi' : i ∈ flat a I w := ht (by simp [T])
  have hj' : j ∈ flat a I w := ht (by simp [T])
  have hk' : k ∈ flat a I w := ht (by simp [T])
  have he := h.paired_close e hw.1 (card_pair_le (Finset.mem_inter.mpr ⟨hig,hi'⟩)
    (Finset.mem_inter.mpr ⟨hjg,hj'⟩) hij)
  have hf := h.paired_close f hw.1 (card_pair_le (Finset.mem_inter.mpr ⟨hih,hi'⟩)
    (Finset.mem_inter.mpr ⟨hkh,hk'⟩) hik)
  have hg := h.paired_close g hw.1 (card_pair_le (Finset.mem_inter.mpr ⟨hjd,hj'⟩)
    (Finset.mem_inter.mpr ⟨hkd,hk'⟩) hjk)
  have hh := hl.trans (Finset.card_le_card (Finset.union_subset (Finset.union_subset he hf) hg))
  unfold flat at hh
  have := Finset.card_sdiff_add_card_eq_card (h.A_supp hw.1)
  have := h.A_seven hw.1 hn
  have := h.card
  omega

end Four

end
end OctonionRank.RankTwenty

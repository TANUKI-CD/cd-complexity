module

public import OctonionRank.RankTwenty.FourSetup

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem short_cover (h : projDim b P s ≤ projDim b (shortened b P s G) s) :
    used b P ∩ s ⊆ G := by
  have he := Submodule.eq_of_le_of_finrank_le
    (Submodule.map_mono (f := evaluate b s) (short_le b P s G)) h
  intro i hi
  obtain ⟨hi,hs⟩ := Finset.mem_inter.mp hi
  obtain ⟨v,hv,hn⟩ := mem_used.mp hi
  obtain ⟨u,hu,hf⟩ := he.ge (Submodule.mem_map_of_mem hv)
  exact short_local hu (Finset.mem_inter.mpr
    ⟨mem_supp.mpr (fun hh => hn ((congrFun hf ⟨i,hs⟩).symm.trans hh)),hs⟩)

theorem eleven_match_bound [Infinite F] (h : Law a b c) {b' : Factors F}
    (hw : finrank F W = 3) (hs : used a W = s) (h₁ : s.card = 11) (hb : s ⊆ used b' P)
    (hd : projDim b' P s = 3) : matchDim a b' W P s ≤ 2 := by
  by_contra! hn
  obtain ⟨p⟩ : Nonempty (PivotsOn a b' W P s 3) := by
    rw [← hs] at hn ⊢
    exact pick_on hn
  let G := fun j => group a W (p.p j)
  have ha (j) : (G j).card ≤ 3 := by
    have hh := h.group_capacity hw (hs.ge (p.p j).property)
    rw [hs,h₁] at hh
    unfold G
    omega
  have ht := p.triple_dim hs.symm hd 0 1 2 (by decide) (by decide) (by decide)
  have hg : s ⊆ G 0 ∪ G 1 ∪ G 2 :=
    (Finset.subset_inter hb (Finset.Subset.refl _)).trans (short_cover (hd.le.trans ht))
  have := Finset.card_le_card hg
  have := Finset.card_union_le (G 0) (G 1)
  have := Finset.card_union_le (G 0 ∪ G 1) (G 2)
  have := ha 0
  have := ha 1
  have := ha 2
  omega

namespace Four
variable (h : Four a b c x I)
include h

variable [IsAlgClosed F]


theorem no_disjoint (hz : z ∈ nextKernel x) (hn : z ≠ 0)
    (hc : (supp c z).card = 4) : False := by
  have hp : Point z := ⟨hn,next_singular h.base.1 _ hz⟩
  have e := h.law.rot.four_of_weight h.two hp hc
  let W := sectionAt x z
  have f : NullFlag W x z := ⟨h.base,hp,inf_le_left,inf_le_right,by
    rw [show W = sectionAt x z from rfl,sectionAt,inf_comm,pair_inter_next hp hz h.base.1]⟩
  let s := used a W
  have hi : s ⊆ I := (used_mono f.left).trans h.A_sub
  have hj : s ⊆ (supp c z)ᶜ := (used_mono f.right).trans e.C_sub
  have hs : s.card = 11 := by
    have h₁ : 11 ≤ s.card := h.law.weight_three h.two f.sing f.dim
    have := disjoint_card hi (h.C_supp hz) (Finset.subset_compl_iff_disjoint_right.mp hj)
    have := h.card
    omega
  obtain ⟨g⟩ := frame_exists _ f.sing f.dim
  have hr := h.law.eleven_ranks h.two g hs
  have hk := f.koszul h.law h.two rfl
  rw [hr.1,hr.2,hs] at hk
  have hd := f.localB h.law (Finset.Subset.refl _)
  have hd' := f.localC h.law (Finset.Subset.refl _)
  rw [hr.1] at hd
  rw [hr.2] at hd'
  have ha := eleven_match_bound h.law f.dim rfl hs (hj.trans e.A_full.ge) (by omega)
  have hb := eleven_match_bound h.law f.dim rfl hs (hi.trans h.C_full.ge) (by omega)
  omega

theorem C_six (hv : v ∈ nextKernel x) (hn : v ≠ 0) : 6 ≤ (supp c v).card := by
  have : (supp c v).card ≠ 4 := h.no_disjoint hv hn
  have := h.law.rot.not_five h.two ⟨hn,next_singular h.base.1 _ hv⟩
  have := h.law.rot.rot.weight hn
  omega

theorem A_six (hw : w ∈ prevKernel x) (hn : w ≠ 0) : 6 ≤ (supp a w).card := by
  have hh := h.reverse.C_six (conj_mem_next.mpr hw) (conjEquiv.map_ne_zero_iff.mpr hn)
  rwa [supp_pull,conj_twice] at hh

end Four

end
end OctonionRank.RankTwenty

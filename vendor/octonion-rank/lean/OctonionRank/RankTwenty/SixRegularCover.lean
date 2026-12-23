module

public import OctonionRank.RankTwenty.SixNoPlane

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {k l : Labels} {q t : Vec 8 F}

theorem union_of_pair {A B : LabelSet} (hd : Disjoint G H) (hg : G.Nonempty)
    (e₁ : G = A ∨ G = B) (e₂ : H = A ∨ H = B) : G ∪ H = A ∪ B := by
  have hn : G ≠ H := by
    obtain ⟨i,hi⟩ := hg
    exact fun h => Finset.disjoint_left.mp hd hi (h ▸ hi)
  rcases e₁ with rfl|rfl <;> rcases e₂ with h|h
  · exact (hn h.symm).elim
  · rw [h]
  · rw [h,Finset.union_comm]
  exact (hn h.symm).elim

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem pair_short (hz : z ∉ Z) (g : SupportedB a b W z s i)
    (f : SupportedB a b W z s j) (hd : Disjoint (group a W i) (group a W j)) :
    ∃ q ∈ Z, q ≠ 0 ∧ supp c q ⊆ group a W i ∪ group a W j := by
  obtain ⟨_,_,_,_,r⟩ := h.regular_double hz
  have hh := union_of_pair hd ⟨_,group_self g.active⟩ (h.double_groups r g)
    (h.double_groups r f)
  exact ⟨_,r.diff,h.double_pos r,by rw [hh]; exact h.double_support r⟩

theorem pair_live (hw : w ∈ W) (hn : w ≠ 0) (hs : supp a w ⊆ group c Z k ∪ group c Z l)
    (hl : l ∈ used c Z) : ∃ n ∈ group c Z k, a n w ≠ 0 := by
  by_contra! he
  have hu : supp a w ⊆ group c Z l := fun _ hm => (Finset.mem_union.mp (hs hm)).resolve_left
    fun hk => mem_supp.mp hm (he _ hk)
  have := (h.pair.lowA _ ⟨hn,h.flag.sing _ hw⟩).trans (Finset.card_le_card hu)
  have := h.other_four hl
  omega

omit [Infinite F] h in
theorem pair_disjoint (hw : w ∈ W) (hi : a i w = 0) (hj : a j w = 0)
    (hs : supp c q ⊆ group a W i ∪ group a W j) : Disjoint (supp a w) (supp c q) := by
  apply Finset.disjoint_left.mpr
  intro k ha hc
  apply mem_supp.mp ha
  rcases Finset.mem_union.mp (hs hc) with h'|h'
  · exact group_kill hw hi h'
  exact group_kill hw hj h'

theorem cover_from_back (f : NullFlag Z y x) (hy : y ∉ W) (hf : BackCut a b c x y I s W Z)
    (hw : w ∈ W) (hn : w ≠ 0) (hq : q ∈ Z) (hq' : q ≠ 0)
    (hs : Disjoint (supp a w) (supp c q))
    (g : SupportedB (pull c conjEquiv) (pull b conjEquiv) (conjugateSpace Z) (conjEquiv y) s k)
    (g' : SupportedB (pull c conjEquiv) (pull b conjEquiv) (conjugateSpace Z) (conjEquiv y) s l)
    (hd : Disjoint (group (pull c conjEquiv) (conjugateSpace Z) k)
      (group (pull c conjEquiv) (conjugateSpace Z) l)) :
    supp a w ⊆ group c Z k ∪ group c Z l := by
  have hk := h.other_kills f hy (BackCut.transfer hf g) hw hq hn hs
  have hl := h.other_kills f hy (BackCut.transfer hf g') hw hq hn hs
  have hh := hf.B_secant (fun hm => hy (conjugate_mem.mp hm)) g g' hd
    (conjugate_mem.mpr hq) (conjEquiv.map_ne_zero_iff.mpr hq')
    (by rwa [pull_apply,conj_twice]) (by rwa [pull_apply,conj_twice])
  rw [supp_pull,conj_twice,conjugate_group,conjugate_group] at hh
  exact fun _ hm => hh (Finset.mem_sdiff.mpr ⟨h.active.le (supp_subset hw hm),
    Finset.disjoint_left.mp hs hm⟩)

theorem opposite_cover (hz : z ∉ Z) (hw : w ∈ W) (hn : w ≠ 0)
    (hq : q ∈ Z) (hq' : q ≠ 0) (hs : Disjoint (supp a w) (supp c q)) :
    ∃ y k l, NullFlag Z y x ∧ OtherB c b Z x y s k ∧ OtherB c b Z x y s l ∧
      Disjoint (group c Z k) (group c Z l) ∧ c k q = 0 ∧ c l q = 0 ∧
      (∃ n ∈ group c Z k, a n w ≠ 0) ∧ (∃ n ∈ group c Z l, a n w ≠ 0) := by
  obtain ⟨y,f,hf,hy⟩ := h.regular_back hz
  obtain ⟨k,l,g,g',hd⟩ := hf.B_pair (fun h => hy (conjugate_mem.mp h))
  have hh := h.cover_from_back f hy hf hw hn hq hq' hs g g' hd
  have g₁ := BackCut.transfer hf g
  have g₂ := BackCut.transfer hf g'
  rw [conjugate_group,conjugate_group] at hd
  exact ⟨y,k,l,f,g₁,g₂,hd,h.other_kills f hy g₁ hw hq hn hs,
    h.other_kills f hy g₂ hw hq hn hs,h.pair_live hw hn hh g₂.active,
    h.pair_live hw hn (by rwa [Finset.union_comm]) g₁.active⟩


end SixCut

end
end OctonionRank.RankTwenty

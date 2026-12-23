module

public import OctonionRank.RankTwenty.TightRows

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


namespace TightRows
variable (f : TightRows a b W P s)
include f


theorem extra (p : PivotsOn a b W P s 2) {k m : Fin 2} (hkm : k ≠ m)
    (hr : projDim a W (lanes s (p.d k)) = 2) :
    OneRow a b W P s (p.p m) ∧
    ∃ y ∈ W ⊓ (evaluate a (lanes s (p.d k))).ker, a (p.p m) y ≠ 0 := by
  let G := lanes s (p.d k)
  let H := lanes s (p.d m)
  have hp : (p.p m : Labels) ∈ H \ G :=
    Finset.mem_sdiff.mpr ⟨p.p_in m,p.p_notin hkm.symm⟩
  have hc : H \ G ⊆ group a W (p.p m) :=
    rank_one_in_group ((Finset.sdiff_subset.trans (lanes_sub _ _)).trans f.active.ge) hp
      (f.extra_rank (p.mem k) (p.mem m) hr)
  have hh : 3 ≤ projDim b (shortened b P s (H ∪ G)) s := by
    have h₁ : 2 ≤ projDim b (shortened b P s G) s := hr.ge.trans (match_short_rank (p.mem k))
    have := p.add_lane (p.p_notin hkm.symm)
    change finrank F (shortened b P s G) + 1 ≤ finrank F (shortened b P s (H ∪ G)) at this
    rw [← short_rank f.ker,← short_rank f.ker] at this
    unfold projDim at *
    omega
  have hw : ∃ w ∈ W ⊓ (evaluate a G).ker, a (p.p m) w ≠ 0 := by
    by_contra! hm
    have hg : projDim a W (H ∪ G) ≤ 2 := by
      refine le_trans ?_ hr.le
      apply projDim_of_cut_eq
      intro w hw
      refine mem_evaluate_ker.mpr fun i hi => ?_
      by_cases he : i ∈ G
      · exact mem_evaluate_ker.mp hw.2 i he
      exact group_kill hw.1 (hm w hw)
        (hc (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hi).resolve_right he,he⟩))
    have := hh.trans (f.bound _ (Finset.union_subset (lanes_sub _ _) (lanes_sub _ _))
      ⟨_,Finset.mem_union_left _ (p.p_in m)⟩ hg)
    omega
  refine ⟨?_,hw⟩
  obtain ⟨w,hw,hn⟩ := hw
  obtain ⟨v,hv,hf⟩ := fit_exists (p.mem m) hw.1
  refine ⟨f.active.ge (p.p m).property,v,?_,?_⟩
  · apply mem_short.mpr
    refine ⟨hv,fun i hi hn' => ?_⟩
    by_cases hg : i ∈ G
    · rw [fits_iff.mp hf i hi,mem_evaluate_ker.mp hw.2 i hg,mul_zero]
    exact (mem_short.mp (hf.short hv)).2 i hi
      (fun hi' => hn' (hc (Finset.mem_sdiff.mpr ⟨hi',hg⟩)))
  rw [hf (p.p m)]
  exact mul_ne_zero (lanes_mem.mp (p.p_in m)) hn

theorem split (ht : 2 ≤ matchDim a b W P s) :
    ∃ i, OneRow a b W P s i ∧
      ((∃ j, OneRow a b W P s j ∧ group a W i ≠ group a W j) ∨
       ∃ δ ∈ multiplierSpace a b W P s, projDim a W (lanes s δ) = 2 ∧
         ∃ y ∈ W ⊓ (evaluate a (lanes s δ)).ker, a i y ≠ 0) := by
  obtain ⟨p⟩ : Nonempty (PivotsOn a b W P s 2) := by
    rw [← f.active] at ht ⊢
    exact pick_on ht
  by_cases h₁ : ∀ k, projDim a W (lanes s (p.d k)) ≤ 1
  · exact ⟨_,f.one p 0 (h₁ _),.inl ⟨_,f.one p 1 (h₁ _),f.two p h₁⟩⟩
  push Not at h₁
  obtain ⟨k,hk⟩ := h₁
  obtain ⟨m,hm⟩ := exists_ne k
  have hr : projDim a W (lanes s (p.d k)) = 2 := by
    have hh := p.first_dim k
    change projDim a W _ + 2 ≤ projDim b P s + 1 at hh
    have := f.dim
    omega
  obtain ⟨ho,hw⟩ := f.extra p (Ne.symm hm) hr
  exact ⟨_,ho,.inr ⟨_,p.mem k,hr,hw⟩⟩


end TightRows

end
end OctonionRank.RankTwenty

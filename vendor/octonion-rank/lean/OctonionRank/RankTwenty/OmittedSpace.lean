module

public import OctonionRank.RankTwenty.TriBasis

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


def omittedSpace (a : Factors F) (x : Vec 8 F) (G : LabelSet) : Space F :=
  prevKernel x ⊓ perp (evaluate a G).ker

def overlap (b c : Factors F) (u v : Vec 8 F) : LabelSet := supp b u ∩ supp c v

theorem mem_overlap : i ∈ overlap b c u v ↔ b i u ≠ 0 ∧ c i v ≠ 0 := by
  simp only [overlap,Finset.mem_inter,mem_supp]

theorem Law.product_sum (h : Law a b c) (hs : overlap b c u v ⊆ G)
    (w : Vec 8 F) : cyc w u v = ∑ i ∈ G, a i w * b i u * c i v := by
  rw [h.trim w u v G,weighted_eval]
  intro i hi
  by_cases hu : b i u = 0
  · exact Or.inr (Or.inl hu)
  exact Or.inr (Or.inr (not_ne_iff.mp fun hv => hi (hs (mem_overlap.mpr ⟨hu,hv⟩))))

theorem Law.product_mem (h : Law a b c) (hs : overlap b c u v ⊆ G)
    (hu : partner u v ∈ prevKernel x) : partner u v ∈ omittedSpace a x G := by
  refine ⟨hu,partner_orth fun w hw => ?_⟩
  rw [h.product_sum hs]
  exact Finset.sum_eq_zero fun i hi => by rw [mem_evaluate_ker.mp hw i hi,zero_mul,zero_mul]

theorem Law.no_overlap (h : Law a b c) (hs : overlap b c u v ⊆ G)
    (he : partner u v = 0) (hr : localRank a G = G.card) :
    overlap b c u v = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have hl : (evaluate a G).ker < (evaluate a (G.erase i)).ker := by
    apply lt_of_le_of_ne (ker_mono a (Finset.erase_subset _ _))
    intro hh
    have h₁ := localRank_add8 a G
    have h₂ := localRank_add8 a (G.erase i)
    have h₃ := localRank_le a (G.erase i)
    rw [Finset.card_erase_of_mem (hs hi)] at h₃
    rw [hh] at h₁
    have := Finset.card_pos.mpr ⟨_,hs hi⟩
    omega
  obtain ⟨w,hw,hw'⟩ := IsConcreteLE.exists_of_lt hl
  have hn : a i w ≠ 0 := by
    intro hz
    apply hw'
    apply mem_evaluate_ker.mpr
    intro j hj
    by_cases hh : j = i
    · rwa [hh]
    exact mem_evaluate_ker.mp hw j (Finset.mem_erase.mpr ⟨hh,hj⟩)
  have hh := h.product_sum hs w
  rw [cyc_partner_polar,he,show zornPolar (0 : Vec 8 F) w = 0 by simp [zornPolar],Finset.sum_eq_single_of_mem i (hs hi)] at hh
  · exact mul_ne_zero (mul_ne_zero hn (mem_overlap.mp hi).1) (mem_overlap.mp hi).2 hh.symm
  intro j hj hj'
  rw [mem_evaluate_ker.mp hw _ (Finset.mem_erase.mpr ⟨hj',hj⟩),zero_mul,zero_mul]

namespace SilentFour
variable (h : SilentFour a b c x I)
include h


theorem omitted_rank (hg : G ⊆ I) (hn : G.Nonempty) :
    finrank F (omittedSpace a x G) < localRank a G := by
  obtain ⟨i,hi⟩ := hn
  have hlt : omittedSpace a x G < perp (evaluate a G).ker := by
    refine lt_of_le_of_ne inf_le_right fun he => ?_
    have hv : normal (a i) ∈ perp (evaluate a G).ker :=
      normal_mem.mpr fun _ hw => mem_evaluate_ker.mp hw _ hi
    have hh : normal (a i) ∈ perp (prevKernel x) := by
      rw [(prev_singular h.base.1).perp_eq (prev_dim h.base)]
      exact (he.ge hv).1
    obtain ⟨w,hw,ha⟩ := mem_used.mp (h.active.ge (hg hi))
    exact ha (normal_mem.mp hh hw)
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  rw [perp_dim] at hh
  have := localRank_add8 a G
  omega

theorem omitted_dim (hg : G ⊆ I) :
    finrank F (omittedSpace a x G) ≤ G.card - 1 := by
  rcases G.eq_empty_or_nonempty with he|hn
  · have hh := Submodule.finrank_mono (show omittedSpace a x G ≤ perp (evaluate a G).ker
        from inf_le_right)
    rw [perp_dim] at hh
    have := localRank_add8 a G
    have := localRank_le a G
    have := Finset.card_eq_zero.mpr he
    omega
  have := h.omitted_rank hg hn
  have := localRank_le a G
  omega

theorem overlap_two (hs : overlap b c u v ⊆ I) (h₀ : partner u v ∈ prevKernel x)
    (hn : partner u v ≠ 0) : 2 ≤ (overlap b c u v).card := by
  have := dim_pos_mem (h.law.product_mem (Finset.Subset.refl _) h₀) hn
  have := h.omitted_dim hs
  omega

end SilentFour

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.SixCoreTest

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem Law.residual_sum (h : Law a b c) (hd : Fits a c d y v)
    (hs : supp a y ⊆ s) (he : supp a y = supp c v)
    (t : Vec 8 F × Vec 8 F) (u : Vec 8 F) :
    weighted (weights a y (supp a y)) (evaluate (residual a c d) (supp a y) t)
      (evaluate b (supp a y) u) = cyc t.1 u v - cyc y u t.2 := by
  rw [← cyc_rot v,← h.rot.rot.trimA (G := supp a y) he.ge,
    ← h.trimA (Finset.Subset.refl _) u t.2,weighted_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [evaluate_apply,evaluate_apply,residual_apply (hs i.property),fits_iff.mp hd _ (hs i.property)]
  unfold weights
  ring

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f

variable (r : FullFit a c W Z s d)
include r


theorem residual_orthogonal {t : Vec 8 F × Vec 8 F}
    (ht : t ∈ (evaluate (residual a c d) (s \ supp a y)).ker)
    (hu : u ∈ prevKernel z ⊔ nextKernel y) :
    weighted (weights a y (supp a y)) (evaluate (residual a c d) (supp a y) t)
      (evaluate b (supp a y) u) = 0 := by
  obtain ⟨v,hv,hd⟩ := fit_exists r.mem (h.y_mem f)
  rw [h.six.law.residual_sum hd ((supp_subset (h.y_mem f)).trans h.active.le)
    (h.full_equal r (h.y_mem f) hv hd)]
  obtain ⟨h₁,h₂⟩ := h.residual_polar f r ht
  obtain ⟨u₁,hu₁,u₂,hu₂,rfl⟩ := Submodule.mem_sup.mp hu
  have h₃ : zorn u₁ v = 0 := (Submodule.span_singleton_le_iff_mem _ _).mpr
    (show z ∈ nextKernel u₁ from hu₁) (h.full_center f r hd)
  rw [cyc_add_mid,cyc_add_mid,cyc_rot t.1 u₁,(cyc_zero_iff _ _).mpr h₃,
    ← cyc_rot v t.1 u₂,pair_vanish f.first (f.left hv) hu₂ (mem_tangent.mpr h₁),
    (cyc_zero_iff _ _).mpr (mem_next.mp hu₂),cyc_rot y,
    pair_vanish h.flag.last hu₁ (h.flag.right (h.y_mem f)) (mem_tangent.mpr h₂)]
  simp

theorem residual_bound :
    finrank F ((evaluate (residual a c d) (s \ supp a y)).ker.map
        (evaluate (residual a c d) (supp a y))) +
      projDim b (prevKernel z ⊔ nextKernel y) (supp a y) ≤ (supp a y).card := by
  rw [← Fintype.card_coe]
  apply weighted_bound (w := weights a y (supp a y)) (fun i => mem_supp.mp i.property)
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩
  exact h.residual_orthogonal f r ht hu

omit f in
theorem no_full : False := by
  obtain ⟨y,f⟩ := nullFlag_of_next h.flag.first h.right h.pair.dimZ
  have := h.residual_bound f r
  have := h.residual_rank r ((supp_subset (h.y_mem f)).trans h.active.le)
  have := h.full_active_bound f r
  omega

omit r f in
theorem C_not_in_Z (hn : d ≠ 0) : ¬ W ≤ fitSource a c W Z d := by
  intro hh
  exact h.no_full (show FullFit a c W Z s d from
    ⟨fits_choose (fun _ hw => (mem_source.mp (hh hw)).2),hn⟩)


end SixCut

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.TripleSymmetry

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


namespace Triality
variable {S W U V : Space F} {A B C L M : Map8 F}
  {x y z r u v w p q : Vec 8 F} {i : Labels} {a b c : Factors F} {t : F}

theorem common_right (n : NullFlag W x z)
    (he : ∀ u ∈ W, partner u v ∈ Submodule.span F {z}) : v ∈ prevKernel z := by
  by_cases h : ∀ u ∈ W, partner u v = 0
  · have hv : v ∈ commonN W := mem_N.mpr fun u hu => mem_next.mp
      ((partner_eq_zero u v).mp (h _ hu))
    rw [n.lineB] at hv
    exact ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr n.product)) hv
  push Not at h
  obtain ⟨u,hu,hn⟩ := h
  have hh := small_image_kernel (partnerR v)
    (finrank_span_singleton n.last.1).le he
  rw [n.dim] at hh
  obtain ⟨w,hw,hw'⟩ := exists_nonzero_of_dim (W := W ⊓ (partnerR v).ker) (by omega)
  have hv := next_singular hw' _ ((partner_eq_zero _ _).mp (LinearMap.mem_ker.mp hw.2))
  have ht := span_nonzero_mem (Submodule.mem_span_singleton.mp (he u hu)).choose_spec.symm hn
    (partner_right hv u)
  exact mem_prev.mpr (mem_next.mp ht)

theorem Aligned.right (h : Aligned S A B) (h₂ : (2:F) ≠ 0)
    (n : NullFlag (S.map A) x z) : S.map B ≤ prevKernel z := by
  rintro _ ⟨v,hv,rfl⟩
  apply common_right n
  rintro _ ⟨u,hu,rfl⟩
  exact n.lineC.le (h.in_P h₂ n.sing hu hv)

theorem Aligned.left (h : Aligned S C A) (h₂ : (2:F) ≠ 0)
    (n : NullFlag (S.map A) x z) : S.map C ≤ nextKernel x := by
  rintro _ ⟨v,hv,rfl⟩
  apply n.partner_line
  rintro _ ⟨u,hu,rfl⟩
  exact n.lineB.le (h.in_N h₂ n.sing hv hu)

theorem Parallel.injects (h : Parallel S A B a b)
    (hl : Law a b c) (hm : Floor a b c 10) (hs : Singular (S.map A))
    (hi : Injects S A) (hn : ∃ v ∈ S, B v ≠ 0) : Injects S B := by
  intro u hu v hv he
  by_contra hh
  have hw : u-v ∈ S := S.sub_mem hu hv
  have hx := hi.ne hw (sub_ne_zero.mpr hh)
  have hp : Point (A (u-v)) := ⟨hx,hs _ (Submodule.mem_map_of_mem hw)⟩
  have hd := (hl.dense_ranks hm hp).1
  have hk : (evaluate b (supp a (A (u-v)))).ker = ⊥ := by
    have := localRank_add8 b (supp a (A (u-v)))
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨w,hw',hn'⟩ := hn
  have hb : B w ∈ (evaluate b (supp a (A (u-v)))).ker := by
    apply mem_evaluate_ker.mpr
    intro i hi'
    apply (mul_eq_zero.mp (show a i (A (u-v)) * b i (B w) = 0 by
      rw [h i hw hw',map_sub B,he,sub_self,map_zero,mul_zero])).resolve_left
    exact mem_supp.mp hi'
  exact hn' (hk.le hb)

theorem Parallel.flip (h : Parallel S A B a b) : Parallel S B A b a := by
  intro i u v hu hv
  rw [mul_comm,h i hv hu,mul_comm]

theorem Parallel.injects_left (h : Parallel S C A c a)
    (hl : Law a b c) (hm : Floor a b c 10) (hs : Singular (S.map A))
    (hi : Injects S A) (hn : ∃ v ∈ S, C v ≠ 0) : Injects S C := by
  intro u hu v hv he
  by_contra hh
  have hw : u-v ∈ S := S.sub_mem hu hv
  have hx := hi.ne hw (sub_ne_zero.mpr hh)
  have hp : Point (A (u-v)) := ⟨hx,hs _ (Submodule.mem_map_of_mem hw)⟩
  have hd := (hl.dense_ranks hm hp).2
  have hk : (evaluate c (supp a (A (u-v)))).ker = ⊥ := by
    have := localRank_add8 c (supp a (A (u-v)))
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨w,hw',hn'⟩ := hn
  have hb : C w ∈ (evaluate c (supp a (A (u-v)))).ker := by
    apply mem_evaluate_ker.mpr
    intro i hi'
    apply (mul_eq_zero.mp (show a i (A (u-v)) * c i (C w) = 0 by
      rw [h.flip i hw hw',map_sub C,he,sub_self,map_zero,mul_zero])).resolve_left
    exact mem_supp.mp hi'
  exact hn' (hk.le hb)

end Triality

end
end OctonionRank.RankTwenty.Hilbert

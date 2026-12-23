module

public import OctonionRank.RankTwenty.KernelProduct

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


variable {o : Labels} {w u' v' : Vec 8 F}

theorem has_omission (hs : s ⊆ I) (hc : I.card = s.card + 1) :
    ∃ o ∉ s, I = insert o s := by
  have hh := Finset.card_sdiff_add_card_eq_card hs
  obtain ⟨o,ho⟩ := Finset.card_eq_one.mp (show (I \ s).card = 1 by omega)
  have hm : o ∈ I \ s := ho.ge (Finset.mem_singleton_self o)
  exact ⟨o,(Finset.mem_sdiff.mp hm).2,by
    rw [← Finset.sdiff_union_of_subset hs,ho,Finset.singleton_union]⟩

theorem Law.trimC (h : Law a b c) (hv : supp c v ⊆ I) (w u : Vec 8 F) :
    cyc w u v = ∑ i ∈ I, a i w * b i u * c i v := by
  rw [h.trim w u v I,weighted_eval]
  exact fun _ hi => Or.inr (Or.inr (notMem_supp.mp fun hh => hi (hv hh)))

theorem Law.omitted (h : Law a b c) (ho : o ∉ s) (he : I = insert o s)
    (hv : supp c v ⊆ I) (hd : ∀ i ∈ s, b i u = 0 ∨ c i v = 0) :
    partner u v = (b o u * c o v) • normal (a o) := by
  apply polar_ext
  intro w
  rw [← cyc_partner_polar,h.trimC hv,he,Finset.sum_insert ho,
    zornPolar_smul_left,normal_apply]
  have hh : ∑ i ∈ s, a i w * b i u * c i v = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rcases hd i hi with hu|hc
    · rw [hu,mul_zero,zero_mul]
    rw [hc,mul_zero]
  rw [hh,add_zero]
  ring

theorem Law.cross_difference (h : Law a b c) (ho : o ∉ s) (he : I = insert o s)
    (hv : supp c v ⊆ I) (hv' : supp c v' ⊆ I)
    (hd : ∀ i ∈ s, b i u * c i v = b i u' * c i v') :
    partner u v - partner u' v' = (b o u * c o v - b o u' * c o v') • normal (a o) := by
  apply polar_ext
  intro w
  have hh : ∑ i ∈ s, a i w * b i u * c i v = ∑ i ∈ s, a i w * b i u' * c i v' := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc,hd i hi,← mul_assoc]
  rw [sub_eq_add_neg,← neg_one_smul F _,zornPolar_add_left,zornPolar_smul_left,
    ← cyc_partner_polar,← cyc_partner_polar,h.trimC hv,h.trimC hv',he,
    Finset.sum_insert ho,Finset.sum_insert ho,hh,zornPolar_smul_left,normal_apply]
  ring

theorem span_nonzero_mem {t : F} (h : u = t • w) (hn : u ≠ 0) (hu : u ∈ P) : w ∈ P := by
  have ht : t ≠ (0 : F) := by intro he; rw [he,zero_smul] at h; exact hn h
  have hh := P.smul_mem t⁻¹ hu
  rwa [h,inv_smul_smul₀ ht] at hh

theorem cross_cut (h : Law a b c) (ho : o ∉ s) (he : I = insert o s)
    (hv : supp c v ⊆ I) (hv' : zornNorm v = 0) (hs : Singular Y) (hn : v ∉ commonN Y)
    (hd : ∀ u ∈ Y, ∀ i ∈ s, b i u = 0 ∨ c i v = 0) :
    normal (a o) ∈ commonP Y ∧ normal (a o) ∈ nextKernel v ∧ normal (a o) ≠ 0 := by
  have hex : ∃ u ∈ Y, partner u v ≠ 0 := by
    by_contra! hh
    exact hn (mem_N.mpr fun u hu => (partner_eq_zero u v).mp (hh u hu))
  obtain ⟨u,hu,hne⟩ := hex
  have h₀ (w : Vec 8 F) (hw : w ∈ Y) (hw' : partner w v ≠ 0) :
      normal (a o) ∈ prevKernel w :=
    span_nonzero_mem (h.omitted ho he hv (hd w hw)) hw' (partner_mem (hs _ hw) _)
  refine ⟨mem_P.mpr ?_,?_,?_⟩
  · intro w hw
    by_cases hn' : partner w v = 0
    · have hz : partner (u+w) v ≠ 0 := by rwa [partner_add,hn',add_zero]
      have hh := mem_prev.mp (h₀ (u+w) (Y.add_mem hu hw) hz)
      rwa [zorn_add_right,mem_prev.mp (h₀ u hu hne),zero_add] at hh
    exact mem_prev.mp (h₀ _ hw hn')
  · exact span_nonzero_mem (h.omitted ho he hv (hd u hu)) hne (partner_right hv' u)
  · intro hz
    exact hne ((h.omitted ho he hv (hd u hu)).trans (by rw [hz,smul_zero]))

end
end OctonionRank.RankTwenty

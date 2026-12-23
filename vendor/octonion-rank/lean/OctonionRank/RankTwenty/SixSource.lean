module

public import OctonionRank.RankTwenty.SixPairDouble

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


/-- Preimage of the second subspace under a match. -/
def fitSource (a c : Factors F) (W Z : Space F) {s : LabelSet} (e : s → F) : Space F where
  carrier := {w | w ∈ W ∧ ∃ v ∈ Z, Fits a c e w v}
  zero_mem' := ⟨W.zero_mem,0,Z.zero_mem,fun i => by rw [map_zero,map_zero,mul_zero]⟩
  add_mem' := by
    rintro p q ⟨hp,v,hv,h⟩ ⟨hq,u,hu,k⟩
    exact ⟨W.add_mem hp hq,_,Z.add_mem hv hu,h.add k⟩
  smul_mem' := by
    rintro t p ⟨hp,v,hv,h⟩
    exact ⟨W.smul_mem t hp,_,Z.smul_mem t hv,h.scale t⟩

theorem mem_source : w ∈ fitSource a c W Z e ↔ w ∈ W ∧ ∃ v ∈ Z, Fits a c e w v := Iff.rfl

theorem source_le (a c : Factors F) (W Z : Space F) (e : s → F) :
    fitSource a c W Z e ≤ W := fun _ hw => hw.1

theorem Law.partner_eq (h : Law a b c) (hv : supp c v ⊆ s) (hv' : supp c v' ⊆ s)
    (hd : ∀ i ∈ s, b i u * c i v = b i u' * c i v') : partner u v = partner u' v' := by
  apply polar_ext
  intro w
  rw [← cyc_partner_polar,← cyc_partner_polar,h.trimC hv,h.trimC hv']
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,hd i hi,← mul_assoc]

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem source_sum (he : e ∈ multiplierSpace a c W (nextKernel x) s)
    (hw : w ∈ W) (hn : w ∉ fitSource a c W Z e) :
    fitSource a c W Z e ⊔ Submodule.span F {w} = W := by
  obtain ⟨v,hv,hf⟩ := fit_exists he hw
  have ho : v ∉ Z := fun h => hn (mem_source.mpr ⟨hw,v,h,hf⟩)
  refine le_antisymm (sup_le (source_le _ _ _ _ _)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)) ?_
  intro t ht
  obtain ⟨u,hu,hg⟩ := fit_exists he ht
  obtain ⟨q,hq⟩ := hyperplane_diff h.right (by rw [h.pair.dimZ,next_dim h.flag.first]) hv ho hu
  exact Submodule.mem_sup.mpr ⟨_,mem_source.mpr ⟨W.sub_mem ht (W.smul_mem q hw),_,hq,hg.sub_mul hf q⟩,
    q • w,Submodule.mem_span_singleton.mpr ⟨q,rfl⟩,sub_add_cancel _ _⟩

theorem source_dim (he : e ∈ multiplierSpace a c W (nextKernel x) s) :
    2 ≤ finrank F (fitSource a c W Z e) := by
  by_cases hh : W ≤ fitSource a c W Z e
  · have := Submodule.finrank_mono hh
    have := h.flag.dim
    omega
  obtain ⟨w,hw,hn⟩ := Set.not_subset.mp hh
  have ht := h.source_sum he hw hn
  have hh := congrArg (fun T : Space F => finrank F T) ht
  rw [span_grow hn,h.flag.dim] at hh
  omega

theorem source_kill (he : e ∈ multiplierSpace a c W (nextKernel x) s) (i : Labels) :
    ∃ w ∈ W, w ≠ 0 ∧ a i w = 0 ∧ ∃ v ∈ Z, Fits a c e w v := by
  obtain ⟨T,ht,hd,h₀⟩ := cut_space (d := 1) _ (h.source_dim he) (a i)
  obtain ⟨w,hw,hn⟩ := exists_nonzero_of_dim (W := T) (by omega)
  obtain ⟨hm,hh⟩ := mem_source.mp (ht hw)
  exact ⟨_,hm,hn,h₀ w hw,hh⟩

theorem cross_swap (hv : v ∈ Z) (hv' : v' ∈ Z)
    (hf : Fits a b d w u) (hf' : Fits a b d w' u')
    (hg : Fits a c e w v) (hg' : Fits a c e w' v') : partner u' v = partner u v' :=
  h.six.law.partner_eq ((supp_subset hv).trans h.Z_full.le)
    ((supp_subset hv').trans h.Z_full.le) (hf'.cross hf hg' hg)


end SixCut

end
end OctonionRank.RankTwenty

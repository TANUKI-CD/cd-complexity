module

public import OctonionRank.RankTwenty.TriMix

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

variable {l : Fin 3 → Labels} {r₀ : Fin 3 → Vec 8 F}

namespace TriCut
variable (h : TriCut a b c x z I s W Z)
include h


theorem no_pair (hK : finrank F (omittedSpace a x (I \ s)) = 2)
    (hu : u ∈ prevKernel z) (hu' : u' ∈ prevKernel z)
    (hv : v ∈ Z) (hv' : v' ∈ Z)
    (hs : overlap b c u v ⊆ I \ s) (hs' : overlap b c u' v' ⊆ I \ s)
    (he : partner u v ≠ 0) (he' : partner u' v' ≠ 0) (hs₀ : overlap b c u v' ⊆ I \ s)
    (h₀ : partner u v' = 0) : False := by
  have h₁ := h.overlap_bound hu (h.right hv) (cutBy_mem.mp (h.Zsub hv)) he
  have h₂ := h.overlap_bound hu' (h.right hv') (cutBy_mem.mp (h.Zsub hv')) he'
  have hr : localRank a (I \ s) = (I \ s).card := by
    have := h.whole.omitted_rank (show I \ s ⊆ I from Finset.sdiff_subset)
      (Finset.card_pos.mp (by rw [h.missing]; decide))
    have := h.missing
    have := localRank_le a (I \ s)
    omega
  have hh := h.whole.law.no_overlap hs₀ h₀ hr
  have hd : Disjoint (overlap b c u v) (overlap b c u' v') := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have ht : i ∈ overlap b c u v' := mem_overlap.mpr ⟨(mem_overlap.mp hi).1,(mem_overlap.mp hj).2⟩
    rw [hh] at ht
    exact Finset.notMem_empty _ ht
  have := disjoint_card hs hs' hd
  have := h.missing
  omega

theorem impossible [Infinite F] : False := by
  obtain ⟨l,r,e⟩ := h.basis
  obtain ⟨d,hd,hr⟩ := (h.pivot_split e).2
  obtain ⟨k,he,hk⟩ := h.plane_index hd hr e
  obtain ⟨j,_,hkj,_,_⟩ := three_away k
  obtain ⟨u,hu,hu'⟩ := e.pick h.whole.base j
  obtain ⟨u₀,hu₀,hu₀'⟩ := e.pick h.whole.base k
  obtain ⟨v,hv,hl,hn⟩ := h.singleton_at e he
  obtain ⟨v₀,hv₀,hn₀,ht⟩ := h.plane_kill hd hr (e.basis.active j)
  have hrk := hk.ge (Submodule.mem_span_singleton_self _)
  have hg := (group_dichotomy a W (l j) (l k)).resolve_left (e.apart hkj.symm)
  have hh := short_kernel ((group_sub _ _ _).trans h.active.le) hg hl
  have hh' := short_kernel ((group_sub _ _ _).trans h.active.le)
    (group_off hrk.1 hrk.2 (e.basis.on k)) hv₀
  have hK : finrank F (omittedSpace a x (I \ s)) = 2 := by
    rw [he,← group_ker_eq (e.basis.active k)]
    exact (pencil_at_group h.flag.sing h.flag.dim (e.basis.active k)).dim
  have h₁ := cutBy_mem.mp (h.Zsub hv)
  have h₂ := cutBy_mem.mp (h.Zsub hv₀.1)
  apply h.no_pair hK hu.1 hu₀.1 hv hv₀.1 (overlap_off hu h₁ hh) (overlap_off hu₀ h₂ hh')
    (fun h' => e.apart hkj.symm ((h.product_iff (e.basis.active j) (e.basis.active k) hu hu' hl
      (h.off_center hv hn)).mp h'))
    (h.plane_nonzero (e.basis.active k) hu₀ hu₀' hrk (e.basis.on k) hv₀ hn₀) (overlap_off hu h₂ ht)
  have h₃ : r k ∉ omittedSpace a x (I \ s) := by
    rw [he]
    exact fun h => e.basis.on k h.2
  apply SixCut.regular_zero h₃ (h.product_off hu (h.right hv₀.1) h₂ ht)
  exact partner_center ⟨e.basis.ne k,h.flag.sing _ hrk.1⟩
    (ker_of_support h.whole.law h.active.le (by
      rw [group_ker_eq (e.basis.active j)]
      exact ⟨hrk.1,e.basis.off hkj.symm⟩) hu.2)
    (ker_of_supportC h.whole.law h.active.le hrk hv₀.2)

end TriCut

end
end OctonionRank.RankTwenty

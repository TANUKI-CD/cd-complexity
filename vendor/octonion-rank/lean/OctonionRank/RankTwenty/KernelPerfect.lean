module

public import OctonionRank.RankTwenty.KernelRegular

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ}
  {x z a b c u v w : Vec 8 F} {W : Space F}
  {o : X} {g h k : Γ} {f : X → F} {p q r : X → Vec 8 F}

theorem perfect_polar (hs : Singular W) (hd : finrank F W = 4) :
    PerfectMod zornPolarForm W ⊤ W := by
  constructor
  · rw [finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin,hd]
  intro v
  rw [and_iff_right Submodule.mem_top]
  exact mem_perp.symm.trans (by rw [hs.perp_eq hd])

variable (n : NullFlag W x z)
include n

theorem perfect_first : PerfectMod (beta z) (Submodule.span F {x}) (nextKernel z) W := by
  constructor
  · rw [next_dim n.last,finrank_span_singleton n.first.1,n.dim]
  intro a
  constructor
  · rintro ⟨ha,he⟩
    rw [n.space]
    exact ⟨(beta_zero n.last (mem_prev.mpr n.product) ha).mp
      (he x (Submodule.mem_span_singleton_self _)),ha⟩
  intro ha
  refine ⟨n.right ha,?_⟩
  intro b hb
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [map_smul,LinearMap.smul_apply,(beta_zero n.last (mem_prev.mpr n.product) (n.right ha)).mpr
    (n.left ha),smul_zero]

theorem perfect_first_flip :
    PerfectMod (beta x).flip (Submodule.span F {z}) (prevKernel x) W := by
  constructor
  · rw [prev_dim n.first,finrank_span_singleton n.last.1,n.dim]
  intro a
  constructor
  · rintro ⟨ha,he⟩
    rw [n.space]
    exact ⟨ha,(beta_zero n.first ha (mem_next.mpr n.product)).mp
      (he z (Submodule.mem_span_singleton_self _))⟩
  intro ha
  refine ⟨n.left ha,?_⟩
  intro c hc
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hc
  rw [LinearMap.flip_apply,map_smul,(beta_zero n.first (n.left ha) (mem_next.mpr n.product)).mpr
    (n.right ha),smul_zero]

theorem perfect_second :
    PerfectMod (beta z).flip W (prevKernel z) (Submodule.span F {x}) := by
  constructor
  · rw [prev_dim n.last,n.dim,finrank_span_singleton n.first.1]
  intro b
  rw [← n.lineB,mem_N_iff]
  constructor
  · rintro ⟨hb,he⟩ a ha
    exact (beta_zero n.last hb (n.right ha)).mp (he _ ha)
  intro h
  have hb : b ∈ prevKernel z := by
    have ht := mem_N_iff.mpr h
    rw [n.lineB] at ht
    exact ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr n.product)) ht
  exact ⟨hb,fun a ha => (beta_zero n.last hb (n.right ha)).mpr (h ha)⟩

theorem perfect_third :
    PerfectMod (beta x) W (nextKernel x) (Submodule.span F {z}) := by
  constructor
  · rw [next_dim n.first,n.dim,finrank_span_singleton n.last.1]
  intro c
  rw [← n.lineC,mem_P_iff]
  constructor
  · rintro ⟨hc,he⟩ a ha
    exact (beta_zero n.first (n.left ha) hc).mp (he _ ha)
  intro h
  have hc : c ∈ nextKernel x := by
    have ht := mem_P_iff.mpr h
    rw [n.lineC] at ht
    exact ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr n.product)) ht
  exact ⟨hc,fun a ha => (beta_zero n.first (n.left ha) hc).mpr (h ha)⟩

end Triality

end
end OctonionRank.RankTwenty.Hilbert

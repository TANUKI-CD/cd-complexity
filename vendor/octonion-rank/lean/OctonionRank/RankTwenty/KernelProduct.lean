module

public import OctonionRank.RankTwenty.SixCut

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem partner_right (hv : zornNorm v = 0) (u : Vec 8 F) : partner u v ∈ nextKernel v := by
  change zorn v (zornConjugate (zorn u v)) = 0
  rw [zorn_conjugate_product]
  have hh := zorn_conjugate_left (zornConjugate v) (zornConjugate u)
  rwa [zornConjugate_involutive,zornNorm_conjugate,hv,zero_smul] at hh

theorem partner_add (u u' v : Vec 8 F) :
    partner (u+u') v = partner u v + partner u' v := by
  rw [partner,zorn_add_left]
  exact map_add zornConjugateLinear _ _

theorem cyc_partner_polar (u v w : Vec 8 F) :
    cyc w u v = zornPolar (partner u v) w := by
  rw [cyc_rot,cyc_polar,partner]
  simp [zornPolar,zornConjugate]
  ring

theorem polar_ext {u v : Vec 8 F} (h : ∀ w, zornPolar u w = zornPolar v w) : u = v := by
  by_contra hn
  obtain ⟨w,hw⟩ := exists_polar_eq_one (sub_ne_zero.mpr hn)
  rw [sub_eq_add_neg,← neg_one_smul F v,zornPolar_add_left,zornPolar_smul_left,h w,
    neg_one_mul,add_neg_cancel] at hw
  exact zero_ne_one hw

theorem partner_orth (h : ∀ w ∈ W, cyc w u v = 0) : partner u v ∈ perp W :=
  mem_perp.mpr fun w hw => by rw [zornPolar_symm,← cyc_partner_polar,h w hw]

theorem NullFlag.partner_in (f : NullFlag W x z) (hu : u ∈ prevKernel z)
    (hv : v ∈ nextKernel x) : partner u v ∈ W := by
  rw [f.space]
  constructor
  · rw [← (prev_singular f.first.1).perp_eq (prev_dim f.first)]
    apply partner_orth
    intro w hw
    exact pair_vanish f.first hw hv ((prev_singular f.last.1).tangent
      (mem_prev.mpr f.product) hu)
  · rw [← (next_singular f.last.1).perp_eq (next_dim f.last)]
    apply partner_orth
    intro w hw
    rw [← cyc_rot v,← cyc_rot u]
    exact pair_vanish f.last hu hw ((next_singular f.first.1).tangent
      (mem_next.mpr f.product) hv)

theorem span_pair_pencil (hw : Singular W) (hx : x ∈ W) (hn : x ≠ 0)
    (hu : u ∈ W) (hi : u ∉ Submodule.span F {x}) :
    Pencil (Submodule.span F {x} ⊔ Submodule.span F {u}) :=
  ⟨hw.restrict (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)),by
    rw [span_grow hi,finrank_span_singleton hn]⟩

theorem two_prev (x u : Vec 8 F) :
    prevKernel x ⊓ prevKernel u = commonP (Submodule.span F {x} ⊔ Submodule.span F {u}) := by
  ext v
  rw [Submodule.mem_inf,mem_P_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,
    Submodule.span_singleton_le_iff_mem]
  rfl

theorem two_next (x u : Vec 8 F) :
    nextKernel x ⊓ nextKernel u = commonN (Submodule.span F {x} ⊔ Submodule.span F {u}) := by
  ext v
  rw [Submodule.mem_inf,mem_N_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,
    Submodule.span_singleton_le_iff_mem]
  rfl

theorem NullFlag.B_plane (f : NullFlag W x z) (hu : u ∈ prevKernel z)
    (hn : u ∉ Submodule.span F {x}) : Pencil (W ⊓ prevKernel u) := by
  have hp := span_pair_pencil (prev_singular f.last.1) (mem_prev.mpr f.product) f.first.1 hu hn
  have hle : commonP (Submodule.span F {x} ⊔ Submodule.span F {u}) ≤ W := by
    rw [f.space]
    apply le_inf (commonP_le (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    intro v hv
    exact hp.incident (mem_N_iff.mpr (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr f.product))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hu))) hv
  have he : W ⊓ prevKernel u = prevKernel x ⊓ prevKernel u := by
    rw [← two_prev] at hle
    exact le_antisymm (inf_le_inf f.left le_rfl) (le_inf hle inf_le_right)
  rw [he,two_prev]
  exact hp.prev

theorem NullFlag.C_plane (f : NullFlag W x z) (hv : v ∈ nextKernel x)
    (hn : v ∉ Submodule.span F {z}) : Pencil (W ⊓ nextKernel v) := by
  have hp := span_pair_pencil (next_singular f.first.1) (mem_next.mpr f.product) f.last.1 hv hn
  have hle : commonN (Submodule.span F {z} ⊔ Submodule.span F {v}) ≤ W := by
    rw [f.space]
    refine le_inf ?_ (commonN_le (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    intro u hu
    exact hp.incident hu (mem_P_iff.mpr (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr f.product))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)))
  have he : W ⊓ nextKernel v = nextKernel z ⊓ nextKernel v := by
    rw [← two_next] at hle
    exact le_antisymm (inf_le_inf f.right le_rfl) (le_inf hle inf_le_right)
  rw [he,two_next]
  exact hp.next

end
end OctonionRank.RankTwenty

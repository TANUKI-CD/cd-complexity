module

public import OctonionRank.RankTwenty.OmittedSpace

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

variable {l : Fin 3 → Labels} {r₀ : Fin 3 → Vec 8 F}


def partnerL (u : Vec 8 F) := conjEquiv.toLinearMap.comp (zornLeft u)
def partnerR (v : Vec 8 F) := conjEquiv.toLinearMap.comp (zornRight v)

theorem partnerL_apply : partnerL u v = partner u v := rfl
theorem partnerR_apply : partnerR v u = partner u v := rfl

namespace NullFlag
variable (f : NullFlag W x z)
include f

theorem planes_iff (hu : u ∈ prevKernel z) (hu' : u ∉ Submodule.span F {x})
    (hv : v ∈ nextKernel x) (hv' : v ∉ Submodule.span F {z}) :
    partner u v = 0 ↔ W ⊓ prevKernel u = W ⊓ nextKernel v := by
  constructor
  · intro hh
    have hp := span_pair_pencil (prev_singular f.last.1) (mem_prev.mpr f.product)
      f.first.1 hu hu'
    apply Submodule.eq_of_le_of_finrank_le _ ((f.C_plane hv hv').dim.le.trans
      (f.B_plane hu hu').dim.ge)
    intro w hw
    refine ⟨hw.1,mem_next.mpr (hp.incident ?_ ?_)⟩
    · exact mem_N_iff.mpr (sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (mem_next.mp hv)))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (mem_prev.mpr (mem_next.mp ((partner_eq_zero _ _).mp hh)))))
    exact mem_P_iff.mpr (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr (mem_prev.mp (f.left hw.1))))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr (mem_prev.mp hw.2))))
  intro he
  exact (partner_eq_zero _ _).mpr ((f.B_plane hu hu').incident (mem_N_iff.mpr inf_le_right)
    (mem_P_iff.mpr (he.le.trans inf_le_right)))

theorem B_supported_plane (h : Law a b c) (hs : used a W = s)
    (hi : i ∈ used a W) (hu : u ∈ liftB a b W z s i) (hu' : u ∉ Submodule.span F {x}) :
    W ⊓ prevKernel u = W ⊓ (a i).ker := by
  rw [← group_ker_eq hi]
  symm
  apply Submodule.eq_of_le_of_finrank_le _ ((f.B_plane hu.1 hu').dim.le.trans
    (pencil_at_group f.sing f.dim hi).dim.ge)
  exact fun _ hw => ⟨hw.1,ker_of_support h hs.le hw hu.2⟩

theorem C_supported_plane (h : Law a b c) (hs : used a W = s)
    (hi : i ∈ used a W) (hv : v ∈ liftC a c W x s i) (hv' : v ∉ Submodule.span F {z}) :
    W ⊓ nextKernel v = W ⊓ (a i).ker := by
  rw [← group_ker_eq hi]
  symm
  apply Submodule.eq_of_le_of_finrank_le _ ((f.C_plane hv.1 hv').dim.le.trans
    (pencil_at_group f.sing f.dim hi).dim.ge)
  exact fun _ hw => ⟨hw.1,ker_of_supportC h hs.le hw hv.2⟩

theorem image_v (hv : v ∈ nextKernel x) (hv' : v ∉ Submodule.span F {z}) :
    (prevKernel z).map (partnerR v) = W ⊓ nextKernel v := by
  have hp := span_pair_pencil (next_singular f.first.1) (mem_next.mpr f.product)
    f.last.1 hv hv'
  have hk : (partnerR v).ker = prevKernel v := by
    ext u
    rw [mem_ker,partnerR_apply,partner_eq_zero]
    rfl
  have hd := dim_map_inf (partnerR v) (prevKernel z)
  rw [hk,two_prev,hp.prev.dim,prev_dim f.last] at hd
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [(f.C_plane hv hv').dim]; omega)
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨f.partner_in hu hv,partner_right ((next_singular f.first.1) _ hv) _⟩

end NullFlag

theorem BThree.pick (e : BThree a b W z s l r₀) (hx : Point x) (k : Fin 3) :
    ∃ u ∈ liftB a b W z s (l k), u ∉ Submodule.span F {x} :=
  away_line (e.supported k).pencil.dim.ge hx.1

end
end OctonionRank.RankTwenty

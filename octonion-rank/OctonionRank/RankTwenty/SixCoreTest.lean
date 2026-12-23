module

public import OctonionRank.RankTwenty.SixResidual

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem away_line (hd : 2 ≤ finrank F P) (hn : x ≠ 0) :
    ∃ u ∈ P, u ∉ Submodule.span F {x} := by
  by_contra! hh
  have hl := Submodule.finrank_mono (show P ≤ Submodule.span F {x} from fun _ hu => hh _ hu)
  rw [finrank_span_singleton hn] at hl
  omega

theorem NullFlag.core_next (f : NullFlag W x z) (hy : y ∈ W) (hn : y ≠ 0)
    (hw : w ∈ W) (hh : w ∉ Submodule.span F {y}) :
    ∃ u ∈ coreB y z, u ∉ Submodule.span F {x} ∧ zorn w u = 0 := by
  have hp := span_pair_pencil f.sing hy hn hw hh
  have hz : z ∈ commonP (Submodule.span F {y} ⊔ Submodule.span F {w}) :=
    mem_P_iff.mpr (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (f.right hy))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (f.right hw)))
  obtain ⟨u,hu,hne⟩ := away_line hp.next.dim.ge f.first.1
  refine ⟨u,⟨hp.incident hu hz,?_⟩,hne,?_⟩
  · exact mem_N.mp hu _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  exact mem_N.mp hu _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

theorem NullFlag.core_prev (f : NullFlag Z y x) (hz : z ∈ Z) (hn : z ≠ 0)
    (hv : v ∈ Z) (hh : v ∉ Submodule.span F {z}) :
    ∃ u ∈ coreB y z, u ∉ Submodule.span F {x} ∧ zorn u v = 0 := by
  have hp := span_pair_pencil f.sing hz hn hv hh
  have hy : y ∈ commonN (Submodule.span F {z} ⊔ Submodule.span F {v}) :=
    mem_N_iff.mpr (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (f.left hz))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (f.left hv)))
  obtain ⟨u,hu,hne⟩ := away_line hp.prev.dim.ge f.last.1
  refine ⟨u,⟨?_,hp.incident hy hu⟩,hne,?_⟩
  · exact mem_P.mp hu _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  exact mem_P.mp hu _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

theorem zero_ne_polar (hx : Point x) (hw : w ∈ prevKernel x) (hv : v ∈ nextKernel x)
    (hne : zorn v w ≠ 0) (hh : cyc w u v = 0) : zornPolar x u = 0 := by
  obtain ⟨g,hg⟩ := exists_polar_eq_one hx.1
  rw [pair_scalar hx hw hv hg] at hh
  exact (mul_eq_zero.mp hh).resolve_right (fun he => hne ((pair_zero hx hw hv hg).mp he))

theorem Law.residual_test {t : Vec 8 F × Vec 8 F} (h : Law a b c)
    (ht : t ∈ (evaluate (residual a c d) (s \ G)).ker)
    (hw : supp a w ⊆ s) (hv : supp c v ⊆ s) (hf : Fits a c d w v)
    (hu : u ∈ (evaluate b G).ker) : cyc t.1 u v = cyc w u t.2 := by
  rw [h.trimC hv,h.trim w u t.2 s (fun _ hn =>
    Or.inl (notMem_supp.mp fun hh => hn (hw hh))),weighted_eval]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hg : i ∈ G
  · rw [mem_evaluate_ker.mp hu _ hg,mul_zero,mul_zero,zero_mul,zero_mul]
  have hh := mem_evaluate_ker.mp ht i (Finset.mem_sdiff.mpr ⟨hi,hg⟩)
  rw [residual_apply hi,sub_eq_zero] at hh
  rw [← hh,fits_iff.mp hf _ hi]
  ring

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f

variable (r : FullFit a c W Z s d)
include r


theorem residual_polar {t : Vec 8 F × Vec 8 F}
    (ht : t ∈ (evaluate (residual a c d) (s \ supp a y)).ker) :
    zornPolar y t.1 = 0 ∧ zornPolar z t.2 = 0 := by
  obtain ⟨w,hw,v,hv,hm,hn⟩ := h.full_diagonal r
  have he (u) (hu : u ∈ coreB y z) : cyc t.1 u v = cyc w u t.2 :=
    h.six.law.residual_test ht ((supp_subset hw).trans h.active.le)
      ((supp_subset hv).trans h.Z_full.le) hm (h.full_core_silent f r hu)
  have hv' : v ≠ 0 := fun e => hn (by rw [e]; exact map_zero (zornRight w))
  constructor
  · have hw' : w ∉ Submodule.span F {y} := fun hh => hn
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr (mem_prev.mp (f.left hv))) hh)
    obtain ⟨u,hu,hu',h₀⟩ := h.flag.core_next (h.y_mem f) f.first.1 hw hw'
    have hne : zorn u v ≠ 0 := fun hh =>
      hn (Pencil.product hv' (h.right hv) h.flag.first.1 (mem_prev.mpr hh) hu' (h.flag.left hw) h₀)
    apply zero_ne_polar f.first (f.left hv) hu.2 hne
    rw [cyc_rot,he u hu,(cyc_zero_iff _ _).mpr h₀]
  have hv'₀ : v ∉ Submodule.span F {z} := fun hh => hn
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (mem_prev.mpr (mem_next.mp (h.flag.right hw))) hh)
  obtain ⟨u,hu,hu',h₀⟩ := f.core_prev h.singular_pairing h.flag.last.1 hv hv'₀
  have hne : zorn w u ≠ 0 := fun hh =>
    hn (Pencil.product hv' (h.right hv) h.flag.first.1 (mem_prev.mpr h₀) hu' (h.flag.left hw) hh)
  apply zero_ne_polar h.flag.last hu.1 (h.flag.right hw) hne
  rw [← cyc_rot w,← he u hu,cyc_rot,(cyc_zero_iff _ _).mpr h₀]


end SixCut

end
end OctonionRank.RankTwenty

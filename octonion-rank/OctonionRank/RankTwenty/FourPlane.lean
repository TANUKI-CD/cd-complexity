module

public import OctonionRank.RankTwenty.FourCSpan

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}

theorem small_image_kernel (f : Vec 8 F →ₗ[F] Vec 8 F)
    (hd : finrank F Y ≤ 1) (hi : ∀ u ∈ P, f u ∈ Y) :
    finrank F P ≤ finrank F ↥(P ⊓ f.ker) + 1 := by
  have hl : P.map f ≤ Y := Submodule.map_le_iff_le_comap.mpr fun _ hu => hi _ hu
  have := (Submodule.finrank_mono hl).trans hd
  have := dim_map_inf f P
  omega

theorem NullFlag.off_line (f : NullFlag W x z) (hu : u ∈ prevKernel z)
    (hn : u ∉ Submodule.span F {x}) (hv : v ∈ nextKernel x)
    (he : partner u v = 0) : W ⊓ prevKernel u ≤ nextKernel v := by
  by_cases hh : v ∈ Submodule.span F {z}
  · rw [← f.lineC] at hh
    exact inf_le_left.trans (mem_P_iff.mp hh)
  exact ((f.planes_iff hu hn hv hh).mp he).le.trans inf_le_right

theorem off_zero (hu : u ∈ prevKernel z) (hv : v ∈ Submodule.span F {z}) :
    partner u v = 0 :=
  (partner_eq_zero _ _).mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (mem_next.mpr (mem_prev.mp hu)) hv)

namespace FourCut
variable (h : FourCut a b c x z I s W)
include h


theorem mixed_off (hu : u ∈ prevKernel z) (hu' : u' ∈ prevKernel z)
    (hv : v ∈ nextKernel x) (hv' : v' ∈ nextKernel x)
    (hf : Fits a b δ p u) (hf' : Fits a b δ q u')
    (hg : Fits a c ε p v) (hg' : Fits a c ε q v') :
    partner u v' - partner u' v ∈ omittedSpace a x (I \ s) := by
  refine ⟨h.flag.left (W.sub_mem (h.flag.partner_in hu hv') (h.flag.partner_in hu' hv)),?_⟩
  apply mem_perp.mpr
  intro w hw
  rw [zornPolar_symm,zornPolar_sub_left,← cyc_partner_polar,← cyc_partner_polar,
    h.whole.law.trimC (h.four.C_supp hv'),h.whole.law.trimC (h.four.C_supp hv),sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hs : i ∈ s
  · rw [mul_assoc,hf.cross hf' hg hg' i hs,← mul_assoc]
  rw [mem_evaluate_ker.mp hw i (Finset.mem_sdiff.mpr ⟨hi,hs⟩),zero_mul,zero_mul,zero_mul,zero_mul]

variable (m : PlaneB a b W z δ y)
include m


theorem plane_dim : finrank F (shortened b (prevKernel z) s (lanes s δ)) = 3 :=
  (h.flag.B_short_exact h.whole.law h.active.le h.silent m.mem).trans (by rw [m.rank])

theorem plane_product (hv : v ∈ nextKernel x) (hf : Fits a c ε y v)
    (hu : u ∈ shortened b (prevKernel z) s (lanes s δ)) :
    partner u v ∈ omittedSpace a x (I \ s) := by
  apply h.whole.law.product_mem _ (h.flag.left (h.flag.partner_in hu.1 hv))
  intro i hi
  obtain ⟨hb,hc⟩ := Finset.mem_inter.mp hi
  refine Finset.mem_sdiff.mpr ⟨h.four.C_supp hv hc,fun hs => mem_supp.mp hc ?_⟩
  rw [fits_iff.mp hf i hs,mem_evaluate_ker.mp m.kill.2 i
    (short_local hu (Finset.mem_inter.mpr ⟨hb,hs⟩)),mul_zero]

theorem plane_alt (hs : 13 ≤ s.card) (hv : v ∈ nextKernel x) (hf : Fits a c ε y v)
    (hn : v ∉ Submodule.span F {z}) :
    y ∈ nextKernel v ∧ omittedSpace a x (I \ s) = Submodule.span F {y} := by
  let P := shortened b (prevKernel z) s (lanes s δ)
  have hd : finrank F P = 3 := h.plane_dim m
  have hm := small_image_kernel (P := P) (partnerR v) (h.small_omitted hs)
    fun _ hu => h.plane_product m hv hf hu
  obtain ⟨u,hu,hn'⟩ := away_line (P := P ⊓ (partnerR v).ker) (by omega) h.flag.first.1
  have he := m.kernel h.whole.law h.active
  have hy : y ∈ nextKernel v := h.flag.off_line hu.1.1 hn' hv hu.2
    ⟨m.kill.1,mem_P.mp he _ hu.1⟩
  refine ⟨hy,?_⟩
  have ht : v ∉ commonN P := by
    rw [commonN_three ((prev_singular h.flag.last.1).restrict (short_le _ _ _ _))
      hd.ge (mem_N_iff.mpr (short_le _ _ _ _)) h.flag.last.1]
    exact hn
  rw [mem_N] at ht
  push Not at ht
  obtain ⟨u',hu',hn''⟩ := ht
  have hk : partner u' v ≠ 0 := fun hh => hn'' ((partner_eq_zero _ _).mp hh)
  have hl := partner_center ⟨m.ne,h.flag.sing _ m.kill.1⟩
    (mem_next.mpr (mem_P.mp he _ hu')) (mem_prev.mpr (mem_next.mp hy))
  have hh := h.plane_product m hv hf hu'
  exact line_eq_of_one (span_nonzero_mem (Submodule.mem_span_singleton.mp hl).choose_spec.symm
    hk hh) m.ne (le_antisymm (h.small_omitted hs) (dim_pos_mem hh hk))

end FourCut

end
end OctonionRank.RankTwenty

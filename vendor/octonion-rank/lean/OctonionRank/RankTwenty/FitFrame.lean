module

public import OctonionRank.RankTwenty.SixTwelve

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {d e : I → F} {w' u' v' : Vec 8 F}

theorem fits_choose (hd : ∀ w ∈ W, ∃ u ∈ P, Fits a b d w u) :
    d ∈ multiplierSpace a b W P I := by
  apply mem_matching.mpr
  intro w
  obtain ⟨u,hu,hf⟩ := hd _ w.property
  exact ⟨u,hu,(fits_eval w _).mp hf⟩

theorem Fits.comp (hf : Fits a b d w u) (hg : Fits b c e u v) :
    Fits a c (e*d) w v := by
  intro i
  rw [hg i,hf i,Pi.mul_apply,mul_assoc]

theorem match_comp (hd : d ∈ multiplierSpace a b W Y I)
    (he : e ∈ multiplierSpace b c Y Z I) :
    e*d ∈ multiplierSpace a c W Z I := by
  apply fits_choose
  intro w hw
  obtain ⟨u,hu,hf⟩ := fit_exists hd hw
  obtain ⟨v,hv,hg⟩ := fit_exists he hu
  exact ⟨v,hv,hf.comp hg⟩

theorem Fits.supp_eq (hf : Fits a b d w u) (hd : ∀ i, d i ≠ 0)
    (hw : supp a w ⊆ I) (hu : supp b u ⊆ I) : supp a w = supp b u := by
  ext i
  by_cases hi : i ∈ I
  · rw [mem_supp,mem_supp,fits_iff.mp hf i hi,mul_ne_zero_iff]
    exact ⟨fun h => ⟨hd _,h⟩,fun h => h.2⟩
  exact iff_of_false (fun h => hi (hw h)) (fun h => hi (hu h))

theorem Fits.symm_product (hf : Fits a b d w u) (hf' : Fits a b d w' u')
    (h : Law a b c) (hw : supp a w ⊆ I) (hw' : supp a w' ⊆ I) :
    zorn w u' = zorn w' u := by
  apply conjEquiv.injective
  apply polar_ext
  intro v
  change zornPolar (partner w u') v = zornPolar (partner w' u) v
  rw [← cyc_partner_polar,← cyc_partner_polar,← cyc_rot u' v w,← cyc_rot u v w',
    h.rot.trimC hw,h.rot.trimC hw']
  apply Finset.sum_congr rfl
  intro i hi
  rw [fits_iff.mp hf i hi,fits_iff.mp hf' i hi]
  ring

theorem fit_frame_cols (e : Frame W) (f : Vec 8 F ≃ₗ[F] Vec 8 F)
    (hd : d ∈ multiplierSpace a b W P I) :
    ∃ X ∈ matchSpace (fun i : I => coeff e.A (a i)) (fun i => coeff f.toLinearMap (b i)),
      ∀ t, Fits a b d (e.A t) (f (atInput t X)) := by
  choose u _ hu using fun j : Fin 3 => fit_exists hd (e.mem_A (Pi.single j 1))
  let X : Cols F := fun j => f.symm (u j)
  have hh (i : I) (j : Fin 3) :
      dot (coeff f.toLinearMap (b i)) (X j) = d i * coeff e.A (a i) j := by
    rw [dot_coeff]
    simp only [X,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact hu j i
  refine ⟨X,mem_matches_iff.mpr ?_,?_⟩
  · intro i j k
    rw [hh,hh]
    ring
  · intro t i
    change b i (f.toLinearMap _) = _
    rw [← dot_coeff, dot_atInput,← dot_coeff e.A (a i)]
    change _ = d i * ∑ j, coeff e.A (a i) j * t j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hh]
    ring

theorem Fits.diff (hf : Fits a b d w u) (hf' : Fits a b d w u') :
    u - u' ∈ (evaluate b I).ker :=
  mem_evaluate_ker.mpr fun i hi => by rw [map_sub,fits_iff.mp hf i hi,fits_iff.mp hf' i hi,sub_self]

theorem NullFlag.match_C (f : NullFlag W x z) (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hs : used a W = I) (hd : d ∈ multiplierSpace a c W P I)
    (hw : w ∈ W) (hf : Fits a c d w v) : v ∈ nextKernel x := by
  subst I
  obtain ⟨e⟩ := frame_exists W f.sing f.dim
  obtain ⟨t,rfl⟩ := e.obtain_A hw
  obtain ⟨X,hX,hfit⟩ := fit_frame_cols e e.C' hd
  have hx := (h.in_frame e).swap.four_atInput h2 (x := X) (by rwa [matches_neg]) t
  have hm := e.four_C (Submodule.mem_map_of_mem (show atInput t X ∈ four from hx))
  rw [(kernel_span_eq (e.commonN_eq.symm.trans f.lineB)).1] at hm
  have he := f.fourC h (Finset.Subset.refl _) (hf.diff (hfit t))
  exact (sub_add_cancel v (e.C' (atInput t X))) ▸ (nextKernel x).add_mem he hm

end
end OctonionRank.RankTwenty

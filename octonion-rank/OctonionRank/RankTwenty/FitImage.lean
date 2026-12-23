module

public import OctonionRank.RankTwenty.SixColumnZero

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {d : s → F} {w' u' : Vec 8 F} {l : Fin 3 → Labels} {r : Fin 3 → Vec 8 F}

def fitImage (a b : Factors F) (W P : Space F) (s : LabelSet) (d : s → F) : Space F :=
  P ⊓ (scaleRows (restricted a W s) d).range.comap (evaluate b s)

theorem mem_fitImage : u ∈ fitImage a b W P s d ↔ u ∈ P ∧ ∃ w ∈ W, Fits a b d w u := by
  rw [fitImage,Submodule.mem_inf,Submodule.mem_comap]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,w.property,(fits_eval w u).mpr hw.symm⟩
  · rintro ⟨w,hw,hf⟩
    exact ⟨⟨w,hw⟩,((fits_eval _ _).mp hf).symm⟩

theorem fitImage_le (a b : Factors F) (W P : Space F) (s : LabelSet) (d : s → F) :
    fitImage a b W P s d ≤ P := inf_le_left

theorem fitImage_short (a b : Factors F) (W P : Space F) (s : LabelSet) (d : s → F) :
    fitImage a b W P s d ≤ shortened b P s (lanes s d) := by
  intro u hu
  obtain ⟨hm,_,_,hf⟩ := mem_fitImage.mp hu
  exact hf.short hm

theorem fitImage_map (hd : d ∈ multiplierSpace a b W P s) :
    (fitImage a b W P s d).map (evaluate b s) = (scaleRows (restricted a W s) d).range := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact hv.2
  · intro u hu
    obtain ⟨v,hv,he⟩ := matching_iff.mp hd hu
    exact ⟨v,⟨hv,Submodule.mem_comap.mpr (he.symm ▸ hu)⟩,he⟩

theorem fitImage_rank (hd : d ∈ multiplierSpace a b W P s) :
    projDim b (fitImage a b W P s d) s = projDim a W (lanes s d) := by
  unfold projDim
  rw [fitImage_map hd,lanes_rank]

theorem fitImage_dim (hd : d ∈ multiplierSpace a b W P s) (hk : (evaluate b s).ker = ⊥) :
    finrank F (fitImage a b W P s d) = projDim a W (lanes s d) :=
  (projDim_of_ker hk _).symm.trans (fitImage_rank hd)

theorem Fits.scale (hf : Fits a b d w u) (t : F) : Fits a b d (t • w) (t • u) := by
  intro i
  rw [map_smul,map_smul,hf i,smul_eq_mul,smul_eq_mul]
  ring

theorem Fits.sub (hf : Fits a b d w u) (hg : Fits a b d w' u') : Fits a b d (w-w') (u-u') := by
  simpa using hf.sub_mul hg 1

theorem Fits.unique (hf : Fits a b d w u) (hg : Fits a b d w u') (hk : (evaluate b s).ker = ⊥) :
    u = u' := sub_eq_zero.mp ((Submodule.mem_bot F).mp (hk.le (hf.diff hg)))

theorem Fits.symm_product_C (hf : Fits a c d w u) (hf' : Fits a c d w' u')
    (h : Law a b c) (hw : supp a w ⊆ s) (hw' : supp a w' ⊆ s) :
    zorn u' w = zorn u w' := by
  apply conjEquiv.injective
  apply polar_ext
  intro v
  change zornPolar (partner u' w) v = zornPolar (partner u w') v
  rw [← cyc_partner_polar,← cyc_partner_polar,h.rot.trimC hw,h.rot.trimC hw']
  apply Finset.sum_congr rfl
  intro i hi
  rw [fits_iff.mp hf i hi,fits_iff.mp hf' i hi]
  ring

theorem LabelBasis.fitImage_le (e : LabelBasis a W l r) (hk : (evaluate b s).ker = ⊥)
    (he : ∀ i, ∃ v ∈ Y, Fits a b d (r i) v) :
    fitImage a b W P s d ≤ Y := by
  choose v hv hf using he
  intro u hu
  obtain ⟨_,w,hw,hm⟩ := mem_fitImage.mp hu
  have hh : Fits a b d w (∑ j, a (l j) w • v j) := by
    intro i
    have h₀ := congrArg (a i) (e.expand hw)
    rw [map_sum] at h₀
    rw [h₀,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul,hf j i,smul_eq_mul,smul_eq_mul]
    ring
  rw [hm.unique hh hk]
  exact Y.sum_mem fun j _ => Y.smul_mem _ (hv j)

end
end OctonionRank.RankTwenty

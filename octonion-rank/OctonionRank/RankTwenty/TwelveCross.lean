module

public import OctonionRank.RankTwenty.BImages

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


variable {w w₀ t b₁ b₂ v₀ : Vec 8 F} {d e : s → F} {o : Labels}

theorem NullFlag.Z_separates (f : NullFlag W x z) (hz : Z ≤ nextKernel x)
    (hd : finrank F Z = 3) (hn : z ∉ Z) (hw : w ∈ W) (hw' : w ≠ 0) :
    ∃ v ∈ Z, zorn v w ≠ 0 := by
  by_contra! he
  have hle : Z ≤ nextKernel x ⊓ prevKernel w := le_inf hz fun v hv => mem_prev.mpr (he v hv)
  have hh := Submodule.eq_of_le_of_finrank_le hle
    (by rw [pair_inter_next f.first (f.left hw) hw',hd])
  exact hn (hh.ge ⟨mem_next.mpr f.product,f.right hw⟩)

theorem independent_third (hY : finrank F Y = 3) (hx : x ∈ Y) (hn : x ≠ 0)
    (hu : u ∈ Y) (hu' : u ∉ Submodule.span F {x}) :
    ∃ t ∈ Y, t ∉ Submodule.span F {x} ∧
      Submodule.span F {x} ⊔ Submodule.span F {u} ⊔ Submodule.span F {t} = Y := by
  let P := Submodule.span F {x} ⊔ Submodule.span F {u}
  have hp : P ≤ Y := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
  have hd : finrank F P = 2 := by unfold P; rw [span_grow hu',finrank_span_singleton hn]
  have ht : P < Y := lt_of_le_of_ne hp (by intro he; rw [he,hY] at hd; omega)
  obtain ⟨v,hv,hv'⟩ := IsConcreteLE.exists_of_lt ht
  exact ⟨v,hv,fun he => hv' (Submodule.mem_sup_left he),add_line_eq hp (by rw [hd,hY]) hv hv'⟩

/-- The commutator of two matched values is confined to the common
kernel of the rank-two image. Swapping the values then forces a
product to belong to that very kernel. -/
theorem NullFlag.no_cross (f : NullFlag W x z)
    (hY : Y ≤ prevKernel z) (hx : x ∈ Y) (hd : finrank F Y = 3)
    (hw₀ : w₀ ∈ commonP Y) (hn₀ : w₀ ≠ 0)
    (hv : v ∈ nextKernel x) (he : zorn v w₀ ≠ 0)
    (hb : b₁ ∈ Y) (hn : b₁ ∉ Submodule.span F {x})
    (hc : ∀ b₂ ∈ Y, partner b₂ v ∈ prevKernel b₁) : False := by
  obtain ⟨t,ht,ht',htY⟩ := independent_third hd hx f.first.1 hb hn
  have hm := f.partner_in (hY ht) hv
  have hn' : partner t v ≠ 0 := by
    intro hz
    have hv' : v ≠ 0 := by
      intro h
      apply he
      rw [h]
      exact map_zero (zornRight w₀)
    exact he (Pencil.product hv' (mem_prev.mpr (mem_next.mp hv)) f.first.1
      (mem_prev.mpr ((partner_eq_zero _ _).mp hz)) ht'
      (mem_prev.mpr (mem_P.mp hw₀ x hx)) (mem_prev.mpr (mem_P.mp hw₀ t ht)))
  have ht₁ := partner_mem ((prev_singular f.last.1) _ (hY ht)) v
  have ht₂ : partner t v ∈ commonP Y := by
    rw [mem_P_iff,← htY,sup_le_iff,sup_le_iff]
    simp only [Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨f.left hm,hc t ht⟩,ht₁⟩
  rw [commonP_three ((prev_singular f.last.1).restrict hY) hd.ge hw₀ hn₀] at ht₂
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ht₂
  exact he (span_nonzero_mem hr.symm hn' (partner_right ((next_singular f.first.1) _ hv) t))

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

omit [Infinite F] in
theorem kerZ (hv : v ∈ Z) : v ∈ cutBy c I := h.Zdef.ge hv

omit [Infinite F] in
theorem silent : x ∈ (evaluate b s).ker := ker_mono b h.sub h.six.silent

theorem outsideZ (hc : localRank c s = 7) : z ∉ Z := by
  intro hm
  have he := (h.flag.rankC h.six.law h.active.le).2.mp hc
  exact h.flag.last.1 (Submodule.mem_bot F |>.mp (h.pair.injective.le ⟨hm,he⟩))

theorem full_Z_match (hc : localRank c s = 7)
    (ht : 1 ≤ matchDim a c W (nextKernel x) s) :
    ∃ e ∈ multiplierSpace a c W Z s, projDim a W (lanes s e) = 3 := by
  obtain ⟨d,hd,hn⟩ := exists_nonzero_of_dim ht
  have hh := Submodule.eq_of_le_of_finrank_le (Submodule.map_mono h.right (f := evaluate c s))
    (by
      change projDim c (nextKernel x) s ≤ projDim c Z s
      have := h.Cdim
      rw [h.pair.dim]
      omega)
  have hd' := Fits.from_match hd hh.ge
  exact ⟨d,hd',h.pair.full hd' hn⟩

theorem normal_line (hc : localRank c s = 7) (ho : o ∉ s) (he : I = insert o s)
    (hd : d ∈ multiplierSpace a b W (prevKernel z) s)
    (ht : projDim a W (lanes s d) = 2)
    (hC : e ∈ multiplierSpace a c W Z s) (hf : projDim a W (lanes s e) = 3)
    (hw : w₀ ∈ W ⊓ (evaluate a (lanes s d)).ker) (hn : w₀ ≠ 0) :
    normal (a o) ∈ Submodule.span F {w₀} := by
  let U := shortened b (prevKernel z) s (lanes s d)
  have hu : U ≤ prevKernel z := short_le _ _ _ _
  have hus := (prev_singular h.flag.last.1).restrict hu
  have hdu : finrank F U = 3 :=
    (h.flag.B_short_exact h.six.law h.active.le h.silent hd).trans (by omega)
  have hw' : w₀ ∈ commonP U :=
    mem_P.mpr fun _ hy => ker_of_support h.six.law h.active.le hw hy.2
  obtain ⟨v,hv,he'⟩ := fit_exists hC hw.1
  have hvn := fit_nonzero hw.1 hn he' ((h.flag.dim.trans hf.symm).le)
  have hnv : v ∉ commonN U := by
    rw [commonN_three hus hdu.ge (mem_N_iff.mpr hu) h.flag.last.1]
    intro hm
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
    exact h.outsideZ hc (span_nonzero_mem hr.symm hvn hv)
  have hdis (u : Vec 8 F) (hu : u ∈ U) (i : Labels) (hi : i ∈ s) :
      b i u = 0 ∨ c i v = 0 := by
    by_cases hg : i ∈ lanes s d
    · right
      rw [fits_iff.mp he' i hi,mem_evaluate_ker.mp hw.2 i hg,mul_zero]
    exact Or.inl ((mem_short.mp hu).2 i hi hg)
  have hh := (cross_cut h.six.law ho he (cutBy_mem.mp (h.kerZ hv))
    (h.pair.right _ hv) hus hnv hdis).1
  rwa [commonP_three hus hdu.ge hw' hn] at hh

theorem twelve_seven_no_C (hn : s.card = 12) (hc : localRank c s = 7) :
    matchDim a c W (nextKernel x) s = 0 := by
  by_contra! hne
  obtain ⟨e,he,he₃⟩ := h.full_Z_match hc (Nat.pos_of_ne_zero hne)
  obtain ⟨d,hd,hd₂⟩ := h.flag.B_two h.six.law h.active h.silent (h.twelve_options hn).1
  obtain ⟨o,ho,hi⟩ := has_omission h.sub (by rw [h.six.card,hn])
  have hm := projDim_add a W (lanes s d)
  rw [hd₂,h.flag.dim] at hm
  obtain ⟨w₀,hw₀,hn₀⟩ := exists_nonzero_of_dim (W := W ⊓ (evaluate a (lanes s d)).ker) (by omega)
  have hno := h.normal_line hc ho hi hd hd₂ he he₃ hw₀ hn₀
  let U := shortened b (prevKernel z) s (lanes s d)
  have hu : U ≤ prevKernel z := short_le _ _ _ _
  have hx : x ∈ U := ker_short (h.flag.fourB h.six.law h.active.le) _ h.silent
  have hdu : finrank F U = 3 :=
    (h.flag.B_short_exact h.six.law h.active.le h.silent hd).trans (by omega)
  have hw' : w₀ ∈ commonP U :=
    mem_P.mpr fun _ hy => ker_of_support h.six.law h.active.le hw₀ hy.2
  obtain ⟨v,hv,hv₀⟩ := h.flag.Z_separates h.right h.pair.dimZ (h.outsideZ hc) hw₀.1 hn₀
  obtain ⟨w,hw,hwv⟩ := fit_onto he (h.pair.dim.le.trans he₃.ge) hv
  obtain ⟨u,hu',hwu⟩ := fit_exists hd hw
  have hbu := hwu.short hu'
  have hnu : u ∉ Submodule.span F {x} := by
    intro hh
    have hu₁ := hwu.ker.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr h.silent hh)
    have hl := line_eq_of_one hw₀ hn₀ (by omega)
    have hw₁ : w ∈ Submodule.span F {w₀} := hl.le ⟨hw,hu₁⟩
    have hw₂ : w₀ ∈ nextKernel v := by
      have hs (i : Labels) (hi' : i ∈ s) (hai : a i w₀ = 0) : c i v = 0 := by
        obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hw₁
        rw [fits_iff.mp hwv i hi',← hr,map_smul,hai,smul_zero,mul_zero]
      have hdh (b₂ : Vec 8 F) (hb₂ : b₂ ∈ U) (i : Labels) (hi' : i ∈ s) :
          b i b₂ = 0 ∨ c i v = 0 := by
        by_cases hg : i ∈ lanes s d
        · exact Or.inr (hs i hi' (mem_evaluate_ker.mp hw₀.2 i hg))
        exact Or.inl ((mem_short.mp hb₂).2 i hi' hg)
      have hvn : v ∉ commonN U := by
        rw [commonN_three ((prev_singular h.flag.last.1).restrict hu) hdu.ge
          (mem_N_iff.mpr hu) h.flag.last.1]
        intro hc'
        obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hc'
        exact hv₀ (by rw [← hr,zorn_smul_left,mem_next.mp (h.flag.right hw₀.1),smul_zero])
      have hn' := cross_cut h.six.law ho hi (cutBy_mem.mp (h.kerZ hv)) (h.pair.right _ hv)
        ((prev_singular h.flag.last.1).restrict hu) hvn hdh
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hno
      exact span_nonzero_mem hr.symm hn'.2.2 hn'.2.1
    exact hv₀ hw₂
  apply h.flag.no_cross hu hx hdu hw' hn₀ (h.right hv) hv₀ hbu hnu
  intro b₂ hb₂
  obtain ⟨t,ht,htb⟩ := fit_inverse hd (h.flag.B_short_rank h.six.law h.active.le h.silent _) hb₂
  obtain ⟨v',hv',htv⟩ := fit_exists he ht
  have hh := h.six.law.cross_difference ho hi (cutBy_mem.mp (h.kerZ hv))
    (cutBy_mem.mp (h.kerZ hv')) (htb.cross hwu htv hwv)
  have hnorm : normal (a o) ∈ prevKernel u :=
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (mem_P.mp hw' _ hbu))) hno
  have h₁ : partner b₂ v - partner u v' ∈ prevKernel u := by
    rw [hh]
    exact Submodule.smul_mem _ _ hnorm
  have h₂ := partner_mem ((prev_singular h.flag.last.1) _ hu') v'
  simpa using (prevKernel u).add_mem h₁ h₂

theorem twelve_B_three_seven (hn : s.card = 12) (hc : localRank c s = 7) :
    matchDim a b W (prevKernel z) s = 3 := by
  have := h.twelve_seven_no_C hn hc
  have := h.lower
  have := h.Bmax
  omega

end SixCut

end
end OctonionRank.RankTwenty

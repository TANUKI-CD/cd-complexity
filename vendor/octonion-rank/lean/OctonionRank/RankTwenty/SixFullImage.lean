module

public import OctonionRank.RankTwenty.SixFullCore

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem product_sum_diff (v v' w w' : Vec 8 F) :
    zorn (v+v') (w+w') + zorn (v-v') (w-w') = (2:F) • (zorn v w + zorn v' w') := by
  rw [show zorn (v-v') (w-w') = zorn v (w-w') - zorn v' (w-w') from
      map_sub (zornRight (w-w')) _ _,show zorn v (w-w') = zorn v w - zorn v w' from
      map_sub (zornLeft v) _ _,show zorn v' (w-w') = zorn v' w - zorn v' w' from
      map_sub (zornLeft v') _ _,zorn_add_left,zorn_add_right,zorn_add_right,two_smul]
  abel

theorem Law.agree_pair (h : Law a b c) (hw : supp a w ⊆ s) (hv : supp c v ⊆ s)
    (hf : Fits a c d w v) (hh : Fits a c d w' v') : partner v' w = partner v w' := by
  apply polar_ext
  intro u
  rw [← cyc_partner_polar,← cyc_partner_polar,cyc_rot,cyc_rot v',
    cyc_rot u,cyc_rot v,h.trimC hv]
  rw [h.trim w u v' s (fun _ hn => Or.inl (notMem_supp.mp (fun hm => hn (hw hm)))),weighted_eval]
  apply Finset.sum_congr rfl
  intro i hi
  rw [fits_iff.mp hf i hi,fits_iff.mp hh i hi]
  ring

theorem partner_sum_right (v w w' : Vec 8 F) :
    partner v (w+w') = partner v w + partner v w' :=
  map_add (zornConjugateLinear.comp (zornLeft v)) w w'

theorem partner_diff_right (v w w' : Vec 8 F) :
    partner v (w-w') = partner v w - partner v w' :=
  map_sub (zornConjugateLinear.comp (zornLeft v)) w w'

theorem NullFlag.partner_line (f : NullFlag W x z)
    (hh : ∀ w ∈ W, partner v w ∈ Submodule.span F {x}) : v ∈ nextKernel x := by
  obtain ⟨g,hg⟩ := exists_polar_eq_one f.first.1
  obtain ⟨P,hp,hd,hz⟩ := cut_space (d := 2) W f.dim.ge (cycForm g v)
  have ht : Pencil P := ⟨f.sing.restrict hp,hd⟩
  have hv : v ∈ commonP P := by
    apply mem_P.mpr
    intro w hw
    obtain ⟨t,he⟩ := Submodule.mem_span_singleton.mp (hh w (hp hw))
    have hf := hz _ hw
    rw [cycForm_apply,cyc_partner_polar,← he,zornPolar_smul_left,hg,mul_one] at hf
    exact (partner_eq_zero v w).mp (by rw [← he,hf,zero_smul])
  exact ht.incident (mem_N_iff.mpr (hp.trans f.left)) hv

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem agree_line (hw : w ∈ W) (hv : v ∈ Z) (hf : Fits a c d w v)
    (hh : Fits a c d w' v') (hn : zorn v w ≠ 0) : partner v' w ∈ Submodule.span F {x} := by
  have he := h.six.law.agree_pair ((supp_subset hw).trans h.active.le)
    ((supp_subset hv).trans h.Z_full.le) hf hh
  by_contra hm
  have hv' : v ≠ 0 := fun h => hn (by rw [h]; exact map_zero (zornRight w))
  have h₁ : partner v' w ∈ prevKernel v := by rw [he]; exact partner_mem (next_singular h.flag.first.1 v (h.right hv)) _
  exact hn (Pencil.product hv' (h.right hv) h.flag.first.1 h₁ hm
    (h.flag.left hw) (partner_right (h.flag.sing _ hw) _))

variable (r : FullFit a c W Z s d)
include r


theorem agree_all (hh : Fits a c d w' v') : v' ∈ nextKernel x := by
  obtain ⟨t,ht,q,hq,hf,hne⟩ := h.full_diagonal r
  have hm := h.agree_line ht hq hf hh hne
  apply h.flag.partner_line
  intro w hw
  obtain ⟨v,hv,hg⟩ := fit_exists r.mem hw
  by_cases he : zorn v w = 0
  · by_cases hs : zorn (v+q) (w+t) = 0
    · have hd : zorn (v-q) (w-t) ≠ 0 := by
        intro hd
        have hp := product_sum_diff v q w t
        rw [he,hs,hd,zero_add,zero_add,eq_comm] at hp
        exact (smul_ne_zero h.six.two hne) hp
      have hl := h.agree_line (W.sub_mem hw ht) (Z.sub_mem hv hq) (hg.sub hf) hh hd
      rw [partner_diff_right] at hl
      simpa using Submodule.add_mem _ hl hm
    have hl := h.agree_line (W.add_mem hw ht) (Z.add_mem hv hq) (hg.add hf) hh hs
    rw [partner_sum_right] at hl
    simpa using Submodule.sub_mem _ hl hm
  exact h.agree_line hw hv hg hh he


end SixCut

end
end OctonionRank.RankTwenty

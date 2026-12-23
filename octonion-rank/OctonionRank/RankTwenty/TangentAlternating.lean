module

public import OctonionRank.RankTwenty.FourSimple

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem partner_surj_right (hx : Point x) (hz : z ∈ nextKernel x) :
    ∃ p, partner p x = z := by
  have hr : (partnerR x).range = nextKernel x := by
    have hh := (partnerR x).finrank_range_add_finrank_ker
    have hk : (partnerR x).ker = prevKernel x := by
      ext p
      rw [mem_ker,partnerR_apply,partner_eq_zero,mem_prev,mem_next]
    rw [hk,prev_dim hx,finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [next_dim hx]; omega)
    rintro _ ⟨p,rfl⟩
    exact partner_right hx.2 p
  exact hr.ge hz

theorem tangent_square (hu : u ∈ tangent x) (p : Vec 8 F) :
    cyc p u (partner p x) = 0 := by
  rw [cyc_polar,partner,zornConjugate_involutive,zorn_polar_adjoint,zorn_conjugate_left,
    zornPolar_smul_right,zornPolar_symm,mem_tangent.mp hu,mul_zero]

theorem tangent_alternating (hu : u ∈ tangent x) (p q : Vec 8 F) :
    cyc p u (partner q x) + cyc q u (partner p x) = 0 := by
  have hh := tangent_square hu (p+q)
  rw [partner_add,cyc_add_left,← cycForm_apply,← cycForm_apply q,
    map_add,map_add,cycForm_apply,cycForm_apply,cycForm_apply,cycForm_apply,
    tangent_square hu,tangent_square hu,zero_add,add_zero] at hh
  exact hh

theorem tangent_pair (hx : Point x) (hz : z ≠ 0) (hv : v ∈ nextKernel x)
    (hn : v ∉ Submodule.span F {z}) (hp : partner p x = z) :
    ∃ u ∈ tangent x, cyc p u v ≠ 0 := by
  by_contra! hh
  have h₁ : partner v p ∈ Submodule.span F {x} := by
    rw [← perp_perp (Submodule.span F {x})]
    apply partner_orth
    intro u hu
    rw [← cyc_rot p,hh u hu]
  have h₂ : partner v p = 0 := by
    by_contra he
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h₁
    have ht' : t ≠ 0 := fun hh' => he (by rw [← ht,hh',zero_smul])
    have hh' : partner p (partner v p) = zornNorm p • v := by
      rw [partner,partner,zorn_conjugate_product v p,zorn_left_conjugate]
      exact (map_smul zornConjugateLinear _ _).trans
        (congrArg (fun v => zornNorm p • v) (zornConjugate_involutive v))
    rw [← ht,← partnerL_apply,map_smul,partnerL_apply,hp] at hh'
    exact hn (span_nonzero_mem hh' (smul_ne_zero ht' hz)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)))
  have hv' : v ≠ 0 := by
    intro he
    exact hn (by rw [he]; exact Submodule.zero_mem _)
  have hm := partner_center ⟨hv',next_singular hx.1 _ hv⟩ ((partner_eq_zero _ _).mp h₂)
    (mem_prev.mpr (mem_next.mp hv))
  rw [hp] at hm
  exact hn (span_nonzero_mem (Submodule.mem_span_singleton.mp hm).choose_spec.symm hz
    (Submodule.mem_span_singleton_self _))


end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.TripleForm

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


namespace Triality
variable {S W U V : Space F} {A B C L M : Map8 F}
  {x y z r u v w p q : Vec 8 F} {i : Labels} {a b c : Factors F} {t : F}

variable {D H J : Bil8 F}

theorem outside_two (hd : finrank F S = 3) (hr : r ∈ S) (hn : r ≠ 0) :
    ∃ u ∈ S, u ∉ Submodule.span F {r} ∧
      ∃ v ∈ S, ∀ t : F, v + t • u ∉ Submodule.span F {r} := by
  let P := Submodule.span F {r}
  have hp : P ≤ S := (Submodule.span_singleton_le_iff_mem _ _).mpr hr
  have hp' : finrank F P = 1 := finrank_span_singleton hn
  obtain ⟨u,hu,hu'⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne hp (by intro he; rw [he,hd] at hp'; omega))
  have hq := sup_le hp ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
  obtain ⟨v,hv,hv'⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne hq (by
      intro he
      have hh := span_grow hu'
      rw [he,hd,hp'] at hh
      omega))
  refine ⟨u,hu,hu',v,hv,fun t ht => hv' ?_⟩
  have hm : t • u ∈ Submodule.span F {u} := Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  exact (show v ∈ P ⊔ Submodule.span F {u} from by
    simpa using (P ⊔ Submodule.span F {u}).sub_mem (Submodule.mem_sup_left ht)
      (Submodule.mem_sup_right hm))

theorem root2 [IsAlgClosed F] (a b c : F) (ha : a ≠ 0) :
    ∃ t : F, c + t * b + t * (b + t * a) = 0 := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - a*c) (by decide : 0 < 2)
  refine ⟨(s-b)/a,?_⟩
  field_simp
  linear_combination hs

namespace Binary
variable (h : Binary S r D)
include h

theorem not_line (hu : u ∈ S) (hv : v ∈ S) (he : D u v ≠ 0) :
    u ∉ Submodule.span F {r} := fun hh => he ((h.radical hu).mpr hh v hv)

theorem isotropic [IsAlgClosed F] (hd : finrank F S = 3) (hr : r ∈ S) (hn : r ≠ 0) :
    ∃ u ∈ S, u ∉ Submodule.span F {r} ∧ D u u = 0 := by
  obtain ⟨u,hu,hu',v,hv,hv'⟩ := outside_two hd hr hn
  by_cases he : D u u = 0
  · exact ⟨u,hu,hu',he⟩
  obtain ⟨t,ht⟩ := root2 (D u u) (D u v) (D v v) he
  refine ⟨_,S.add_mem hv (S.smul_mem t hu),hv' t,?_⟩
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h.symm hv hu]
  exact ht

theorem split [IsAlgClosed F] (h₂ : (2:F) ≠ 0) (hd : finrank F S = 3)
    (hr : r ∈ S) (hn : r ≠ 0) :
    ∃ u ∈ S, ∃ v ∈ S, D u u = 0 ∧ D v v = 0 ∧ D u v ≠ 0 := by
  obtain ⟨u,hu,hu',he⟩ := h.isotropic hd hr hn
  have hh := mt (h.radical hu).mp hu'
  push Not at hh
  obtain ⟨v,hv,hv'⟩ := hh
  let t := -D v v / (2 * D u v)
  refine ⟨_,hu,_,S.add_mem hv (S.smul_mem t hu),he,?_,?_⟩
  · simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h.symm hv hu,he]
    have ht : t * (2 * D u v) = -D v v := div_mul_cancel₀ _ (mul_ne_zero h₂ hv')
    linear_combination ht
  · rw [map_add,map_smul,he,smul_zero,add_zero]
    exact hv'

end Binary

end Triality

end
end OctonionRank.RankTwenty.Hilbert

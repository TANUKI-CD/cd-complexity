module

public import OctonionRank.RankTwenty.ConeQuadric

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ}
  {x z a b c u v w : Vec 8 F} {W : Space F}
  {o : X} {g h' k : Γ} {f : X → F} {p q r : X → Vec 8 F}

variable {t : F} {l : Vec 8 F} {A D : Three → Vec 8 F}

variable {L : TensorSquare F (Vec 8 F)}

theorem wedge_ker (ha : a ≠ 0) : (wedge F a).ker = Submodule.span F {a} := by
  apply le_antisymm
  · intro b hb
    have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hb) (zornPolarForm.flip (normal a))
    rw [wedge_apply,LinearMap.zero_apply] at h
    change zornPolar a (normal a) • b - _ = _ at h
    rw [normal_one ha,one_smul,sub_eq_zero] at h
    exact Submodule.mem_span_singleton.mpr ⟨_,h.symm⟩
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (wedge_same _ _))

theorem plane_dim (hw : finrank F W = 3) (ha : a ≠ 0) (ham : a ∈ W) :
    finrank F (W.map (wedge F a)) = 2 := by
  have hl : (wedge F a).ker ≤ W := by
    rw [wedge_ker ha]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr ham
  have h := dim_map_of_le _ hl
  rw [wedge_ker ha,finrank_span_singleton ha,hw] at h
  omega

theorem extend_two (hw : finrank F W = 3) (ha : a ≠ 0) (ham : a ∈ W) (hb : b ∈ W)
    (he : wedge F a b ≠ 0) : ∃ A, BasisOn W A ∧ A 0 = a ∧ A 1 = b := by
  let P := Submodule.span F {a} ⊔ Submodule.span F {b}
  have hn : b ∉ Submodule.span F {a} := by rwa [← wedge_ker ha,LinearMap.mem_ker]
  have hd : finrank F P = 2 := by rw [show P = _ from rfl,span_grow hn,finrank_span_singleton ha]
  have hl : ¬ W ≤ P := fun h => by have := Submodule.finrank_mono h; omega
  obtain ⟨c,hc,hc'⟩ := Set.not_subset.mp hl
  let e : Three → Vec 8 F := ![a,b,c]
  have hi : LinearIndependent F e := by
    apply Fintype.linearIndependent_iff.mpr
    intro l hy
    rw [Fin.sum_univ_three] at hy
    change l 0 • a + l 1 • b + l 2 • c = 0 at hy
    have h₂ : l 2 = 0 := by
      by_contra h
      apply hc'
      apply span_nonzero_mem (u := l 2 • c) rfl (smul_ne_zero h (fun he' => hc' (he' ▸ P.zero_mem)))
      rw [eq_neg_of_add_eq_zero_right hy]
      exact P.neg_mem (P.add_mem (P.smul_mem _ (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self _))) (P.smul_mem _ (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _))))
    rw [h₂,zero_smul,add_zero] at hy
    have h₁ := congrArg (wedge F a) hy
    rw [map_add,map_smul,map_smul,wedge_same,smul_zero,zero_add,map_zero] at h₁
    have h₁' := (smul_eq_zero.mp h₁).resolve_right he
    rw [h₁',zero_smul,add_zero] at hy
    have h₀ := (smul_eq_zero.mp hy).resolve_right ha
    intro i
    fin_cases i
    · exact h₀
    · exact h₁'
    exact h₂
  refine ⟨e,⟨fun i => ?_,hi⟩,rfl,rfl⟩
  fin_cases i
  · exact ham
  · exact hb
  exact hc

theorem basis_for (n : NullFlag W x z) (ha : a ≠ 0) (ham : a ∈ W)
    (hl : L ≠ 0) (hm : L ∈ W.map (wedge F a)) :
    ∃ A, BasisOn W A ∧ A 0 = a ∧ plucker F A = L ∧ turn x A = z := by
  obtain ⟨b,hb,rfl⟩ := hm
  obtain ⟨A,hA,h₀,h₁⟩ := extend_two n.dim ha ham hb hl
  obtain ⟨D,hD,hD₀,hD₁,hd⟩ := rescale_last n hA
  exact ⟨D,hD,hD₀.trans h₀,by rw [plucker,hD₀,hD₁,h₀,h₁],hd⟩

end Triality

end
end OctonionRank.RankTwenty.Hilbert

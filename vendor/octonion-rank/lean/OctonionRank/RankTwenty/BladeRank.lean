module

public import OctonionRank.RankTwenty.Blade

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

structure BasisOn (U : Submodule F E) (e : Three → E) : Prop where
  mem : ∀ i, e i ∈ U
  independent : LinearIndependent F e

theorem BasisOn.span [FiniteDimensional F E] {U : Submodule F E} {e : Three → E} (ha : BasisOn U e)
    (hd : finrank F U = 3) : Submodule.span F (Set.range e) = U :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr ha.mem))
    ((finrank_span_eq_card ha.independent).trans ((Fintype.card_fin 3).trans hd.symm))

def productMap (A : Three → Vec 8 F) := blade (A 0) (A 1) (A 2)

variable (n : NullFlag W x z) (h : BasisOn W A)
include n h

theorem blade_image (v : Vec 8 F) : productMap A v ∈ Submodule.span F {z} := by
  rw [← n.lineC,mem_P_iff,← h.span n.dim]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change A i ∈ nextKernel (productMap A v)
  rw [mem_next,← mem_prev,productMap]
  fin_cases i
  · exact blade_first_mem (n.sing _ (h.mem _))
  · rw [blade_middle n.sing (h.mem 0) (h.mem 1)]
    exact Submodule.neg_mem _ (blade_first_mem (n.sing _ (h.mem _)))
  · rw [blade_end n.sing (h.mem 1) (h.mem 2),blade_middle n.sing (h.mem 0) (h.mem 2),neg_neg]
    exact blade_first_mem (n.sing _ (h.mem _))

theorem blade_kill (hv : zornPolar x v = 0) : productMap A v = 0 := by
  have he : partner (partner (A 2) v) (A 1) ∈ Submodule.span F {x} := by
    apply partner_center n.first _ (n.left (h.mem 1))
    rw [← partner_eq_zero,nested_pair (mem_next.mpr (mem_prev.mp (n.left (h.mem 2)))),hv,zero_smul]
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp he
  rw [productMap,blade_apply,← ht,← partnerL_apply,map_smul,partnerL_apply,
    (partner_eq_zero _ _).mpr (mem_next.mpr (mem_prev.mp (n.left (h.mem 0)))),smul_zero]

theorem blade_nonzero (hv : zornPolar x v = 1) : productMap A v ≠ 0 := by
  let c := partner (A 2) v
  let b := partner c (A 1)
  have he : partner x c = A 2 := by
    rw [show c = _ from rfl,nested_pair (mem_next.mpr (mem_prev.mp (n.left (h.mem 2)))),hv,one_smul]
  have hc : c ∈ prevKernel (A 2) := partner_mem (n.sing _ (h.mem 2)) _
  have hb : b ≠ 0 := by
    intro hh
    have ht := partner_center (show Point (A 1) from
      ⟨h.independent.ne_zero _,n.sing _ (h.mem _)⟩)
      (mem_next.mpr (mem_prev.mp (n.left (h.mem 1)))) (mem_prev.mpr
        (mem_next.mp ((partner_eq_zero _ _).mp hh)))
    rw [he] at ht
    exact h.independent.notMem_span 2 ((Submodule.span_mono (Set.singleton_subset_iff.mpr
      (show A 1 ∈ A '' {2}ᶜ from ⟨1,by decide,rfl⟩))) ht)
  intro hz
  have hm : b ∈ Submodule.span F {x} := by
    rw [← n.lineB,mem_N_iff,← h.span n.dim]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change A i ∈ prevKernel b
    rw [mem_prev,← mem_next]
    fin_cases i
    · exact (partner_eq_zero _ _).mp hz
    · exact partner_right (n.sing _ (h.mem 1)) c
    · dsimp only [b,c]
      rw [commuteR n.sing (h.mem 2) (h.mem 1)]
      exact Submodule.neg_mem _ (partner_right (n.sing _ (h.mem 2)) _)
  have hc' := span_nonzero_mem (Submodule.mem_span_singleton.mp hm).choose_spec.symm hb
    (partner_mem (prev_singular (h.independent.ne_zero 2) _ hc) (A 1))
  exact h.independent.ne_zero 2 (he.symm.trans ((partner_eq_zero _ _).mpr
    (mem_next.mpr (mem_prev.mp hc'))))

end Triality

end
end OctonionRank.RankTwenty.Hilbert

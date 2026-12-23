module

public import OctonionRank.RankTwenty.WedgeCharacter

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ τ : Type*}
  {a a' : ρ → E} {b b' : ρ → V} {c : τ → V}
  {p : E →ₗ[F] V →ₗ[F] F} {U : Submodule F E} {P Q : Submodule F V}

def pairMap (p : E →ₗ[F] V →ₗ[F] F) (a : ρ → E) : V →ₗ[F] (ρ → F) :=
  LinearMap.pi fun i => p (a i)

theorem pairMap_apply (p : E →ₗ[F] V →ₗ[F] F) (a : ρ → E) (v : V) (i : ρ) :
    pairMap p a v i = p (a i) v := rfl

structure PerfectMod (p : E →ₗ[F] V →ₗ[F] F)
    (U : Submodule F E) (P Q : Submodule F V) : Prop where
  dim : finrank F P = finrank F U + finrank F Q
  kernel : ∀ v, v ∈ P ∧ (∀ u ∈ U, p u v = 0) ↔ v ∈ Q

variable [DecidableEq ρ]

structure PairedBasis (p : E →ₗ[F] V →ₗ[F] F) (P : Submodule F V) (a : ρ → E) (b : ρ → V) : Prop where
  mem : ∀ i, b i ∈ P
  dual : DualTo (pairMap p a) b

namespace PerfectMod
variable (h : PerfectMod p U P Q)
include h

theorem le : Q ≤ P := fun v hv => ((h.kernel v).mpr hv).1

omit [DecidableEq ρ] in
theorem null (ha : Submodule.span F (Set.range a) = U) :
    P ⊓ (pairMap p a).ker = Q := by
  ext v
  rw [Submodule.mem_inf,LinearMap.mem_ker,← h.kernel,← ha]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro he u hu
    have hl : Submodule.span F (Set.range a) ≤ (p.flip v).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun he i
    exact hl hu
  intro he
  exact funext fun i => he _ (Submodule.subset_span (Set.mem_range_self _))

variable [Fintype ρ]

theorem basis [FiniteDimensional F V] (ha : Submodule.span F (Set.range a) = U)
    (hi : LinearIndependent F a) : ∃ b, PairedBasis p P a b := by
  have hh := sub_rank (pairMap p a) P
  rw [h.null ha,h.dim,← ha,finrank_span_eq_card hi] at hh
  have he : P.map (pairMap p a) = ⊤ :=
    Submodule.eq_of_le_of_finrank_le le_top (by
      rw [finrank_top,finrank_fintype_fun_eq_card]; omega)
  have ht (j : ρ) : Pi.single j 1 ∈ P.map (pairMap p a) := by rw [he]; trivial
  choose b hb hz using fun j => Submodule.mem_map.mp (ht j)
  exact ⟨b,hb,hz⟩

theorem attach [Fintype τ] [FiniteDimensional F V]
    (ha : Submodule.span F (Set.range a) = U) (hi : LinearIndependent F a)
    (hc : Submodule.span F (Set.range c) = Q) (hj : LinearIndependent F c)
    (hb : PairedBasis p P a b) :
    LinearIndependent F (Sum.elim c b) ∧ Submodule.span F (Set.range (Sum.elim c b)) = P := by
  have hd : Disjoint (Submodule.span F (Set.range c)) (Submodule.span F (Set.range b)) := by
    rw [hc]
    apply disjoint_iff.mpr
    apply eq_bot_iff.mpr
    intro v hv
    have hz : pairMap p a v = 0 := (show v ∈ P ⊓ (pairMap p a).ker from h.null ha ▸ hv.1).2
    have he := hb.dual.reconstruct hv.2
    rw [hz] at he
    simpa using he.symm
  have hi' := hj.sum_type hb.dual.independent hd
  refine ⟨hi',Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact h.le (hc ▸ Submodule.subset_span (Set.mem_range_self (f := c) i))
    | inr i => exact hb.mem _
  rw [finrank_span_eq_card hi',Fintype.card_sum,h.dim,← ha,← hc,finrank_span_eq_card hi,
    finrank_span_eq_card hj,add_comm]

end PerfectMod

end
end OctonionRank.RankTwenty.Hilbert

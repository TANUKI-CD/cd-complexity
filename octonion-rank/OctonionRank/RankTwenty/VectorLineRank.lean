module

public import OctonionRank.RankTwenty.TripleProduct

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ι : Type*} {B : Cone F (Degrees ι) X σ} {r s : ℕ}
  {U : X → Submodule F E} {P : X → Submodule F V} {g d : Degrees ι}
  {p : X → E →ₗ[F] V}
variable [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F]
  [FiniteDimensional F E] [FiniteDimensional F V]

theorem Family.rank_line (hu : Family B U (s+1)) (hb : B.Complete)
    (hp : RegularMap B U d p) (hP : HasLines B P (fun _ : Unit => g))
    (hm : ∀ y, images U p y = P y) :
    Family B (nulls U p) s ∧ (fibers B U).chi =
      twist (t (g-d)) B.polyIndex + (fibers B (nulls U p)).chi := by
  have hh (y : X) : finrank F (images U p y) = 1 := by rw [hm,hP.dim,Fintype.card_unit]
  refine ⟨hu.kernel hp ?_,?_⟩
  · intro y
    have he := sub_rank (p y) (U y)
    change finrank F (images U p y) + finrank F (nulls U p y) = _ at he
    rw [hh,hu.dim] at he
    omega
  have he := hu.rank hb hp hh
  rw [funext hm,hP.chi hb,Fintype.sum_unique,← twist_mul,← t_add,neg_add_eq_sub] at he
  exact he.symm

omit [Finite σ] [IsAlgClosed F] [Finite ι] [DecidableEq ι] [FiniteDimensional F E]
    [FiniteDimensional F V] in
theorem nulls_subset (U : X → Submodule F E) (p : X → E →ₗ[F] V) (y : X) :
    nulls U p y ≤ U y := inf_le_left

end
end OctonionRank.RankTwenty.Hilbert

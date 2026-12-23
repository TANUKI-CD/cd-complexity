module

public import OctonionRank.RankTwenty.WedgeFlag
public import OctonionRank.RankTwenty.WedgeSum

@[expose] public section

namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter Hilbert.System
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}
variable {U W : X → Submodule F E} {A : X → Submodule F V} {r s : ℕ}


variable {τ : Type*} {q : ρ → ℤ} {D : ρ → Degrees ι} {a b : X → ρ → E} {G : Finset ρ} {j : ρ}
variable [Finite ι] [Finite σ] [IsAlgClosed F] [FiniteDimensional F E]

def wedges (F E : Type*) [Field F] [AddCommGroup E] [Module F E] :
    Submodule F (TensorSquare F E) :=
  Submodule.span F (Set.range (fun v : E × E => wedge F v.1 v.2))

variable [LinearOrder ρ] [Fintype ρ]

omit [FiniteDimensional F E] [IsAlgClosed F] [Fintype ρ] in
theorem full_wedges {c : ρ → E} (hc : Submodule.span F (Set.range c) = ⊤) :
    Submodule.span F (Set.range (wedgeFrame F c)) = wedges F E := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨(c i.val.1,c i.val.2),rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u,v⟩,rfl⟩
  have hh (v : E) : v ∈ part F c Set.univ := by rw [part_univ,hc]; trivial
  apply bilinear_part (hh u) (hh v)
  intro i _ j _
  exact wedge_part (a := c) (i := i) (j := j) Set.univ (part_univ _ _).le (by simp)

omit [IsAlgClosed F] in
theorem wedges_dim (he : finrank F E = Fintype.card ρ) :
    finrank F (wedges F E) = Fintype.card (PairLT ρ) := by
  let b := (finBasisOfFinrankEq F E he).reindex (Fintype.equivFin ρ).symm
  rw [← full_wedges b.span_eq,finrank_span_eq_card (wedge_independent b.linearIndependent)]

theorem Filtered.squares (p : Filtered B q D a) (hb : B.Complete)
    (he : finrank F E = Fintype.card ρ) :
    ∑ j, (project B.polyIndex (t (D j)))^2 = Fintype.card ρ := by
  have hx (y : X) : Submodule.span F (Set.range (a y)) = ⊤ :=
    Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,he,finrank_span_eq_card (p.independent y)])
  have h := p.wedge.constant hb (wedges F E) (fun y => full_wedges (hx y)) (wedges_dim he)
  have hg := p.full hb he
  rw [map_sum] at hg h
  simp only [pairDegree,t_add,map_mul] at h
  have ha := ordered_square (fun j => project B.polyIndex (t (D j)))
  have ht : (Fintype.card ρ : Output B.polyIndex)^2 =
      2*Fintype.card (PairLT ρ) + Fintype.card ρ := by
    simpa only [Nat.cast_pow, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : Output B.polyIndex)) (ordered_card ρ)
  rw [hg,h,ht] at ha
  exact (add_left_cancel ha).symm

end
end OctonionRank.RankTwenty.Hilbert

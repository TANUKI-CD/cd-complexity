module

public import OctonionRank.RankTwenty.MapRows

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A : X → Three → Vec 8 F} {L M : X → Map8 F} {e : Degrees ι}
open CyclicTest

theorem lines_mapped {H : Type*} [AddCommGroup H] [Module F H]
    {U : X → Submodule F E} {P : X → Submodule F H} {d : ρ → Degrees ι}
    [Finite ρ] (h : HasLines B U d) (f : E →ₗ[F] H) (hi : Function.Injective f)
    (he : ∀ t, (U t).map f = P t) : HasLines B P d := by
  have hh := h.image (regularMap_const B U f) (fun _ => hi.injOn) (P := P) he
  simpa only [add_zero] using hh

theorem Volume.row_lines (h : Volume B W A p q x z u v w) :
    HasLines B (allMaps F A) (pairDegree (triple u v w)) := by
  have hw : HasLines B (fun t => skewPart F (A t)) (pairDegree (triple u v w)) :=
    ⟨_,_,h.filtered.wedge,rfl⟩
  exact lines_mapped (H := Row F) hw (skewMap F) (skew_injective F)
    (fun t => rows_eq (h.basis t).independent)

theorem pair_add (u v w : Γ) :
    (∑ i, t (pairDegree (triple u v w) i)) = t (u+v) + t (u+w) + t (v+w) := by
  have hh := mixed_sum u v w 0
  rw [mixedDegree,Fintype.sum_sum_type] at hh
  simp only [Sum.elim_inl,Sum.elim_inr,add_zero,three_sum,t_zero,one_mul] at hh
  simpa only [t_add] using add_right_cancel hh

end Triality

end
end OctonionRank.RankTwenty.Hilbert

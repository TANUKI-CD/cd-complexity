module

public import OctonionRank.RankTwenty.BladeFlag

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

variable {A D : X → Three → Vec 8 F} {a b c : X → Vec 8 F}

open CyclicTest

def transported (A : X → Three → Vec 8 F) (g : X → Vec 8 F →ₗ[F] Vec 8 F) :=
  fun t => g t ∘ A t

def nextPoint (q : X → Vec 8 F) (A : X → Three → Vec 8 F)
    (g : X → Vec 8 F →ₗ[F] Vec 8 F) := fun t => turn (q t) (transported A g t)

theorem next_det (hd : u+v+w=x+z) : u+d+(v+d)+(w+d)=z+nextX x d := by
  unfold nextX
  rw [show u+d+(v+d)+(w+d) = u+v+w+d+d+d by abel,hd]
  abel

namespace Volume
variable (h : Volume B W A p q x z u v w)
  {g : X → Vec 8 F →ₗ[F] Vec 8 F}
  (hg : RegularMap B W d g) (hi : ∀ t, Set.InjOn (g t) (W t : Set (Vec 8 F)))
include h hi

theorem moved_basis (t : X) : BasisOn (images W g t) (transported A g t) := by
  refine ⟨fun i => Submodule.mem_map_of_mem ((h.basis t).mem i),
    (h.basis t).independent.map_injOn (g t) ?_⟩
  rw [(h.basis t).span (h.flag t).dim]
  exact hi t

theorem moved_dim (t : X) : finrank F (images W g t) = 3 := by
  rw [images,← (h.basis t).span (h.flag t).dim,Submodule.map_span,← Set.range_comp]
  exact finrank_span_eq_card (h.moved_basis hi t).independent

include hg

theorem moved_flag : Filtered B steps (triple (u+d) (v+d) (w+d)) (transported A g) := by
  have he : triple (u+d) (v+d) (w+d) = fun i => triple u v w i + d := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  refine ⟨fun t => (h.moved_basis hi t).independent,fun o => ?_⟩
  obtain ⟨D,hD,ht⟩ := h.filtered.adapt o
  refine ⟨transported D g,fun i => hg ⟨hD i,?_⟩,ht.mono fun _ he => he.linear _⟩
  exact ht.mono fun t he => ((h.basis t).move he).mem i

variable (hl : ∀ t, images W g t ≤ prevKernel (q t))
include hl

theorem rotate :
    Volume B (images W g) (transported A g) q (nextPoint q A g)
      z (nextX x d) (u+d) (v+d) (w+d) := by
  have hn := fun t => turn_setup (h.flag t).last (h.moved_basis hi t) (hl t) (h.moved_dim hi t)
  have hf := h.moved_flag hg hi
  refine ⟨hn,h.moved_basis hi,fun _ => rfl,h.rq,fun o => ?_,next_det h.weight,hf⟩
  have hh := regular_turn (h.rq o) hn (h.moved_basis hi) hf
  rw [next_det h.weight,add_sub_cancel_left] at hh
  exact hh

theorem pair [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F] (hb : B.Complete) :
    Satisfies B.polyIndex (pairRelations x z u v w d (nextX x d)) := by
  apply (pair_iff h.weight).mpr
  apply h.geometry.pair hb h.weight (h.rotate hg hi hl).geometry
  rw [nextX,bundle_add,bundle_add,bundle_add,pow_succ,pow_two]
  simp only [mul_assoc]

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert

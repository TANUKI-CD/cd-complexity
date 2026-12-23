module

public import OctonionRank.RankTwenty.LeadingLift

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {φ : Y → X} {v : Y → E} {o : Y}
  {U : X → Submodule F E} {r : ℕ}

variable {g : Degrees ι} {u : X → E} {x : X} {S : Set X}

open Leading
variable {w : List (Degrees ι × ℕ)} {s : ℚ}
namespace Cone

variable [DecidableEq ι] [Finite ι] [Finite σ]

theorem index_poly (hb : B.Complete) : Poly B.polyIndex := (B.forms_fg.euler hb).poly

theorem dims (hb : B.Complete) :
    ∀ᶠ g in atTop, value B.polyIndex g = (finrank F (B.forms g) : ℚ) := by
  have h := (B.forms_fg.euler hb).agree
  simpa only [polyIndex,series_value,size,Int.cast_natCast] using h

theorem top_quadric [IsAlgClosed F] (h₂ : (2:F) ≠ 0) :
    Leading.Top (quadric F).polyIndex [(axis (),6)] 2 := by
  rw [show (2:ℚ)=1+1 by norm_num]
  apply size_shape F () 6 1 1 (index_poly (quadric_complete h₂))
  filter_upwards [dims (quadric_complete h₂)] with g hg
  have he : g () • axis () = g := by
    funext i
    cases i
    simp [axis]
  rw [hg,← he,Quad.dimension h₂]
  simp [twoSizes,axis]

theorem top_over [FiniteDimensional F E] [Finite α] [Infinite F]
    (hb : B.Complete) (hi : B.Irred) (hu : Family B U (r+1))
    (a : Basis α F E) (ht : Leading.Top B.polyIndex w s) :
    Leading.Top (B.over a U).polyIndex (grow w r) s := by
  have hq := over_complete hb a hu
  obtain ⟨h,hh⟩ := power_upper hb hi hu a
  apply top_grow F ht.positive (index_poly hq)
  filter_upwards [eventual_level (dims hq),eventually_gt_atTop (0:ℤ)] with m hm hm'
  apply ht.sandwich (g := m • h) _ (level_poly (index_poly hq) m)
  filter_upwards [hm,dims hb,tail_subst (dims hb) (-(m • h))] with g hg he hf
  rw [sub_neg_eq_add] at hf
  rw [he,level_value,hg,hf]
  constructor
  · exact_mod_cast power_lower hb hi hu a g hm'.ne'
  exact_mod_cast hh m g

end Cone

end
end OctonionRank.RankTwenty.Hilbert

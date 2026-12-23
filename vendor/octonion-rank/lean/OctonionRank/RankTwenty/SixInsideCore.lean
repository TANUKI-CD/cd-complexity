module

public import OctonionRank.RankTwenty.SixOutsideChoice

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {k l : Labels} {t p q : Vec 8 F}

variable {L : Fin 3 → Labels} {r : Fin 3 → Vec 8 F} {m n o : Fin 3}


abbrev BackOne (c b : Factors F) (Z : Space F) (y z : Vec 8 F) (s : LabelSet)
    (L : Fin 3 → Labels) (r : Fin 3 → Vec 8 F) (m n o : Fin 3) :=
  OneOutside (pull c conjEquiv) (pull b conjEquiv) (conjugateSpace Z) (conjEquiv y)
    (conjEquiv z) s L r m n o

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f


theorem inside_lift (g : SupportedB a b W z s i) (hi : a i y = 0) :
    liftB a b W z s i ≤ coreB y z := by
  have hh : y ∈ commonP (liftB a b W z s i) := by
    rw [g.common h.six.law h.active h.flag.dim]
    exact ⟨h.y_mem f,hi⟩
  exact fun _ hu => ⟨hu.1,mem_next.mpr (mem_P.mp hh _ hu)⟩

omit [Infinite F] in
theorem outside_lift (g : SupportedB a b W z s i) (hi : a i y ≠ 0)
    (hu : u ∈ liftB a b W z s i) (hn : u ∉ Submodule.span F {x}) :
    u ∉ coreB y z := by
  intro h₀
  have hx : x ∈ liftB a b W z s i :=
    ker_short (h.flag.fourB h.six.law h.active.le) _ h.silent
  have hh : y ∈ commonP (liftB a b W z s i) := mem_P_iff.mpr
    (g.pencil.replace_line hx h.flag.first.1 hu hn (mem_next.mpr f.product) h₀.2)
  rw [g.common h.six.law h.active h.flag.dim] at hh
  exact hi hh.2

theorem inside_core (e : OneOutside a b W z y s L r m n o) :
    coreB y z = liftB a b W z s (L m) ⊔ liftB a b W z s (L n) := by
  symm
  have g := e.three.supported m
  have g' := e.three.supported n
  apply Submodule.eq_of_le_of_finrank_le (sup_le (h.inside_lift f g e.left)
    (h.inside_lift f g' e.right))
  have hh : liftB a b W z s (L m) <
      liftB a b W z s (L m) ⊔ liftB a b W z s (L n) := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro hl
    obtain ⟨u,hu,hn⟩ := h.B_choose g'
    obtain ⟨k,hk⟩ := h.B_local_nonempty hn
    exact Finset.disjoint_left.mp (e.three.basis.separate e.mn)
      (short_local (hl (Submodule.mem_sup_right hu)) hk) (short_local hu hk)
  have ht := Submodule.finrank_lt_finrank_of_lt hh
  rw [g.pencil.dim] at ht
  rw [h.common_dim f]
  omega

theorem inside_cover (e : OneOutside a b W z y s L r m n o) (hu : u ∈ coreB y z) :
    supp b u ∩ s ⊆ group a W (L m) ∪ group a W (L n) := by
  rw [h.inside_core f e] at hu
  exact short_local ((sup_le (short_mono b (prevKernel z) s Finset.subset_union_left)
    (short_mono _ _ _ Finset.subset_union_right)) hu)

theorem back_cover (e : BackOne c b Z y z s L r m n o) (hu : u ∈ coreB y z) :
    supp b u ∩ s ⊆ group c Z (L m) ∪ group c Z (L n) := by
  have hh : conjEquiv u ∈ coreB (conjEquiv z) (conjEquiv y) :=
    ⟨conj_mem_prev.mpr hu.2,conj_mem_next.mpr hu.1⟩
  have hl := (h.back f).inside_cover h.flag.dual_flag e hh
  rwa [supp_pull,conj_twice,conjugate_group,conjugate_group] at hl

theorem back_silence (e : BackOne c b Z y z s L r m n o) (hu : u ∈ coreB y z) :
    Disjoint (supp b u) (supp c z) := by
  apply Finset.disjoint_left.mpr
  intro k hk hc
  have hs := h.Z_full.le (supp_subset h.singular_pairing hc)
  rcases Finset.mem_union.mp (h.back_cover f e hu (Finset.mem_inter.mpr ⟨hk,hs⟩)) with hm|hn
  · exact mem_supp.mp hc (group_kill h.singular_pairing
      (by simpa only [pull_apply,conj_twice] using e.left) hm)
  exact mem_supp.mp hc (group_kill h.singular_pairing
    (by simpa only [pull_apply,conj_twice] using e.right) hn)


end SixCut

end
end OctonionRank.RankTwenty

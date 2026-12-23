module

public import OctonionRank.RankTwenty.RowRemoval

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem avoid_on_line [Infinite F] {ι : Type*} [Finite ι]
    (q p : Vec 8 F) (U : ι → Space F) :
    ∃ t : F, t ≠ 0 ∧ ∀ i, q + t • p ∈ U i → q ∈ U i := by
  let S := fun i => {t : F | q + t • p ∈ U i ∧ q ∉ U i}
  have hf (i) : (S i).Finite := by
    apply Set.Subsingleton.finite
    intro t ht r hr
    by_contra hn
    have hm := (U i).sub_mem ht.1 hr.1
    rw [add_sub_add_left_eq_sub,← sub_smul] at hm
    have hp := ((U i).smul_mem_iff (sub_ne_zero.mpr hn)).mp hm
    exact ht.2 (by simpa using (U i).sub_mem ht.1 ((U i).smul_mem t hp))
  obtain ⟨t,ht⟩ := ((Set.finite_singleton 0).union (Set.finite_iUnion hf)).exists_notMem
  exact ⟨t,fun he => ht (Or.inl he),fun i hi => by
    by_contra hn
    exact ht (Or.inr (Set.mem_iUnion.mpr ⟨i,hi,hn⟩))⟩

namespace GeneralCut
variable (g : GeneralCut a b x q)
include g

theorem vary [Infinite F] (hp : p ∈ nextKernel x) :
    ∃ t : F, t ≠ 0 ∧ GeneralCut a b x (q + t • p) := by
  let U : Unit ⊕ LabelSet ⊕ Labels → Space F :=
    Sum.elim (fun _ => ⊥) (Sum.elim (fun J => commonP (cutKer a x J))
      (fun i => nextKernel (normal (b i))))
  obtain ⟨t,ht,hh⟩ := avoid_on_line q p U
  have hz := (nextKernel x).add_mem g.incident ((nextKernel x).smul_mem t hp)
  have hn : Point (q + t • p) := by
    refine ⟨fun he => ?_,next_singular g.base.1 _ hz⟩
    exact g.tip.1 ((Submodule.mem_bot F).mp (hh (.inl ()) ((Submodule.mem_bot F).mpr he)))
  refine ⟨t,ht,g.base,hn,hz,fun J h => g.avoid J
    (mem_P_iff.mp (hh (.inr (.inl J)) (mem_P_iff.mpr h))),?_⟩
  intro i hi
  by_contra he
  have hq : normal (b i) ∈ perp (prevKernel (q + t • p)) :=
    normal_mem.mpr fun _ hw => notMem_used.mp he _ hw
  rw [(prev_singular hn.1).perp_eq (prev_dim hn)] at hq
  have hq' : normal (b i) ∈ prevKernel q := hh (.inr (.inr i)) hq
  rw [← (prev_singular g.tip.1).perp_eq (prev_dim g.tip)] at hq'
  obtain ⟨w,hw,hb⟩ := mem_used.mp (g.rows hi)
  exact hb (normal_mem.mp hq' hw)

theorem exchange [Infinite F] (hi : i ∈ used a (prevKernel x)) :
    ∃ z, GeneralCut a b x z ∧
      sectionAt x q ⊓ sectionAt x z = cutRow a (sectionAt x q) i ∧
      sectionAt x q ⊔ sectionAt x z = prevKernel x := by
  have hi' := g.full.ge hi
  obtain ⟨p,f⟩ := nullFlag_of_prev g.base
    (show cutRow a (prevKernel x) i ≤ prevKernel x from inf_le_left)
    (by have hh := cutRow_dim hi; rw [prev_dim g.base] at hh; omega)
  obtain ⟨t,ht,hz⟩ := g.vary (mem_next.mpr f.product)
  have he : sectionAt x q ⊓ sectionAt x (q + t • p) = cutRow a (sectionAt x q) i := by
    ext w
    constructor
    · intro hw
      have hm := (prevKernel w).sub_mem
        (mem_prev.mpr (mem_next.mp hw.2.2)) (mem_prev.mpr (mem_next.mp hw.1.2))
      rw [add_sub_cancel_left] at hm
      have hp := ((prevKernel w).smul_mem_iff ht).mp hm
      exact ⟨hw.1,(f.space.ge (show w ∈ sectionAt x p from ⟨hw.1.1,hp⟩)).2⟩
    intro hw
    have hp := f.right (show w ∈ cutRow a (prevKernel x) i from ⟨hw.1.1,hw.2⟩)
    exact ⟨hw.1,hw.1.1,(prevKernel w).add_mem (mem_prev.mpr (mem_next.mp hw.1.2))
      ((prevKernel w).smul_mem _ (mem_prev.mpr (mem_next.mp hp)))⟩
  refine ⟨_,hz,he,Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) ?_⟩
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (sectionAt x q) (sectionAt x (q + t • p))
  have hm := cutRow_dim hi'
  rw [he,g.dim,hz.dim] at hd
  rw [g.dim] at hm
  rw [prev_dim g.base]
  omega

end GeneralCut

end
end OctonionRank.RankTwenty

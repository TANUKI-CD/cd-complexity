module

public import OctonionRank.RankTwenty.SupportGap

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


/-- A line in a four-space can avoid any finite collection of
subspaces of dimension at most two, with a prescribed point at infinity. -/
theorem choose_offset [Infinite F] {ι : Type*} [Fintype ι] (hq : q ∈ P)
    (hn : q ≠ 0) (hp : finrank F P = 4) (U : ι → Space F) :
    ∃ p ∈ P, ∀ t : F, ∀ i, p + t • q ∈ U i → 3 ≤ finrank F ↥(P ⊓ U i) := by
  obtain ⟨p,hp',he⟩ := avoid_subspaces P (fun i => P ⊓ U i ⊔ Submodule.span F {q})
  refine ⟨p,hp',fun t i h => ?_⟩
  have hm : p ∈ P ⊓ U i ⊔ Submodule.span F {q} :=
    Submodule.mem_sup.mpr ⟨_,⟨P.add_mem hp' (P.smul_mem t hq),h⟩,_,
      Submodule.mem_span_singleton.mpr ⟨-t,rfl⟩,by simp⟩
  have hh := Submodule.finrank_mono (he i hm)
  have hu := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ U i) (Submodule.span F {q})
  rw [finrank_span_singleton hn] at hu
  omega

theorem commonN_line (y : Vec 8 F) : commonN (Submodule.span F {y}) = nextKernel y := by
  ext u
  rw [mem_N_iff,Submodule.span_singleton_le_iff_mem,mem_prev,mem_next]

theorem small_commonN (hp : Singular P) (hd : 3 ≤ finrank F P) :
    finrank F (commonN P) ≤ 1 := by
  by_contra! hh
  obtain ⟨x,hx,hn⟩ := exists_nonzero_of_dim (W := commonN P) (by omega)
  rw [commonN_three hp hd hx hn,finrank_span_singleton hn] at hh
  omega

def cutKer (a : Factors F) (x : Vec 8 F) (J : LabelSet) :=
  prevKernel x ⊓ (evaluate a J).ker

structure MovingCut (a b : Factors F) (x z : Vec 8 F) (I : LabelSet) : Prop where
  tip : Point z
  inc : z ∈ nextKernel x
  small : ∀ J : LabelSet, cutKer a x J ≤ nextKernel z → finrank F (cutKer a x J) ≤ 1
  rows : used b (tangent x) ∩ I ⊆ used b (prevKernel z)
  extend : ∀ J : LabelSet, ∀ y : Vec 8 F, cutKer a x J = Submodule.span F {y} →
    y ≠ 0 → y ∈ nextKernel z → ∀ i : Labels, coreB y z ≤ (b i).ker →
      nextKernel y ≤ (b i).ker

namespace SilentFour
variable (h : SilentFour a b c x I)
include h

theorem offset_rows (hi : i ∈ used b (tangent x) ∩ I)
    (hv : z ∈ nextKernel (normal (b i)) →
      3 ≤ finrank F ↥(nextKernel x ⊓ nextKernel (normal (b i))))
    (hn : Point z) : i ∈ used b (prevKernel z) := by
  by_contra hh
  have hm : normal (b i) ∈ perp (prevKernel z) :=
    normal_mem.mpr fun _ hv => notMem_used.mp hh _ hv
  rw [(prev_singular hn.1).perp_eq (prev_dim hn)] at hm
  have hd := hv (mem_next.mpr (mem_prev.mp hm))
  let U := nextKernel x ⊓ nextKernel (normal (b i))
  have hl : U ≤ nextKernel x := inf_le_left
  have he := commonP_three ((next_singular h.base.1).restrict hl) hd
    (mem_P_iff.mpr hl) h.base.1
  have hc : normal (b i) ∈ Submodule.span F {x} := he.le (mem_P_iff.mpr inf_le_right)
  rw [← perp_perp (Submodule.span F {x})] at hc
  exact notMem_used.mpr (fun _ hv => normal_mem.mp hc hv) (Finset.mem_inter.mp hi).1

theorem offset_small (J : LabelSet)
    (hv : z ∈ commonP (cutKer a x J) →
      3 ≤ finrank F ↥(nextKernel x ⊓ commonP (cutKer a x J)))
    (hl : cutKer a x J ≤ nextKernel z) : finrank F (cutKer a x J) ≤ 1 := by
  have hd := hv (mem_P_iff.mpr hl)
  have hu : nextKernel x ⊓ commonP (cutKer a x J) ≤ nextKernel x := inf_le_left
  exact (Submodule.finrank_mono ((le_NP _).trans (commonN_anti inf_le_right))).trans
    (small_commonN ((next_singular h.base.1).restrict hu) hd)

theorem offset_extend (hz : Point z) (J : LabelSet)
    (hh : cutKer a x J = Submodule.span F {y})
    (hn : y ≠ 0) (hy : y ∈ nextKernel z)
    (hv : z ∈ commonN (commonN (cutKer a x J) ⊓ (b i).ker) →
      3 ≤ finrank F ↥(nextKernel x ⊓ commonN (commonN (cutKer a x J) ⊓ (b i).ker)))
    (hl : coreB y z ≤ (b i).ker) : nextKernel y ≤ (b i).ker := by
  have hy' : y ∈ prevKernel x := (show y ∈ cutKer a x J by
    rw [hh]; exact Submodule.mem_span_singleton_self _).1
  have hp : Point y := ⟨hn,prev_singular h.base.1 _ hy'⟩
  have hd := coreB_dim hp (mem_prev.mpr (mem_next.mp hy)) hz.1
  rw [hh,commonN_line] at hv
  by_contra hn'
  have ht : nextKernel y ⊓ (b i).ker < nextKernel y := by
    refine lt_of_le_not_ge inf_le_left ?_
    exact fun h' => hn' (h'.trans inf_le_right)
  have hlt := Submodule.finrank_lt_finrank_of_lt ht
  rw [next_dim hp] at hlt
  have he := Submodule.eq_of_le_of_finrank_le
    (show coreB y z ≤ nextKernel y ⊓ (b i).ker from le_inf inf_le_right hl) (by omega)
  rw [← he] at hv
  have hm := (hv (mem_N_iff.mpr inf_le_left)).trans
    (Submodule.finrank_mono (show nextKernel x ⊓ commonN (coreB y z) ≤ commonN (coreB y z)
      from inf_le_right))
  have := small_commonN ((prev_singular hz.1).restrict
    (show coreB y z ≤ prevKernel z from inf_le_left)) hd.ge
  omega


theorem choose_moving [Infinite F] (g : GeneralCut a b x q) :
    ∃ p ∈ nextKernel x, ∀ t : F, MovingCut a b x (p + t • q) I := by
  let U : LabelSet ⊕ Labels ⊕ (LabelSet × Labels) → Space F := Sum.elim
    (fun J => commonP (cutKer a x J)) (Sum.elim (fun i => nextKernel (normal (b i)))
      (fun ji => commonN (commonN (cutKer a x ji.1) ⊓ (b ji.2).ker)))
  obtain ⟨p,hp,hg⟩ := choose_offset g.incident g.tip.1 (next_dim h.base) U
  refine ⟨p,hp,fun t => ?_⟩
  have hm := (nextKernel x).add_mem hp ((nextKernel x).smul_mem t g.incident)
  have h₁ (J) := h.offset_small J (hg t (.inl J))
  have hz : Point (p + t • q) := by
    refine ⟨fun he => ?_,next_singular h.base.1 _ hm⟩
    have hu := h₁ ∅ (fun v _ => mem_next.mpr (by rw [he]; exact map_zero (zornRight v)))
    have hl : prevKernel x ≤ cutKer a x ∅ :=
      le_inf le_rfl (fun _ _ => mem_evaluate_ker.mpr (by simp))
    have hh := (Submodule.finrank_mono hl).trans hu
    rw [prev_dim h.base] at hh
    omega
  exact ⟨hz,hm,h₁,fun i hi => h.offset_rows hi (hg t (.inr (.inl i))) hz,
    fun J _ hh hn hy i => h.offset_extend hz J hh hn hy (hg t (.inr (.inr (J,i))))⟩

theorem moving_flag (g : MovingCut a b x z I) : NullFlag (sectionAt x z) x z :=
  ⟨h.base,g.tip,inf_le_left,inf_le_right,by
    rw [sectionAt,inf_comm,pair_inter_next g.tip (mem_prev.mpr (mem_next.mp g.inc)) h.base.1]⟩

theorem moving_active (g : MovingCut a b x z I) : used a (sectionAt x z) = I := by
  have f := h.moving_flag g
  apply Finset.Subset.antisymm ((used_mono f.left).trans h.active.le)
  intro i hi
  by_contra hh
  obtain ⟨w,hw,hn⟩ := mem_used.mp (h.active.ge hi)
  have hu := cut_dim (prevKernel x) hw hn
  rw [prev_dim h.base] at hu
  have he := Submodule.eq_of_le_of_finrank_le
    (show sectionAt x z ≤ prevKernel x ⊓ (a i).ker from
      le_inf f.left (fun _ hv => notMem_used.mp hh _ hv)) (by rw [f.dim]; omega)
  have hm := g.small {i} (fun u hu =>
    f.right (he.ge ⟨hu.1,mem_evaluate_ker.mp hu.2 _ (Finset.mem_singleton_self _)⟩))
  have hl : sectionAt x z ≤ cutKer a x {i} := le_inf f.left (fun _ hv =>
    mem_evaluate_ker.mpr (by simpa using notMem_used.mp hh _ hv))
  have := (Submodule.finrank_mono hl).trans hm
  rw [f.dim] at this
  omega

end SilentFour

end
end OctonionRank.RankTwenty

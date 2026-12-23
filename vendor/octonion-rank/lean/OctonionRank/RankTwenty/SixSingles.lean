module

public import OctonionRank.RankTwenty.SixSplit

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem Pencil.dual_pair {ι : Type*} (hw : Pencil W) (f : ι → Labels)
    (ht : ∀ w ∈ W, w ≠ 0 → ∃ j, a (f j) w ≠ 0) :
    ∃ j k, j ≠ k ∧
      (∃ u ∈ W, a (f j) u ≠ 0 ∧ a (f k) u = 0) ∧
      (∃ v ∈ W, a (f k) v ≠ 0 ∧ a (f j) v = 0) := by
  obtain ⟨w,hw',hn⟩ := exists_nonzero_of_dim (W := W) (by rw [hw.dim]; decide)
  obtain ⟨j,hj⟩ := ht w hw' hn
  obtain ⟨v,hv,hv',he⟩ := hw.kill a (f j)
  obtain ⟨k,hk⟩ := ht v hv hv'
  refine ⟨j,k,fun h => hk (h ▸ he),?_,v,hv,hk,he⟩
  by_contra! h
  have hg := group_of_kernel (mem_used.mpr ⟨v,hv,hk⟩)
    (mem_used.mpr ⟨w,hw',hj⟩) fun u hu hz => by
      by_contra hn'
      exact h u hu hn' hz
  exact hk ((show v ∈ W ⊓ (a (f k)).ker from (mem_group.mp hg).2.le ⟨hv,he⟩).2)

theorem SingleC.plane (g : SingleC a c W x s i v) (h : Law a b c)
    (hs : used a W = s) : W ⊓ (a i).ker ≤ nextKernel v := by
  rw [← group_ker_eq (hs.ge g.active)]
  exact fun _ hw => ker_of_supportC h hs.le hw g.mem.2

theorem SingleC.central (g : SingleC a c W x s i v) (h : Law a b c)
    (hs : used a W = s) (f : NullFlag W x z)
    (hw : w ∈ W) (hn : a i w ≠ 0) (he : v ∈ prevKernel w) : v ∈ Submodule.span F {z} := by
  have hh : W ⊓ (a i).ker ⊔ Submodule.span F {w} = W :=
    add_line_eq inf_le_left (cut_dim W hw hn) hw (fun hm => hn hm.2)
  rw [← f.lineC,mem_P_iff,← hh]
  exact sup_le (g.plane h hs) ((Submodule.span_singleton_le_iff_mem _ _).mpr he)

theorem SingleC.off (g : SingleC a c W x s j v) (hs : used a W = s)
    (hw : w ∈ W) (hn : a j w ≠ 0) (hz : a i w = 0) :
    v ∈ (evaluate c (group a W i)).ker := by
  have hg := group_off hw (mem_evaluate_ker.mpr
    (show ∀ l ∈ group a W i, a l w = 0 from fun _ hl => group_kill hw hz hl)) hn
  exact short_kernel ((group_sub _ _ _).trans hs.le) hg.symm g.mem

theorem Pencil.replace_line (hp : Pencil P) (hu : u ∈ P) (hn : u ≠ 0)
    (hv : v ∈ P) (hv' : v ∉ Submodule.span F {u})
    (hu' : u ∈ W) (he : v ∈ W) : P ≤ W := by
  have hh := add_line_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
    (by rw [finrank_span_singleton hn,hp.dim]) hv hv'
  exact hh.ge.trans (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu')
    ((Submodule.span_singleton_le_iff_mem _ _).mpr he))

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem single_out (g : SingleC a c W x s i v) : v ∉ Z := by
  intro hv
  have hh := h.pair.group (group_one_rank (h.active.ge g.active)).le
  exact g.ne ((Submodule.mem_bot F).mp (hh.le ⟨hv,g.mem.2⟩))

omit [Infinite F] in
theorem single_from_pivot (p : PivotsOn a c W (nextKernel x) s 3) (k : Fin 3)
    (hk : projDim a W (lanes s (p.d k)) ≤ 1) :
    ∃ v, SingleC a c W x s (p.p k) v ∧ ∀ l, l ≠ k → c (p.p l) v = 0 := by
  obtain ⟨w,hw,hn⟩ := mem_used.mp (h.active.ge (p.p k).property)
  obtain ⟨v,hv,hf⟩ := fit_exists (p.mem k) hw
  have hr := rank_one_in_group ((lanes_sub s (p.d k)).trans h.active.ge) (p.p_in k) hk
  refine ⟨v,⟨(p.p k).property,short_mono _ _ _ hr (hf.short hv),?_⟩,?_⟩
  · rw [hf (p.p k)]
    exact mul_ne_zero (lanes_mem.mp (p.p_in k)) hn
  · exact fun l hl => (mem_short.mp (hf.short hv)).2 _ (p.p l).property (p.p_notin hl)

theorem pivot_pair (p : PivotsOn a c W (nextKernel x) s 3)
    (h₁ : ∀ k, projDim a W (lanes s (p.d k)) ≤ 1)
    (hi : i ∈ used a W) :
    ∃ j k, j ≠ k ∧
      (∃ u ∈ W ⊓ (a i).ker, a (p.p j) u ≠ 0 ∧ a (p.p k) u = 0) ∧
      (∃ v ∈ W ⊓ (a i).ker, a (p.p k) v ≠ 0 ∧ a (p.p j) v = 0) := by
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  rw [group_ker_eq hi] at hp
  apply hp.dual_pair (fun j => (p.p j : Labels))
  intro w hw hn
  have hr : projDim a W p.allLanes = finrank F W := by
    have he := projDim_le_dim a W p.allLanes
    rw [h.flag.dim] at he ⊢
    by_contra! hm
    have := h.C_line_small (G := p.allLanes) (by omega)
    have := p.allLanes_rank
    omega
  by_contra! hh
  apply hn
  apply joint_zero hr hw.1
  intro l hl
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hl
  exact mem_evaluate_ker.mp (projDim_one_kill (p.p_in k)
    (h.active.ge (p.p k).property) (h₁ k) hw.1 (hh k)) l hk

theorem force_singles (p : PivotsOn a c W (nextKernel x) s 3)
    (h₁ : ∀ k, projDim a W (lanes s (p.d k)) ≤ 1)
    (g : SupportedB a b W z s i) :
    ¬ Z ⊓ (evaluate c (group a W i)).ker ≤ commonN (liftB a b W z s i) := by
  intro hb
  obtain ⟨j,k,hjk,⟨t,ht,htj,htk⟩,⟨w,hw,hwk,hwj⟩⟩ := h.pivot_pair p h₁ g.active
  obtain ⟨u,gu,hu⟩ := h.single_from_pivot p j (h₁ j)
  obtain ⟨v,gv,hv⟩ := h.single_from_pivot p k (h₁ k)
  let R := Submodule.span F {u} ⊔ Submodule.span F {v}
  have hr : R ≤ nextKernel x := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr gu.mem.1)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr gv.mem.1)
  have hr' : Pencil R := span_pair_pencil (next_singular h.flag.first.1) gu.mem.1
    gu.ne gv.mem.1 (gv.separate (hu k hjk.symm))
  have hcut := dim_inf_in hr h.right
  rw [hr'.dim,h.pair.dimZ,next_dim h.flag.first] at hcut
  obtain ⟨q,hq,hq'⟩ := exists_nonzero_of_dim (W := R ⊓ Z) (by omega)
  have hg : R ≤ (evaluate c (group a W i)).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (gu.off h.active ht.1 htj ht.2))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (gv.off h.active hw.1 hwk hw.2))
  have hh := g.incident h.six.law h.active h.flag.dim (hb ⟨hq.2,hg hq.1⟩)
  have hu' : u ∈ R := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hv' : v ∈ R := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hu₀ : u ∈ Submodule.span F {z} := by
    apply gu.central h.six.law h.active h.flag ht.1 htj
    exact hr'.replace_line (W := prevKernel t) hv' gv.ne hq.1
      (fun hm => h.single_out gv (span_nonzero_mem (Submodule.mem_span_singleton.mp hm).choose_spec.symm
        hq' hq.2)) (mem_prev.mpr (mem_next.mp (gv.plane h.six.law h.active ⟨ht.1,htk⟩))) (mem_prev.mpr (mem_next.mp (hh ht))) hu'
  have hv₀ : v ∈ Submodule.span F {z} := by
    apply gv.central h.six.law h.active h.flag hw.1 hwk
    exact hr'.replace_line (W := prevKernel w) hu' gu.ne hq.1
      (fun hm => h.single_out gu (span_nonzero_mem (Submodule.mem_span_singleton.mp hm).choose_spec.symm
        hq' hq.2)) (mem_prev.mpr (mem_next.mp (gu.plane h.six.law h.active ⟨hw.1,hwj⟩))) (mem_prev.mpr (mem_next.mp (hh hw))) hv'
  exact gu.separate (hv j hjk) (line_le_of_one hv₀ gv.ne (finrank_span_singleton h.flag.last.1)
    (Submodule.mem_span_singleton_self _) hu₀)

end SixCut

end
end OctonionRank.RankTwenty

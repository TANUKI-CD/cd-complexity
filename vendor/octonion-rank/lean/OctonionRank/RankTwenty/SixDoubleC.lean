module

public import OctonionRank.RankTwenty.SixBThree

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem separate_groups (hi : i ∈ used a W) (hj : j ∈ used a W)
    (hd : Disjoint (group a W i) (group a W j)) :
    ∃ w ∈ W, a i w ≠ 0 ∧ a j w = 0 := by
  by_contra! hn
  apply Finset.disjoint_left.mp hd (group_self hi)
  exact group_of_kernel hj hi fun _ hw hz => by
    by_contra he
    exact hn _ hw he hz

theorem center_of_plane (f : NullFlag W x z)
    (hk : W ⊓ (a i).ker ≤ nextKernel v) (hw : w ∈ W)
    (hn : a i w ≠ 0) (hv : w ∈ nextKernel v) : v ∈ Submodule.span F {z} := by
  have hh := add_line_eq (show W ⊓ (a i).ker ≤ W from inf_le_left)
    (cut_dim W hw hn) hw (fun h => hn h.2)
  rw [← f.lineC,mem_P_iff]
  exact hh.ge.trans (sup_le hk ((Submodule.span_singleton_le_iff_mem _ _).mpr hv))

structure DoubleC (a c : Factors F) (W Z : Space F) (x : Vec 8 F) (s : LabelSet)
    (i j : Labels) (v u : Vec 8 F) : Prop where
  first : SingleC a c W x s i v
  second : SingleC a c W x s j u
  sep : Disjoint (group a W i) (group a W j)
  diff : v - u ∈ Z

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem double_of_pivots (p : PivotsOn a c W (nextKernel x) s 2)
    (he : ∀ k, projDim a W (lanes s (p.d k)) ≤ 1) :
    ∃ v u, DoubleC a c W Z x s (p.p 0) (p.p 1) v u := by
  have h₁ (k : Fin 2) : ∃ v, SingleC a c W x s (p.p k) v ∧
      ∀ l, l ≠ k → c (p.p l) v = 0 := by
    obtain ⟨w,hw,hn⟩ := mem_used.mp (h.active.ge (p.p k).property)
    obtain ⟨v,hv,hf⟩ := fit_exists (p.mem k) hw
    have hr := rank_one_in_group ((lanes_sub s (p.d k)).trans h.active.ge) (p.p_in k) (he k)
    refine ⟨v,⟨(p.p k).property,short_mono _ _ _ hr (hf.short hv),?_⟩,?_⟩
    · rw [hf (p.p k)]
      exact mul_ne_zero (lanes_mem.mp (p.p_in k)) hn
    · exact fun l hl => (mem_short.mp (hf.short hv)).2 _ (p.p l).property (p.p_notin hl)
  obtain ⟨v,gv,_⟩ := h₁ 0
  obtain ⟨u,gu,hu⟩ := h₁ 1
  obtain ⟨t,ht,hz⟩ := scale_same_coset h.right (by rw [h.pair.dimZ,next_dim h.flag.first])
    gu.mem.1 (h.single_out gu) gv.mem.1 (h.single_out gv)
  exact ⟨_,u,gv.scale ht,gu,h.C_separate gv gu (hu 0 (by decide)),hz⟩

variable (g : DoubleC a c W Z x s i j v u)
include g

omit [Infinite F] in
theorem double_noncentral : v - u ∉ Submodule.span F {z} := by
  intro hm
  obtain ⟨w,hw,hn,hz⟩ := separate_groups (h.active.ge g.first.active)
    (h.active.ge g.second.active) g.sep
  have hh : v - u ∈ prevKernel w := (Submodule.span_singleton_le_iff_mem _ _).mpr
    (show z ∈ prevKernel w from h.flag.right hw) hm
  have hu : u ∈ prevKernel w := g.second.plane h.six.law h.active ⟨hw,hz⟩
  have hv := g.first.central h.six.law h.active h.flag hw hn
    (by simpa using (prevKernel w).add_mem hh hu)
  have hu' : u ∈ Submodule.span F {z} := by simpa using (Submodule.span F {z}).sub_mem hv hm
  have he := (mem_short.mp g.second.mem).2 i g.first.active
    (Finset.disjoint_left.mp g.sep (group_self (h.active.ge g.first.active)))
  exact g.first.separate he (line_le_of_one hu' g.second.ne (finrank_span_singleton h.flag.last.1)
    (Submodule.mem_span_singleton_self _) hv)

omit [Infinite F] in
theorem double_kernel (hw : w ∈ W) (hi : a i w = 0) (hj : a j w = 0) :
    w ∈ nextKernel (v-u) := by
  have h₁ : v ∈ prevKernel w := g.first.plane h.six.law h.active ⟨hw,hi⟩
  have h₂ : u ∈ prevKernel w := g.second.plane h.six.law h.active ⟨hw,hj⟩
  exact (prevKernel w).sub_mem h₁ h₂

theorem double_contains_B {k : Labels} (gb : SupportedB a b W z s k)
    (hw : w ∈ W) (hi : a i w = 0) (hj : a j w = 0) : a k w = 0 := by
  by_contra hn
  have hc (l : Labels) (hl : l ∈ group a W k) : a l w ≠ 0 :=
    mem_supp.mp (group_subset_supp hw (mem_supp.mpr hn) hl)
  have h₀ : v-u ∈ (evaluate c (group a W k)).ker := by
    apply mem_evaluate_ker.mpr
    intro l hl
    have hs := h.active.le (group_sub _ _ _ hl)
    rw [map_sub,(mem_short.mp g.first.mem).2 l hs (fun h => hc _ hl (group_kill hw hi h)),
      (mem_short.mp g.second.mem).2 l hs (fun h => hc _ hl (group_kill hw hj h)),sub_zero]
  exact h.double_noncentral g (center_of_plane h.flag (h.off_B gb g.diff h₀)
    hw hn (h.double_kernel g hw hi hj))

end SixCut

end
end OctonionRank.RankTwenty

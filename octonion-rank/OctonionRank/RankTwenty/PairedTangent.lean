module

public import OctonionRank.RankTwenty.PairedLine

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace Four
variable (h : Four a b c x I)
include h


theorem tangent_sum (ht : u ∈ tangent x) (hg : supp b u ∩ I = G) :
    projDim c (nextKernel x) G + projDim a (prevKernel x) G ≤ G.card := by
  refine h.law.rot.rot.orth_subspaces (hg.ge.trans Finset.inter_subset_left) ?_ ?_
  · intro v hv w hw
    rw [cyc_rot,pair_vanish h.base hw hv ht]
  exact fun _ hv _ _ _ hi hc _ => hg.le
    (Finset.mem_inter.mpr ⟨hi,h.C_supp hv (mem_supp.mpr hc)⟩)

theorem tangent_cuts (hg : supp b u ∩ I = G) :
    (prevKernel x ⊓ (evaluate a G).ker ≤ prevKernel u) ∧
    (nextKernel x ⊓ (evaluate c G).ker ≤ nextKernel u) := by
  constructor
  · intro w hw
    apply mem_prev.mpr
    apply h.law.disjoint
    exact Finset.disjoint_left.mpr fun _ ha hb => mem_supp.mp ha
      (mem_evaluate_ker.mp hw.2 _ (hg.le (Finset.mem_inter.mpr ⟨hb,h.A_supp hw.1 ha⟩)))
  intro v hv
  apply mem_next.mpr
  apply h.law.rot.disjoint
  exact Finset.disjoint_left.mpr fun _ hb hc => mem_supp.mp hc
    (mem_evaluate_ker.mp hv.2 _ (hg.le (Finset.mem_inter.mpr ⟨hb,h.C_supp hv.1 hc⟩)))

variable [IsAlgClosed F]

theorem short_tangent (ht : u ∈ tangent x) (hg : supp b u ∩ I = G)
    (hc : 4 ≤ G.card) (hs : G.card ≤ 5) :
    G.card = 4 ∧ projDim a (prevKernel x) G = 2 ∧ projDim c (nextKernel x) G = 2 := by
  have hi := hg.ge.trans Finset.inter_subset_right
  have := h.tangent_sum ht hg
  have := h.A_pair hi
  have := h.C_pair hi
  have := h.A_line hi
  have := h.C_line hi
  omega

theorem paired_tangent (m : Mark a x i z) (hu : u ∈ prevKernel z)
    (hn : u ∉ Submodule.span F {x}) (hg : supp b u ∩ I = G)
    (hc : 4 ≤ G.card) (hs : G.card ≤ 5) : Paired a c x I G ∧ (i ∈ I → i ∈ G) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.short_tangent (prev_le_tangent m.mem m.ne hu) hg hc hs
  let M := prevKernel x ⊓ (evaluate a G).ker
  let N := nextKernel x ⊓ (evaluate c G).ker
  have hM : finrank F M = 2 := by
    have hh := projDim_add a (prevKernel x) G
    rw [prev_dim h.base,h₂] at hh
    change 2 + finrank F M = 4 at hh
    omega
  have hN : finrank F N = 2 := by
    have hh := projDim_add c (nextKernel x) G
    rw [next_dim h.base,h₃] at hh
    change 2 + finrank F N = 4 at hh
    omega
  have hp := span_pair_pencil (prev_singular m.ne) (mem_prev.mpr (mem_next.mp m.mem))
    h.base.1 hu hn
  have hk := h.tangent_cuts hg
  have hl : M ≤ commonP (Submodule.span F {x} ⊔ Submodule.span F {u}) := by
    rw [← two_prev]
    exact le_inf inf_le_left hk.1
  have hr : N ≤ commonN (Submodule.span F {x} ⊔ Submodule.span F {u}) := by
    rw [← two_next]
    exact le_inf inf_le_left hk.2
  have hm : Pencil M := ⟨(prev_singular h.base.1).restrict inf_le_left,hM⟩
  have he : N = commonP M := by
    apply Submodule.eq_of_le_of_finrank_le _ (hm.prev.dim.le.trans hN.ge)
    exact fun _ hv => mem_P.mpr fun _ hw => hp.incident (hr hv) (hl hw)
  have e : Paired a c x I G := ⟨hg.ge.trans Finset.inter_subset_right,h₁,h₂.le,h₃.le,he⟩
  have hz : z ∈ N := by
    rw [Submodule.eq_of_le_of_finrank_le hr (hp.next.dim.le.trans hN.ge),← two_next]
    exact ⟨m.mem,mem_next.mpr (mem_prev.mp hu)⟩
  exact ⟨e,fun hi => h.paired_mark e m hi hz.2⟩

end Four

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.TwelveCross

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


variable {i j : Labels} {w : Vec 8 F}

theorem group_ker_eq (hi : i ∈ used a W) :
    W ⊓ (evaluate a (group a W i)).ker = W ⊓ (a i).ker := by
  apply le_antisymm
  · exact fun _ hu => ⟨hu.1,mem_evaluate_ker.mp hu.2 _ (group_self hi)⟩
  · exact fun _ hu => ⟨hu.1,mem_evaluate_ker.mpr fun _ hj => group_kill hu.1 hu.2 hj⟩

theorem group_one_rank (hi : i ∈ used a W) : projDim a W (group a W i) = 1 := by
  have hh := projDim_add a W (group a W i)
  rw [group_ker_eq hi] at hh
  obtain ⟨v,hv,hn⟩ := mem_used.mp hi
  have := cut_dim W hv hn
  omega

theorem group_subset_supp (hw : w ∈ W) (hi : i ∈ supp a w) : group a W i ⊆ supp a w := by
  intro j hj
  apply mem_supp.mpr
  intro hn
  have hh : w ∈ W ⊓ (a i).ker := (mem_group.mp hj).2.le ⟨hw,hn⟩
  exact mem_supp.mp hi hh.2

theorem joint_zero (hs : projDim a W G = finrank F W)
    (hw : u ∈ W) (he : ∀ i ∈ G, a i u = 0) : u = 0 := by
  have hh := projDim_add a W G
  have hz : W ⊓ (evaluate a G).ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact (Submodule.mem_bot F).mp (hz.le ⟨hw,mem_evaluate_ker.mpr he⟩)

theorem three_away (i : Fin 3) : ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
  exact (show ∀ i : Fin 3, ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l by decide) i

def liftB (a b : Factors F) (W : Space F) (z : Vec 8 F) (s : LabelSet) (i : Labels) :=
  shortened b (prevKernel z) s (group a W i)

def liftC (a c : Factors F) (W : Space F) (x : Vec 8 F) (s : LabelSet) (i : Labels) :=
  shortened c (nextKernel x) s (group a W i)

structure SupportedB (a b : Factors F) (W : Space F) (z : Vec 8 F) (s : LabelSet)
    (i : Labels) : Prop where
  active : i ∈ used a W
  pencil : Pencil (liftB a b W z s i)

namespace SupportedB
variable (g : SupportedB a b W z s i) (h : Law a b c) (hs : used a W = s)
include g h hs

theorem common (hd : finrank F W = 3) :
    commonP (liftB a b W z s i) = W ⊓ (a i).ker := by
  have hh := projDim_add a W (group a W i)
  rw [group_one_rank g.active,group_ker_eq g.active,hd] at hh
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    rw [← group_ker_eq g.active] at hv
    exact mem_P.mpr fun _ hu => ker_of_support h hs.le hv hu.2
  · rw [g.pencil.prev.dim]
    omega

theorem incident (hd : finrank F W = 3) (hv : v ∈ commonN (liftB a b W z s i)) :
    W ⊓ (a i).ker ≤ nextKernel v := by
  rw [← g.common h hs hd]
  exact fun _ h₁ => g.pencil.incident hv h₁

theorem force_normal {o : Labels} (hd : finrank F W = 3) (ho : o ∉ s)
    (he : I = insert o s) (hv : supp c v ⊆ I) (hp : zornNorm v = 0)
    (hn : v ∉ commonN (liftB a b W z s i))
    (hk : v ∈ (evaluate c (group a W i)).ker) :
    normal (a o) ∈ W ∧ a i (normal (a o)) = 0 ∧
    normal (a o) ∈ nextKernel v ∧ normal (a o) ≠ 0 := by
  have hd' (u : Vec 8 F) (hu : u ∈ liftB a b W z s i) (j : Labels) (hj : j ∈ s) :
      b j u = 0 ∨ c j v = 0 := by
    by_cases hg : j ∈ group a W i
    · exact Or.inr (mem_evaluate_ker.mp hk j hg)
    exact Or.inl ((mem_short.mp hu).2 _ hj hg)
  obtain ⟨h₁,h₂,h₃⟩ := cross_cut h ho he hv hp g.pencil.sing hn hd'
  rw [g.common h hs hd] at h₁
  exact ⟨h₁.1,h₁.2,h₂,h₃⟩

end SupportedB

namespace SixCut
variable (h : SixCut a b c x z I s W Z)
include h

theorem B_support (hi : i ∈ used a W)
    (hg : 1 ≤ projDim b (liftB a b W z s i) s) : SupportedB a b W z s i := by
  refine ⟨hi,⟨(prev_singular h.flag.last.1).restrict (short_le _ _ _ _),?_⟩⟩
  have hh := h.flag.B_short_upper h.six.law h.active.le (group a W i)
  rw [group_one_rank hi] at hh
  have hr := short_rank (h.flag.fourB h.six.law h.active.le) (group a W i)
  have := dim_pos_mem h.silent h.flag.first.1
  unfold liftB at hg ⊢
  unfold projDim at hg
  omega

theorem B_pivot (p : PivotsOn a b W (prevKernel z) s 3) (i : Fin 3) :
    SupportedB a b W z s (p.p i) := by
  apply h.B_support (h.active.ge (p.p i).property)
  have hh := p.groups_dim h.active.symm h.Bdim (group a W (p.p i)) {i}
    (fun j hj => by rw [Finset.mem_singleton.mp hj])
  rw [Finset.card_singleton] at hh
  exact hh

theorem B_triple (p : PivotsOn a b W (prevKernel z) s 3) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    projDim a W (group a W (p.p i) ∪ group a W (p.p j) ∪ group a W (p.p k)) = 3 :=
  le_antisymm ((projDim_le_dim _ _ _).trans h.flag.dim.le)
    ((p.triple_dim h.active.symm h.Bdim i j k hij hik hjk).trans
      (h.flag.B_short_rank h.six.law h.active.le h.silent _))

theorem B_pivot_zero (p : PivotsOn a b W (prevKernel z) s 3) (hu : u ∈ W)
    (he : ∀ i : Fin 3, a (p.p i) u = 0) : u = 0 := by
  apply joint_zero ((h.B_triple p 0 1 2 (by decide) (by decide) (by decide)).trans
    h.flag.dim.symm) hu
  intro l hl
  simp only [Finset.mem_union] at hl
  rcases hl with (hl|hl)|hl <;> exact group_kill hu (he _) hl

end SixCut

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.SixSingles

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {o : Labels}

def Pinned (a b c : Factors F) (W Z : Space F) (z : Vec 8 F) (s : LabelSet) (i : Labels) :=
  Z ⊓ (evaluate c (group a W i)).ker ≤ commonN (liftB a b W z s i)

theorem SupportedB.center (_g : SupportedB a b W z s i) :
    z ∈ commonN (liftB a b W z s i) := mem_N_iff.mpr (short_le _ _ _ _)

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem pin_eq (g : SupportedB a b W z s i)
    (hp : Pinned a b c W Z z s i)
    (hr : projDim c (nextKernel x) (group a W i) ≤ 1) :
    Z ⊓ (evaluate c (group a W i)).ker = commonN (liftB a b W z s i) := by
  apply Submodule.eq_of_le_of_finrank_le hp
  have := (projDim_mono c h.right (group a W i)).trans hr
  have := projDim_add c Z (group a W i)
  rw [g.pencil.next.dim]
  have := h.pair.dimZ
  omega

omit [Infinite F] in
theorem pin_plane (g : SupportedB a b W z s i)
    (hv : v ∈ commonN (liftB a b W z s i)) (hq : v ∈ nextKernel x)
    (hn : v ∉ Submodule.span F {z}) :
    W ⊓ (a i).ker = W ⊓ nextKernel v := by
  apply Submodule.eq_of_le_of_finrank_le (le_inf inf_le_left
    (g.incident h.six.law h.active h.flag.dim hv))
  rw [(h.flag.C_plane hq hn).dim,← g.common h.six.law h.active h.flag.dim,g.pencil.prev.dim]

theorem normal_of_free (ho : o ∉ s) (he : I = insert o s) (g : SupportedB a b W z s i)
    (hp : ¬ Pinned a b c W Z z s i) :
    normal (a o) ∈ W ∧ a i (normal (a o)) = 0 ∧ normal (a o) ≠ 0 := by
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp (show ¬(↑(Z ⊓ (evaluate c (group a W i)).ker) :
    Set (Vec 8 F)) ⊆ commonN (liftB a b W z s i) from hp)
  obtain ⟨h₁,h₂,_,h₃⟩ := g.force_normal h.six.law h.active h.flag.dim ho he
    (cutBy_mem.mp (h.kerZ hv.1)) (h.pair.right _ hv.1) hn hv.2
  exact ⟨h₁,h₂,h₃⟩

theorem twelve_free (hn : s.card = 12) (hz : z ∈ Z)
    (hr : ∀ j ∈ used a W, projDim c (nextKernel x) (group a W j) ≤ 1) :
    ∃ i, SupportedB a b W z s i ∧ ¬ Pinned a b c W Z z s i := by
  obtain ⟨y,f⟩ := nullFlag_of_next h.flag.first h.right h.pair.dimZ
  have hy : y ∈ W := by
    rw [h.flag.space]
    exact ⟨mem_prev.mpr f.product,mem_next.mpr (mem_prev.mp (f.left hz))⟩
  by_contra! hb
  apply f.first.1
  apply h.twelve_total hn hy
  intro i g
  have hle : commonN (liftB a b W z s i) ≤ Z :=
    (h.pin_eq g (hb i g) (hr i g.active)).ge.trans inf_le_left
  have hm := commonN_anti hle (mem_N_iff.mpr f.left)
  rw [g.pencil.NN,g.common h.six.law h.active h.flag.dim] at hm
  exact hm.2

theorem twelve_cover (hn : s.card = 12)
    (hi : i ∈ used b (prevKernel z)) (hs : i ∈ s) :
    ∃ j, SupportedB a b W z s j ∧ i ∈ group a W j := by
  obtain ⟨u,hu,hnu⟩ := mem_used.mp hi
  have hd := cut_dim (prevKernel z) hu hnu
  rw [prev_dim h.flag.last] at hd
  let R := prevKernel z ⊓ (b i).ker
  obtain ⟨w,f⟩ := nullFlag_of_prev h.flag.last
    (show R ≤ prevKernel z from inf_le_left) (by unfold R; omega)
  have hx : x ∈ R := ⟨mem_prev.mpr h.flag.product,mem_evaluate_ker.mp h.silent _ hs⟩
  have hw : w ∈ W := by
    rw [h.flag.space]
    exact ⟨mem_prev.mpr (mem_next.mp (f.right hx)),mem_next.mpr f.product⟩
  by_contra! hh
  apply f.last.1
  apply h.twelve_total hn hw
  intro j g
  have hle : liftB a b W z s j ≤ R :=
    fun _ hv => ⟨hv.1,(mem_short.mp hv).2 _ hs (hh j g)⟩
  have hm := commonP_anti hle (mem_P_iff.mpr f.right)
  rw [g.common h.six.law h.active h.flag.dim] at hm
  exact hm.2

theorem twelve_visible (hn : s.card = 12) (ho : o ∉ s) (he : I = insert o s)
    (hz : z ∈ Z) (hne : normal (a o) ≠ 0) :
    ∃ j, SupportedB a b W z s j ∧ z ∉ (evaluate c (group a W j)).ker := by
  have hh := h.six.law.rot.four_fourteen h.six.two (prevKernel z)
    (prev_singular h.flag.last.1) (prev_dim h.flag.last)
  have hl := h.pair.lowC _ h.flag.last
  have hs : supp c z ⊆ I := cutBy_mem.mp (h.kerZ hz)
  have hi : ¬ Disjoint (used b (prevKernel z)) (supp c z) := by
    intro hd
    have := disjoint_card (Finset.subset_univ _) (Finset.subset_univ _) hd
    rw [Finset.card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨i,hb,hc⟩ := Finset.not_disjoint_iff.mp hi
  by_contra! ht
  have hr (u : Vec 8 F) (hu : u ∈ prevKernel z) (l : Labels) (hm : l ∈ s) :
      b l u = 0 ∨ c l z = 0 := by
    by_cases h₀ : b l u = 0
    · exact Or.inl h₀
    obtain ⟨j,g,hj⟩ := h.twelve_cover hn (mem_used.mpr ⟨_,hu,h₀⟩) hm
    exact Or.inr (mem_evaluate_ker.mp (ht j g) _ hj)
  obtain ⟨u,hu,hn'⟩ := mem_used.mp hb
  have hi' : i = o := by
    have hm := hs hc
    rw [he,Finset.mem_insert] at hm
    exact hm.resolve_right fun hi => mem_supp.mp hc ((hr u hu i hi).resolve_left hn')
  subst i
  have hm := h.six.law.omitted ho he hs (hr u hu)
  rw [(partner_eq_zero _ _).mpr (mem_prev.mp hu)] at hm
  exact smul_ne_zero (mul_ne_zero hn' (mem_supp.mp hc)) hne hm.symm

theorem normal_on_pin (ho : o ∉ s) (he : I = insert o s)
    (g : SupportedB a b W z s i) (hp : Pinned a b c W Z z s i)
    (g' : SupportedB a b W z s j) (hv : z ∉ (evaluate c (group a W j)).ker)
    (hr : ∀ k ∈ used a W, projDim c (nextKernel x) (group a W k) ≤ 1) :
    a i (normal (a o)) = 0 := by
  have heq := h.pin_eq g hp (hr i g.active)
  let R := commonN (liftB a b W z s i)
  have hle : R ≤ Z := heq.ge.trans inf_le_left
  have hd := projDim_add c R (group a W j)
  have hh := (projDim_mono c (hle.trans h.right) (group a W j)).trans (hr j g'.active)
  have : finrank F R = 2 := g.pencil.next.dim
  obtain ⟨v,hv',hn⟩ := exists_nonzero_of_dim (W := R ⊓ (evaluate c (group a W j)).ker) (by omega)
  have hz' : v ∉ Submodule.span F {z} := fun h' =>
    hv (span_nonzero_mem (Submodule.mem_span_singleton.mp h').choose_spec.symm hn hv'.2)
  have hw := hle hv'.1
  have hg := h.pin_plane g hv'.1 (h.right hw) hz'
  have hne : v ∉ commonN (liftB a b W z s j) := by
    intro hm
    have he' := hg.trans (h.pin_plane g' hm (h.right hw) hz').symm
    have hz : z ∈ (evaluate c (group a W i)).ker := (heq.ge g.center).2
    apply hv
    have he'' : group a W j = group a W i := by ext; rw [mem_group,mem_group,he']
    rwa [he'']
  obtain ⟨h₁,_,h₂,_⟩ := g'.force_normal h.six.law h.active h.flag.dim ho he
    (cutBy_mem.mp (h.kerZ hw)) (h.pair.right _ hw) hne hv'.2
  exact (show normal (a o) ∈ W ⊓ (a i).ker from hg.ge ⟨h₁,h₂⟩).2

end SixCut

end
end OctonionRank.RankTwenty

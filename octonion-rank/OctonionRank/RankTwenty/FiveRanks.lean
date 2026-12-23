module

public import OctonionRank.RankTwenty.NoTriple

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


def LightQ (c : Factors F) (x : Vec 8 F) (I : LabelSet) (v : Vec 8 F) : Prop :=
  v ∈ nextKernel x ∧ v ≠ 0 ∧ (supp c v ∩ I).card ≤ 2

def heavyLabel (c : Factors F) (x : Vec 8 F) (I : LabelSet) (i : Labels) :=
  i ∈ used c (nextKernel x) ∩ I ∧ ∀ v, LightQ c x I v → c i v ≠ 0

def cutRow (b : Factors F) (P : Space F) (i : Labels) := P ⊓ (b i).ker

def afterRow (b : Factors F) (P : Space F) (I : LabelSet) (i : Labels) :=
  used b (cutRow b P i) ∩ I

theorem afterRow_sub (b : Factors F) (P : Space F) (I : LabelSet) (i : Labels) :
    afterRow b P I i ⊆ used b P ∩ I :=
  Finset.inter_subset_inter (used_mono inf_le_left) (Finset.Subset.refl _)

theorem afterRow_eq (hi : i ∈ used b P) :
    afterRow b P I i = (used b P ∩ I) \ group b P i := by
  have hh := used_group_cut hi
  rw [group_ker_eq hi] at hh
  unfold afterRow cutRow
  rw [hh]
  ext j
  simp only [Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem cutRow_dim (hi : i ∈ used b P) :
    finrank F (cutRow b P i) + 1 = finrank F P := by
  obtain ⟨v,hv,hn⟩ := mem_used.mp hi
  exact cut_dim _ hv hn

namespace Five
variable (h : Five a b c x I)
include h


variable [Infinite F]

theorem Q_many : 12 ≤ (used c (nextKernel x) ∩ I).card := by
  obtain ⟨Z,hz,hd⟩ := h.spaceZ
  exact (h.Z_large hz hd).trans (Finset.card_le_card (Finset.subset_inter
    (used_mono (hz.trans h.shortC)) ((used_mono hz).trans (cutBy_used _ _))))

theorem no_binary (g : GeneralCut a b x q)
    (hd : d ∈ multiplierSpace a c (sectionAt x q) (nextKernel x) I)
    (hr : projDim a (sectionAt x q) (lanes I d) = 2) : False := by
  have m := h.plane g hd hr.le
  let U := shortened c (nextKernel x) I (lanes I d)
  have hu : U ≤ nextKernel x := short_le _ _ _ _
  have hh : 2 ≤ finrank F U := by
    rw [g.rank] at hr
    unfold U
    rw [m.dim]
    omega
  have h₁ := h.line_weight hu hh m.live.le
  have h₂ := h.H_three hu m (n := 2) (fun _ hs => h.no_triple (hs.trans m.sub)) h₁
  have h₃ := h.line_six m.sub m.small
  obtain ⟨v,hv,hz,hn⟩ := h.Z_meet hu hh
  have h₄ := h.H_lower ((Finset.subset_inter (supp_subset hv) (cutBy_mem.mp hz)).trans m.live.le)
    hn (hu hv)
  have := h.line_tangent hu hh m.live.le (by omega)
  omega

theorem light_unique (hu : LightQ c x I u) (hv : LightQ c x I v) :
    v ∈ Submodule.span F {u} := by
  by_contra hn
  let Y := Submodule.span F {u} ⊔ Submodule.span F {v}
  have hy : Y ≤ nextKernel x := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu.1)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv.1)
  have hd : finrank F Y = 2 :=
    (span_pair_pencil (next_singular h.base.1) hu.1 hu.2.1 hv.1 hn).dim
  have hm : used c Y ∩ I ⊆ supp c u ∩ I ∪ supp c v ∩ I := by
    intro i hi
    obtain ⟨hi,his⟩ := Finset.mem_inter.mp hi
    by_cases hf : c i u = 0
    · apply Finset.mem_union_right
      refine Finset.mem_inter.mpr ⟨mem_supp.mpr fun he => ?_,his⟩
      have hh : Y ≤ (c i).ker := sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hf)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
      exact notMem_used.mpr (fun _ hw => hh hw) hi
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mem_supp.mpr hf,his⟩)
  have := h.line_weight hy hd.ge hm
  have := Finset.card_union_le (supp c u ∩ I) (supp c v ∩ I)
  have := hu.2.2
  have := hv.2.2
  omega

end Five

end
end OctonionRank.RankTwenty

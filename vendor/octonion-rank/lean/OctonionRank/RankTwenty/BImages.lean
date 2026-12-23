module

public import OctonionRank.RankTwenty.Fit

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- A shortening in the B kernel of a flag. -/
theorem ker_of_support (h : Law a b c) (hs : used a W ⊆ s)
    (hu : u ∈ W ⊓ (evaluate a G).ker) (hv : v ∈ (evaluate b (s \ G)).ker) :
    zorn u v = 0 := by
  apply h.disjoint
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hm := Finset.mem_sdiff.mpr ⟨hs (supp_subset hu.1 hi),
    fun hg => mem_supp.mp hi (mem_evaluate_ker.mp hu.2 i hg)⟩
  exact mem_supp.mp hj (mem_evaluate_ker.mp hv i hm)

theorem ker_of_supportC (h : Law a b c) (hs : used a W ⊆ s)
    (hu : u ∈ W ⊓ (evaluate a G).ker) (hv : v ∈ (evaluate c (s \ G)).ker) :
    zorn v u = 0 := by
  apply h.rot.rot.disjoint
  apply Finset.disjoint_left.mpr
  intro i hj hi
  have hm := Finset.mem_sdiff.mpr ⟨hs (supp_subset hu.1 hi),
    fun hg => mem_supp.mp hi (mem_evaluate_ker.mp hu.2 i hg)⟩
  exact mem_supp.mp hj (mem_evaluate_ker.mp hv i hm)

namespace NullFlag
variable (f : NullFlag W x z)
include f

theorem B_short_upper (h : Law a b c) (hs : used a W ⊆ s) (G : LabelSet) :
    finrank F (shortened b (prevKernel z) s G) ≤ projDim a W G + 1 := by
  let K := W ⊓ (evaluate a G).ker
  have hl : shortened b (prevKernel z) s G ≤ commonN K :=
    fun _ hv => mem_N.mpr fun _ hu => ker_of_support h hs hu hv.2
  have hd : projDim a W G + finrank F K = 3 := (projDim_add a W G).trans f.dim
  have hsub : K ≤ W := inf_le_left
  have hp := f.sing.restrict hsub
  by_cases h3 : 3 ≤ finrank F K
  · have he := commonN_three hp h3 (mem_N_iff.mpr (hsub.trans f.left)) f.first.1
    have := Submodule.finrank_mono hl
    rw [he,finrank_span_singleton f.first.1] at this
    omega
  by_cases h2 : finrank F K = 2
  · have hh := Submodule.finrank_mono hl
    rw [(show Pencil K from ⟨hp,h2⟩).next.dim] at hh
    omega
  by_cases h1 : finrank F K = 1
  · obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim (W := K) (by omega)
    have hh := Submodule.finrank_mono (le_inf (hl.trans (commonN_le hv))
      (short_le _ _ _ _))
    rw [pair_inter_next ⟨hn,hp _ hv⟩ (mem_prev.mpr (f.right (hsub hv))) f.last.1] at hh
    omega
  have hh := Submodule.finrank_mono (short_le b (prevKernel z) s G)
  rw [prev_dim f.last] at hh
  omega

theorem B_short_rank (h : Law a b c) (hs : used a W ⊆ s) (hx : x ∈ (evaluate b s).ker)
    (G : LabelSet) :
    projDim b (shortened b (prevKernel z) s G) s ≤ projDim a W G := by
  have hh := short_rank (f.fourB h hs) G
  have := dim_pos_mem hx f.first.1
  have hu := f.B_short_upper h hs G
  unfold projDim at hu ⊢
  omega

theorem B_short_exact (h : Law a b c) (hs : used a W ⊆ s) (hx : x ∈ (evaluate b s).ker)
    {d : s → F} (hd : d ∈ multiplierSpace a b W (prevKernel z) s) :
    finrank F (shortened b (prevKernel z) s (lanes s d)) = projDim a W (lanes s d) + 1 := by
  apply le_antisymm (f.B_short_upper h hs _)
  have hh := short_rank (f.fourB h hs) (lanes s d)
  have := dim_pos_mem hx f.first.1
  have hl := match_short_rank hd
  unfold projDim at hl ⊢
  omega

theorem B_two [Infinite F] (h : Law a b c) (hs : used a W = s) (hx : x ∈ (evaluate b s).ker)
    (ht : 2 ≤ matchDim a b W (prevKernel z) s) :
    ∃ d ∈ multiplierSpace a b W (prevKernel z) s, projDim a W (lanes s d) = 2 := by
  have he : projDim b (prevKernel z) s = 3 := by
    have := f.localB h hs.le
    have := (f.rankB h hs.le).2.mpr hx
    omega
  have hp : Nonempty (PivotsOn a b W (prevKernel z) s 2) := by
    rw [← hs] at ht ⊢
    exact pick_on ht
  obtain ⟨p⟩ := hp
  by_contra! hn
  have hl (j : Fin 2) : projDim a W (lanes s (p.d j)) ≤ 1 := by
    have hh := p.first_dim j
    change projDim a W _ + 2 ≤ projDim b _ _ + 1 at hh
    have := hn _ (p.mem j)
    omega
  obtain ⟨d,hd,hd'⟩ := exists_full_lanes (p.mem 0) (p.mem 1)
  have hg : p.allLanes ⊆ lanes s d := by
    intro i hi
    rw [hd']
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    fin_cases j
    · exact Finset.mem_union_left _ hj
    · exact Finset.mem_union_right _ hj
  have hh := p.selected_dim (lanes s d) Finset.univ (fun j _ => (p.allLanes_sub j).trans hg)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  have hr := hh.trans (f.B_short_rank h hs.le hx _)
  have hm : projDim a W (lanes s d) ≤ 2 := by
    rw [hd']
    exact (projDim_union_le _ _ _ _).trans (Nat.add_le_add (hl 0) (hl 1))
  exact hn _ hd (le_antisymm hm hr)

end NullFlag

end
end OctonionRank.RankTwenty

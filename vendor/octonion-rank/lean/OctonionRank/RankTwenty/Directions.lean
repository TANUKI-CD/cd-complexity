module

public import OctonionRank.RankTwenty.Shortening

@[expose] public section

/-! Direction groups and their capacities. A group consists of the active
rows with one fixed kernel, so equality of two groups and disjointness
are easy to distinguish even with repeated first factors. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
  {k : ℕ} {U : Submodule F (ι → F)} {a : ι → Dual F V}

theorem PivotFamily.independent (D : PivotFamily a U k) : LinearIndependent F D.d := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  have he := congrFun h (D.p i)
  simp [Finset.sum_apply,D.at_p,mul_ite] at he
  exact he

theorem PivotFamily.basis_span [Fintype ι] (D : PivotFamily a U k)
    (hk : finrank F (matching a U) = k) : Submodule.span F (Set.range D.d) = matching a U := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact D.mem i
  · rw [hk,finrank_span_eq_card D.independent,Fintype.card_fin]

theorem surj_of_value {f : Dual F V} {x : V} (hx : f x ≠ 0) : Function.Surjective f := by
  intro s
  exact ⟨(s / f x) • x, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]⟩

theorem ker_dim [FiniteDimensional F V] {f : Dual F V} {x : V} (hx : f x ≠ 0) :
    finrank F f.ker + 1 = finrank F V := by
  have hh := f.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (surj_of_value hx),finrank_top,finrank_self,add_comm] at hh
  exact hh

theorem cut_dim [FiniteDimensional F V] (W : Submodule F V) {f : Dual F V}
    {x : V} (hw : x ∈ W) (hx : f x ≠ 0) :
    finrank F ↥(W ⊓ f.ker) + 1 = finrank F W := by
  have he := dim_map_inf f W
  have hh : W.map f = ⊤ := by
    rw [← range_domRestrict]
    exact range_eq_top.mpr (surj_of_value (f := f.domRestrict W) (x := ⟨x,hw⟩) hx)
  rw [hh,finrank_top,finrank_self,add_comm] at he
  exact he

variable [Fintype ι] {W : Submodule F V} {i j : ι}

def group (a : ι → Dual F V) (W : Submodule F V) (i : ι) : Finset ι := by
  classical
  exact (used a W).filter (fun j => W ⊓ (a j).ker = W ⊓ (a i).ker)

theorem mem_group : j ∈ group a W i ↔ j ∈ used a W ∧ W ⊓ (a j).ker = W ⊓ (a i).ker := by
  classical
  exact Finset.mem_filter

theorem group_sub (a : ι → Dual F V) (W : Submodule F V) (i : ι) :
    group a W i ⊆ used a W := fun _ h => (mem_group.mp h).1

theorem group_self (hi : i ∈ used a W) : i ∈ group a W i := mem_group.mpr ⟨hi,rfl⟩

theorem group_kill {x : V} (hx : x ∈ W) (h : a i x = 0) (hj : j ∈ group a W i) : a j x = 0 := by
  have he : x ∈ W ⊓ (a j).ker := (mem_group.mp hj).2.ge ⟨hx,h⟩
  exact he.2

theorem group_dichotomy (a : ι → Dual F V) (W : Submodule F V) (i j : ι) :
    group a W i = group a W j ∨ Disjoint (group a W i) (group a W j) := by
  by_cases he : W ⊓ (a i).ker = W ⊓ (a j).ker
  · left
    ext u
    rw [mem_group,mem_group,he]
  · right
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      he ((mem_group.mp hi).2.symm.trans (mem_group.mp hj).2)

theorem group_of_kernel [FiniteDimensional F V] (hi : i ∈ used a W) (hj : j ∈ used a W)
    (h : ∀ x ∈ W, a i x = 0 → a j x = 0) : j ∈ group a W i := by
  refine mem_group.mpr ⟨hj,Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · exact fun x hx => ⟨hx.1,h x hx.1 hx.2⟩
  · obtain ⟨u,hu,hi'⟩ := mem_used.mp hi
    obtain ⟨v,hv,hj'⟩ := mem_used.mp hj
    have := cut_dim W hu hi'
    have := cut_dim W hv hj'
    omega

section Octonions
variable {α β γ : ι → Form F} {P : Space F} {m : ℕ} {G H : Finset ι}

theorem Law.group_capacity [Infinite F] (h : Law α β γ) (hd : finrank F P = 3)
    (hi : i ∈ used α P) : (group α P i).card + 8 ≤ (used α P).card := by
  classical
  obtain ⟨v,hv,hi'⟩ := mem_used.mp hi
  have hd' := cut_dim P hv hi'
  have hw := h.weight_two (W := P ⊓ (α i).ker) (by omega)
  have hle : used α (P ⊓ (α i).ker) ⊆ used α P \ group α P i := by
    intro j hj
    obtain ⟨x,hx,hn⟩ := mem_used.mp hj
    exact Finset.mem_sdiff.mpr ⟨mem_used.mpr ⟨x,hx.1,hn⟩,fun hc => hn (group_kill hx.1 hx.2 hc)⟩
  have := Finset.card_le_card hle
  have := Finset.card_sdiff_add_card_eq_card (group_sub α P i)
  omega

theorem Lower.silent_card (hm : Lower α m) (hp : Singular P) (hg : G ⊆ used α P)
    {v : Vec 8 F} (hv : v ∈ P) (hv' : v ≠ 0) (hzero : ∀ i ∈ G, α i v = 0) :
    G.card + m ≤ (used α P).card := by
  classical
  have hl := hm v ⟨hv',hp _ hv⟩
  have hs : supp α v ⊆ used α P \ G :=
    fun i hi => Finset.mem_sdiff.mpr ⟨supp_subset hv hi,fun he => mem_supp.mp hi (hzero i he)⟩
  have := Finset.card_le_card hs
  have := Finset.card_sdiff_add_card_eq_card hg
  omega

theorem Lower.group_pair [DecidableEq ι] (hm : Lower α m) (hp : Singular P)
    (hd : finrank F P = 3) (i j : ι) :
    (group α P i ∪ group α P j).card + m ≤ (used α P).card := by
  obtain ⟨Y,hy,hdy,hyi⟩ := cut_space (d := 2) P (by omega) (α i)
  obtain ⟨Z,hz,hdz,hzj⟩ := cut_space (d := 1) Y (by omega) (α j)
  obtain ⟨v,hv,hv'⟩ := exists_nonzero_of_dim (W := Z) (by omega)
  have h := hy (hz hv)
  apply hm.silent_card hp (Finset.union_subset (group_sub _ _ _) (group_sub _ _ _)) h hv'
  intro k hk
  rcases Finset.mem_union.mp hk with hi|hj
  · exact group_kill h (hyi _ (hz hv)) hi
  · exact group_kill h (hzj _ hv) hj

theorem Lower.line (hm : Lower α m) (hp : Singular P) (hd : finrank F P = 3)
    (hg : G ⊆ used α P) (hr : finrank F (P.map (evaluate α G)) ≤ 2) :
    G.card + m ≤ (used α P).card := by
  have := dim_map_inf (evaluate α G) P
  obtain ⟨v,hv,hv'⟩ := exists_nonzero_of_dim (W := P ⊓ (evaluate α G).ker) (by omega)
  exact hm.silent_card hp hg hv.1 hv' (mem_evaluate_ker.mp hv.2)

theorem Lower.line_pair [DecidableEq ι] (hm : Lower α m) (hp : Singular P) (hd : finrank F P = 3)
    (hg : G ⊆ used α P) (hh : H ⊆ used α P)
    (hr : finrank F (P.map (evaluate α G)) ≤ 1) (hr' : finrank F (P.map (evaluate α H)) ≤ 1) :
    (G ∪ H).card + m ≤ (used α P).card := by
  have := dim_map_inf (evaluate α G) P
  have := dim_map_inf (evaluate α H) P
  let Y := P ⊓ (evaluate α G).ker
  let Z := P ⊓ (evaluate α H).ker
  have hy : Y ≤ P := inf_le_left
  have hz : Z ≤ P := inf_le_left
  have hu := dim_inf_in hy hz
  have hY : 2 ≤ finrank F Y := by unfold Y; omega
  have hZ : 2 ≤ finrank F Z := by unfold Z; omega
  obtain ⟨v,hv,hv'⟩ := exists_nonzero_of_dim (W := Y ⊓ Z) (by omega)
  refine hm.silent_card hp (Finset.union_subset hg hh) (hy hv.1) hv' ?_
  intro i hi
  exact (Finset.mem_union.mp hi).elim (mem_evaluate_ker.mp hv.1.2 i) (mem_evaluate_ker.mp hv.2.2 i)

end Octonions
end
end OctonionRank.RankTwenty

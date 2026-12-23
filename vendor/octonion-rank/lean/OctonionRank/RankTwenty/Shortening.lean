module

public import OctonionRank.RankTwenty.Pivots

@[expose] public section

/-! Cut a subspace down to inputs locally supported on a specified set.
The kernel of the full local evaluation is retained in the cut. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
  {s G H : Finset ι} {a : ι → Dual F V} {W : Submodule F V}

def lanes (s : Finset ι) (d : s → F) : Finset ι := by
  classical
  exact (Finset.univ.filter fun i : s => d i ≠ 0).image Subtype.val

theorem mem_lanes {d : s → F} {j : ι} :
    j ∈ lanes s d ↔ ∃ hj : j ∈ s, d ⟨j,hj⟩ ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i.property,(Finset.mem_filter.mp hi).2⟩
  · rintro ⟨hj,h⟩
    exact Finset.mem_image.mpr ⟨⟨_,hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem lanes_sub (s : Finset ι) (d : s → F) : lanes s d ⊆ s := by
  intro i hi
  exact (mem_lanes.mp hi).choose

theorem lanes_mem {d : s → F} {i : s} : (i : ι) ∈ lanes s d ↔ d i ≠ 0 :=
  ⟨fun h => (mem_lanes.mp h).choose_spec, fun h => mem_lanes.mpr ⟨i.property,h⟩⟩

variable [DecidableEq ι]

def shortened (a : ι → Dual F V) (W : Submodule F V) (s G : Finset ι) : Submodule F V :=
  W ⊓ (evaluate a (s \ G)).ker

theorem short_le (a : ι → Dual F V) (W : Submodule F V) (s G : Finset ι) :
    shortened a W s G ≤ W := inf_le_left

theorem mem_short {v : V} :
    v ∈ shortened a W s G ↔ v ∈ W ∧ ∀ i ∈ s, i ∉ G → a i v = 0 := by
  simp [shortened,evaluate_zero]

theorem short_mono (a : ι → Dual F V) (W : Submodule F V) (s : Finset ι) (h : G ⊆ H) :
    shortened a W s G ≤ shortened a W s H := by
  intro v hv
  obtain ⟨hw,hv⟩ := mem_short.mp hv
  exact mem_short.mpr ⟨hw,fun i hi hn => hv i hi (fun hg => hn (h hg))⟩

theorem ker_short (h : (evaluate a s).ker ≤ W) (G : Finset ι) :
    (evaluate a s).ker ≤ shortened a W s G :=
  le_inf h (ker_mono a Finset.sdiff_subset)

theorem mem_short_map {v : s → F} :
    v ∈ (shortened a W s G).map (evaluate a s) ↔
      v ∈ W.map (evaluate a s) ∧ ∀ i : s, (i : ι) ∉ G → v i = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hw,hh⟩ := mem_short.mp hx
    exact ⟨⟨x,hw,rfl⟩,fun i hi => hh i i.property hi⟩
  · rintro ⟨⟨x,hx,rfl⟩,hh⟩
    exact ⟨x,mem_short.mpr ⟨hx,fun i hi hn => hh ⟨i,hi⟩ hn⟩,rfl⟩

theorem short_rank [FiniteDimensional F V] (h : (evaluate a s).ker ≤ W) (G : Finset ι) :
    finrank F ((shortened a W s G).map (evaluate a s)) + finrank F (evaluate a s).ker =
    finrank F (shortened a W s G) := dim_map_of_le _ (ker_short h G)

theorem short_card [Fintype ι] (a : ι → Dual F V) (W : Submodule F V)
    (s G : Finset ι) :
    (used a (shortened a W s G)).card + s.card ≤ G.card + Fintype.card ι := by
  have h : used a (shortened a W s G) ∩ s ⊆ G := by
    intro i hi
    obtain ⟨hu,hs⟩ := Finset.mem_inter.mp hi
    obtain ⟨v,hv,h⟩ := mem_used.mp hu
    by_contra hn
    exact h ((mem_short.mp hv).2 i hs hn)
  exact (used_plus_outside _ _ _).trans (Nat.add_le_add_right (Finset.card_le_card h) _)

theorem short_local [Fintype ι] {v : V} (hv : v ∈ shortened a W s G) :
    supp a v ∩ s ⊆ G := by
  intro i hi
  obtain ⟨hi,hs⟩ := Finset.mem_inter.mp hi
  by_contra hn
  exact mem_supp.mp hi ((mem_short.mp hv).2 i hs hn)

theorem short_support [Fintype ι] {v : V} (hv : v ∈ shortened a W s G)
    (h : v ∈ (evaluate a sᶜ).ker) : supp a v ⊆ G := by
  have hs : supp a v ⊆ s := by simpa using supp_ker_subset h
  exact fun _ hi => short_local hv (Finset.mem_inter.mpr ⟨hi,hs hi⟩)

variable {B : Type*} [AddCommGroup B] [Module F B] {b : ι → Dual F B} {P : Submodule F B}

theorem matching_short {d : s → F}
    (hd : d ∈ matching (restricted a W s) (P.map (evaluate b s))) :
    (scaleRows (restricted a W s) d).range ≤
      (shortened b P s (lanes s d)).map (evaluate b s) := by
  rintro _ ⟨w,rfl⟩
  apply mem_short_map.mpr
  refine ⟨mem_matching.mp hd w,?_⟩
  intro i hi
  have hz : d i = 0 := by by_contra hn; exact hi (lanes_mem.mpr hn)
  rw [scaleRows_apply,hz,zero_mul]

omit [DecidableEq ι] in
theorem scaling_ker (a : ι → Dual F V) (W : Submodule F V) (s : Finset ι) (d : s → F) :
    (scaleRows (restricted a W s) d).ker = ((evaluate a (lanes s d)).domRestrict W).ker := by
  ext v
  constructor
  · intro hv
    change (v : V) ∈ (evaluate a (lanes s d)).ker
    apply mem_evaluate_ker.mpr
    intro i hi
    obtain ⟨hi,hni⟩ := mem_lanes.mp hi
    exact (mul_eq_zero.mp (congrFun (mem_ker.mp hv) ⟨i,hi⟩)).resolve_left hni
  · intro hv
    change (v : V) ∈ (evaluate a (lanes s d)).ker at hv
    apply mem_ker.mpr
    funext i
    by_cases h : d i = 0
    · exact (congrArg (fun t => t * a i v) h).trans (zero_mul _)
    rw [scaleRows_apply,restricted_apply,mem_evaluate_ker.mp hv i (lanes_mem.mpr h),mul_zero]
    rfl

omit [DecidableEq ι] in
theorem lanes_rank [FiniteDimensional F V] (a : ι → Dual F V) (W : Submodule F V)
    (s : Finset ι) (d : s → F) :
    finrank F (W.map (evaluate a (lanes s d))) =
      finrank F (scaleRows (restricted a W s) d).range := by
  have h := (scaleRows (restricted a W s) d).finrank_range_add_finrank_ker
  rw [scaling_ker] at h
  rw [← range_domRestrict]
  exact Nat.add_right_cancel (((evaluate a (lanes s d)).domRestrict W).finrank_range_add_finrank_ker.trans h.symm)

end
end OctonionRank.RankTwenty

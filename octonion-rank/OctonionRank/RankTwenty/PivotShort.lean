module

public import OctonionRank.RankTwenty.Directions

@[expose] public section

/-! Shortening in the presence of several matches. -/
namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
  {k : ℕ} {a b : ι → Form F} {W P : Space F} {s G : Finset ι}

abbrev PivotsOn (a b : ι → Form F) (W P : Space F) (s : Finset ι) (k : ℕ) :=
  PivotFamily (restricted a W s) (P.map (evaluate b s)) k

omit [DecidableEq ι] in
theorem pick_on {a b : ι → Form F} {W P : Space F} {k : ℕ}
    (h : k ≤ matchDim a b W P (used a W)) :
    Nonempty (PivotsOn a b W P (used a W) k) := get_pivots h (restricted_live a W)

namespace PivotFamily
variable (D : PivotsOn a b W P s k)

omit [DecidableEq ι] [Fintype ι] in
theorem first_dim (j : Fin k) :
    finrank F (W.map (evaluate a (lanes s (D.d j)))) + k ≤
      finrank F (P.map (evaluate b s)) + 1 := by
  rw [lanes_rank]
  exact D.range_bound j

omit [Fintype ι] in
theorem second_dim (j : Fin k) :
    finrank F (W.map (evaluate a (lanes s (D.d j)))) ≤
      finrank F ((shortened b P s (lanes s (D.d j))).map (evaluate b s)) := by
  rw [lanes_rank]
  exact Submodule.finrank_mono (matching_short (D.mem j))

omit [Fintype ι] in
theorem selected_dim (G : Finset ι) (J : Finset (Fin k))
    (hj : ∀ j ∈ J, lanes s (D.d j) ⊆ G) :
    J.card ≤ finrank F ((shortened b P s G).map (evaluate b s)) := by
  let U := (shortened b P s G).map (evaluate b s)
  let f : Fin k → Dual F U := fun j => (LinearMap.proj (D.p j)).domRestrict U
  refine singleton_bound (a := f) ?_
  intro j hJ
  obtain ⟨v,hv⟩ := D.at_one j
  let u := scaleRows (restricted a W s) (D.d j) v
  have hu : u ∈ U := by
    apply mem_short_map.mpr
    refine ⟨mem_matching.mp (D.mem j) v,fun i hi => ?_⟩
    have hn : D.d j i = 0 := by
      by_contra he
      exact hi (hj j hJ (lanes_mem.mpr he))
    exact (congrArg (fun t => t * a i v) hn).trans (zero_mul _)
  refine ⟨⟨u,hu⟩,?_,?_⟩
  · change u (D.p j) ≠ 0
    simp [u,scaleRows_apply,D.at_p,hv]
  · intro i _ hi
    change u (D.p i) = 0
    simp [u,scaleRows_apply,D.at_p,hi]

omit [DecidableEq ι] in
theorem lanes_group (hs : s = used a W) (hd : finrank F (P.map (evaluate b s)) = k)
    (j : Fin k) : lanes s (D.d j) ⊆ group a W (D.p j) := by
  intro i hi
  obtain ⟨his,hni⟩ := mem_lanes.mp hi
  exact group_of_kernel (hs.le (D.p j).property) (hs.le his)
    (fun v hv he => D.supported hd j (i := ⟨i,his⟩) hni ⟨v,hv⟩ he)

theorem groups_dim (hs : s = used a W) (hd : finrank F (P.map (evaluate b s)) = k)
    (G : Finset ι) (J : Finset (Fin k))
    (hj : ∀ j ∈ J, group a W (D.p j) ⊆ G) :
    J.card ≤ finrank F ((shortened b P s G).map (evaluate b s)) :=
  D.selected_dim G J (fun j h => (D.lanes_group hs hd j).trans (hj j h))

theorem pair_dim (hs : s = used a W) (hd : finrank F (P.map (evaluate b s)) = k)
    (i j : Fin k) (hne : i ≠ j) :
    2 ≤ finrank F ((shortened b P s (group a W (D.p i) ∪ group a W (D.p j))).map
      (evaluate b s)) := by
  suffices h : ({i,j} : Finset (Fin k)).card ≤ finrank F
      ((shortened b P s (group a W (D.p i) ∪ group a W (D.p j))).map (evaluate b s)) by
    simpa [hne] using h
  apply D.groups_dim hs hd
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem triple_dim (hs : s = used a W) (hd : finrank F (P.map (evaluate b s)) = k)
    (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    3 ≤ finrank F ((shortened b P s
      (group a W (D.p i) ∪ group a W (D.p j) ∪ group a W (D.p l))).map (evaluate b s)) := by
  suffices h : ({i,j,l} : Finset (Fin k)).card ≤ finrank F ((shortened b P s
      (group a W (D.p i) ∪ group a W (D.p j) ∪ group a W (D.p l))).map (evaluate b s)) by
    simpa [hij,hil,hjl] using h
  apply D.groups_dim hs hd
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact Finset.subset_union_right

end PivotFamily

theorem two_on_line {m : ℕ} (hm : Lower a m) (hw : Singular W) (hd : finrank F W = 3)
    (hp : finrank F (P.map (evaluate b (used a W))) ≤ 3)
    (ht : 2 ≤ matchDim a b W P (used a W)) :
    ∃ G : Finset ι, G.card + m ≤ (used a W).card ∧
      2 ≤ finrank F ((shortened b P (used a W) G).map (evaluate b (used a W))) := by
  obtain ⟨D⟩ := pick_on ht
  let t := used a W
  let g (j : Fin 2) := lanes t (D.d j)
  by_cases h : ∃ j, 2 ≤ finrank F (W.map (evaluate a (g j)))
  · obtain ⟨j,hj⟩ := h
    refine ⟨g j,hm.line hw hd (lanes_sub _ _) ?_,hj.trans (D.second_dim j)⟩
    have hh := D.first_dim j
    change finrank F (W.map (evaluate a (g j))) + 2 ≤ _ at hh
    omega
  push Not at h
  refine ⟨g 0 ∪ g 1,hm.line_pair hw hd (lanes_sub _ _) (lanes_sub _ _)
    (Nat.le_of_lt_succ (h 0)) (Nat.le_of_lt_succ (h 1)),?_⟩
  have he : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  refine he.ge.trans (D.selected_dim _ Finset.univ ?_)
  intro j _
  fin_cases j
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

end
end OctonionRank.RankTwenty

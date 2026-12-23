module

public import OctonionRank.RankTwenty.PencilBlocks

@[expose] public section

/-! Counting those groups that carry a nonzero line on a rank-seven
side. The dimensions add by lifting each group separately. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P : Space F}
  {s G H : LabelSet} {D : Finset LabelSet}

theorem projDim_union (b : Factors F) (P : Space F) (G H : LabelSet) :
    projDim b P (G ∪ H) =
      projDim b P H + projDim b (P ⊓ (evaluate b H).ker) G := by
  have h := projDim_add b P (G ∪ H)
  rw [Finset.union_comm,ker_union,← inf_assoc] at h
  rw [Finset.union_comm] at h
  have := projDim_add b P H
  have := projDim_add b (P ⊓ (evaluate b H).ker) G
  omega

theorem FullBlock.projDim_union (h : FullBlock b P s G) (hh : H ⊆ s) (hd : Disjoint G H) :
    projDim b P (G ∪ H) = projDim b P G + projDim b P H := by
  have he : (P ⊓ (evaluate b H).ker).map (evaluate b G) = P.map (evaluate b G) := by
    refine le_antisymm (Submodule.map_mono inf_le_left) ?_
    rw [← h.image]
    apply Submodule.map_mono
    exact le_inf h.inside (ker_mono b fun i hi =>
      Finset.mem_sdiff.mpr ⟨hh hi,fun h' => Finset.disjoint_left.mp hd h' hi⟩)
  rw [RankTwenty.projDim_union,add_comm,projDim,he]
  rfl

theorem groups_biUnion_sub (hd : D ⊆ groups a W) :
    D.biUnion (fun G => G) ⊆ used a W := by
  intro i hi
  obtain ⟨G,hG,h⟩ := Finset.mem_biUnion.mp hi
  exact groups_sub (hd hG) h

theorem groups_biUnion_disjoint (hd : D ⊆ groups a W) (hg : G ∈ groups a W) (hn : G ∉ D) :
    Disjoint G (D.biUnion (fun H => H)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hm
  obtain ⟨H,hH,h⟩ := Finset.mem_biUnion.mp hm
  exact Finset.disjoint_left.mp (groups_disjoint hg (hd hH) (fun he => hn (he.symm ▸ hH))) hi h

theorem fullBlocks_sum (h : ∀ G ∈ groups a W, FullBlock b P (used a W) G)
    (hd : D ⊆ groups a W) :
    projDim b P (D.biUnion (fun G => G)) = ∑ G ∈ D, projDim b P G := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.sum_empty]
    exact projDim_zero.mpr (by simp)
  | @insert G D hn ih =>
    have h₀ := Finset.insert_subset_iff.mp hd
    rw [Finset.biUnion_insert,Finset.sum_insert hn]
    exact ((h G h₀.1).projDim_union (groups_biUnion_sub h₀.2)
      (groups_biUnion_disjoint h₀.2 h₀.1 hn)).trans (congrArg (_ + ·) (ih h₀.2))

structure Side (a b : Factors F) (W P : Space F) : Prop where
  pencil : Pencil W
  rank : localRank b (used a W) = 7
  proj : projDim b P (used a W) = 5
  block : ∀ G ∈ groups a W, FullBlock b P (used a W) G
  line : ∀ G ∈ groups a W, projDim b P G ≤ 1
  singular : ∀ G ∈ groups a W, Singular (evaluate b (used a W \ G)).ker

theorem Law.sideN [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hw : Pencil W) (ht : Tight a b c W) (hr : localRank b (used a W) = 7) :
    Side a b W (fanN W) where
  pencil := hw
  rank := hr
  proj := by unfold projDim; have := (h.fan_ranks hw).1; omega
  block _ hg := (h.group_balance hw ht hg).1
  line _ hg := (h.group_one h2 hm hw ht hg).1 hr
  singular _ hg := by
    obtain ⟨x,_,hx,hb,_⟩ := h.group_ker hw hg
    exact (next_singular hx.1).restrict hb

theorem Law.sideP [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hw : Pencil W) (ht : Tight a b c W) (hr : localRank c (used a W) = 7) :
    Side a c W (fanP W) where
  pencil := hw
  rank := hr
  proj := by unfold projDim; have := (h.fan_ranks hw).2; omega
  block _ hg := (h.group_balance hw ht hg).2.1
  line _ hg := (h.group_one h2 hm hw ht hg).2 hr
  singular _ hg := by
    obtain ⟨x,_,hx,_,hc⟩ := h.group_ker hw hg
    exact (prev_singular hx.1).restrict hc

def live (a b : Factors F) (W P : Space F) : Finset LabelSet :=
  (groups a W).filter fun G => 0 < projDim b P G

theorem mem_live : G ∈ live a b W P ↔ G ∈ groups a W ∧ 0 < projDim b P G := Finset.mem_filter

theorem live_sub (a b : Factors F) (W P : Space F) : live a b W P ⊆ groups a W :=
  Finset.filter_subset _ _

theorem live_pw (a b : Factors F) (W P : Space F) :
    (↑(live a b W P) : Set LabelSet).PairwiseDisjoint (fun G => G) :=
  fun _ hg _ hh hn => groups_disjoint (mem_live.mp hg).1 (mem_live.mp hh).1 hn

theorem live_sum_le (a b : Factors F) (W P : Space F) :
    ∑ G ∈ live a b W P, G.card ≤ (used a W).card := by
  have := Finset.card_biUnion (live_pw a b W P)
  exact this.ge.trans (Finset.card_le_card (groups_biUnion_sub (live_sub a b W P)))

theorem live_cover {v : Vec 8 F} {i : Labels} (hv : v ∈ P) (hi : i ∈ used a W)
    (he : b i v ≠ 0) : ∃ G ∈ live a b W P, i ∈ G := by
  obtain ⟨G,hg,hj⟩ := groups_contains hi
  exact ⟨G,mem_live.mpr ⟨hg,projDim_pos.mpr ⟨i,hj,mem_used.mpr ⟨v,hv,he⟩⟩⟩,hj⟩

namespace Side
variable (h : Side a b W P)
include h

theorem one (hg : G ∈ live a b W P) : projDim b P G = 1 :=
  le_antisymm (h.line G (mem_live.mp hg).1) (mem_live.mp hg).2

theorem count : (live a b W P).card = 5 := by
  have hh := fullBlocks_sum h.block (Finset.Subset.refl _)
  rw [groups_union,h.proj] at hh
  have hs : ∑ G ∈ live a b W P, projDim b P G = ∑ G ∈ groups a W, projDim b P G := by
    apply Finset.sum_subset (live_sub _ _ _ _)
    intro G hg hn
    exact Nat.eq_zero_of_not_pos fun hp => hn (mem_live.mpr ⟨hg,hp⟩)
  have he : ∑ G ∈ live a b W P, projDim b P G = ∑ _G ∈ live a b W P, 1 :=
    Finset.sum_congr rfl (fun _ hg => h.one hg)
  rw [hs,← hh] at he
  simpa using he.symm

theorem lifted_pencil (hg : G ∈ live a b W P) : Pencil (evaluate b (used a W \ G)).ker := by
  have hm := (mem_live.mp hg).1
  refine ⟨h.singular _ hm,?_⟩
  rw [(h.block _ hm).ker_dim,h.one hg]
  have := localRank_add8 b (used a W)
  have := h.rank
  omega

theorem size {n : ℕ} (hb : Capacity b 2 n) (hg : G ∈ live a b W P) :
    n + (used a W).card ≤ 19 + G.card := by
  have hp := h.lifted_pencil hg
  have hl := hb _ hp.sing hp.dim
  have hs := used_ker_bound b (used a W \ G)
  rw [show Fintype.card Labels = 19 from Fintype.card_fin _] at hs
  have := Finset.card_sdiff_add_card_eq_card (groups_sub (mem_live.mp hg).1)
  omega

theorem size_all {n : ℕ} (hb : Capacity b 2 n) :
    5 * (n + (used a W).card) ≤ 5 * 19 + (used a W).card := by
  have hh := Finset.sum_le_sum (s := live a b W P) (fun G hg => h.size hb hg)
  rw [Finset.sum_add_distrib (f := fun _ => (19 : ℕ)) (g := fun G : LabelSet => G.card),
    Finset.sum_const,Finset.sum_const,h.count,smul_eq_mul,
    smul_eq_mul] at hh
  exact hh.trans (Nat.add_le_add_left (live_sum_le _ _ _ _) _)

end Side
end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.Support

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap Matrix
noncomputable section
variable {F ι : Type*} [Field F]

def rows (a : ι → Form F) (s : Finset ι) : Matrix s (Fin 8) F :=
  fun i j => a i (Pi.single j 1)

theorem rows_lin (a : ι → Form F) (s : Finset ι) : (rows a s).mulVecLin = evaluate a s := by
  apply LinearMap.ext
  intro x
  funext i
  exact (linear_apply_eq_dot (a i) x).symm

@[simp] theorem rank_rows (a : ι → Form F) (s : Finset ι) : (rows a s).rank = localRank a s := by
  rw [Matrix.rank,rows_lin]
  rfl

variable {s : Finset ι} {a b c : ι → Form F} {x : Vec 8 F} {W : Space F}

theorem OnSpace.factor [DecidableEq ι] (h : OnSpace W s a b c) (hx : x ∈ W) :
    firstSlice zornTensor x =
      (rows c s)ᵀ * diagonal (fun i : s => a i x) * rows b s := by
  ext o j
  have hs := h x hx (Pi.single j 1) (Pi.single o 1)
  rw [tri,dot_single] at hs
  rw [firstSlice,eval_zornTensor,hs,Matrix.mul_apply]
  refine (Finset.sum_coe_sort s (fun i =>
    a i x * b i (Pi.single j 1) * c i (Pi.single o 1))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_diagonal,transpose_apply]
  simp only [rows]
  ring

theorem OnSpace.ranks (h : OnSpace W s a b c) (hx : x ∈ W)
    (ha : ∀ i ∈ s, a i x ≠ 0) :
    (firstSlice zornTensor x).rank ≤ localRank b s ∧
    (firstSlice zornTensor x).rank ≤ localRank c s ∧
    localRank b s + localRank c s ≤ s.card + (firstSlice zornTensor x).rank := by
  classical
  let D := diagonal (fun i : s => a i x)
  have hd : D.det ≠ 0 := by
    rw [show D = _ from rfl, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ha i i.property
  have he := Matrix.rank_mul_eq_left_of_det_ne_zero D (rows c s)ᵀ hd
  rw [rank_transpose,rank_rows] at he
  have hf : firstSlice zornTensor x = (rows c s)ᵀ * D * rows b s := h.factor hx
  rw [hf]
  refine ⟨(Matrix.rank_mul_le_right _ _).trans_eq (rank_rows _ _),
    (Matrix.rank_mul_le_left _ _).trans_eq he, ?_⟩
  have hm := Matrix.rank_mul_ge ((rows c s)ᵀ * D) (rows b s)
  rw [he,rank_rows,Fintype.card_coe] at hm
  omega

variable [Fintype ι]

theorem Law.slice (h : Law a b c) (x : Vec 8 F) :
    ∀ y z, tri x y z = ∑ i ∈ supp a x, a i x * b i y * pull c trEquiv i z := by
  intro y z
  rw [h.onSpace x Submodule.mem_top]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
    by rw [notMem_supp.mp hi,zero_mul,zero_mul])).symm

theorem Law.ranks (h : Law a b c) (x : Vec 8 F) :
    (firstSlice zornTensor x).rank ≤ localRank b (supp a x) ∧
    (firstSlice zornTensor x).rank ≤ localRank c (supp a x) ∧
    localRank b (supp a x) + localRank c (supp a x) ≤
      (supp a x).card + (firstSlice zornTensor x).rank := by
  have hs : used a (Submodule.span F {x}) ⊆ supp a x := by
    apply used_le.mpr
    intro i hi y hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul,notMem_supp.mp hi, smul_zero]
  simpa only [localRank_pull] using (h.restrict hs).ranks
    (Submodule.mem_span_singleton_self x) (fun _ hi => mem_supp.mp hi)

theorem Law.null_ranks (h : Law a b c) (hx : x ≠ 0) (hn : zornNorm x = 0) :
    4 ≤ localRank b (supp a x) ∧ 4 ≤ localRank c (supp a x) ∧
    localRank b (supp a x) + localRank c (supp a x) ≤ (supp a x).card + 4 := by
  simpa only [firstSlice_zorn_rank_at_null hx hn] using h.ranks x

theorem Law.four (h : Law a b c) (hx : x ≠ 0) (hn : zornNorm x = 0) :
    4 ≤ (supp a x).card := (h.null_ranks hx hn).1.trans (localRank_le _ _)

theorem Law.eight (h : Law a b c) (hn : zornNorm x ≠ 0) :
    8 ≤ (supp a x).card := by
  exact (firstSlice_zorn_rank_at_regular hn).symm.le.trans
    ((h.ranks x).1.trans (localRank_le _ _))

theorem Law.weight (h : Law a b c) (hx : x ≠ 0) : 4 ≤ (supp a x).card := by
  by_cases hn : zornNorm x = 0
  · exact h.four hx hn
  exact le_trans (by decide : 4 ≤ 8) (h.eight hn)

theorem Law.separates (h : Law a b c) : Function.Injective (evaluate a Finset.univ) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro v hv
  by_contra hn
  have hl := h.weight hn
  have hu := supp_ker_bound (mem_ker.mpr hv)
  rw [Finset.card_univ] at hu
  omega

theorem Law.nonempty (h : Law a b c) (hW : W ≠ ⊥) : (used a W).Nonempty := by
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  apply Finset.card_pos.mp
  have := (h.weight hv').trans (Finset.card_le_card (supp_subset hv))
  omega

theorem Law.generic [Infinite F] (h : Law a b c) (hW : W ≠ ⊥) :
    ∃ x ∈ W, x ≠ 0 ∧ supp a x = used a W := by
  obtain ⟨x,hx,he⟩ := generic_input a W
  refine ⟨x,hx,?_,he⟩
  intro hz
  rw [hz,supp_zero] at he
  exact (h.nonempty hW).ne_empty he.symm

theorem Law.generic_ranks [Infinite F] (h : Law a b c) (hw : Singular W) (hW : W ≠ ⊥) :
    localRank b (used a W) + localRank c (used a W) ≤ (used a W).card + 4 := by
  obtain ⟨x,hx,hn,he⟩ := h.generic hW
  rw [← he]
  exact (h.null_ranks hn (hw _ hx)).2.2

end
end OctonionRank.RankTwenty

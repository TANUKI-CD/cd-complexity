module

public import OctonionRank.RankTwenty.SixOffDiagonal

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {l : Fin 3 → Labels} {r t : Fin 3 → Vec 8 F}


theorem group_scalars {k : Labels} (hi : i ∈ group a W k) (hj : j ∈ group a W k) :
    ∃ q : F, q ≠ 0 ∧ ∀ w ∈ W, a i w = q * a j w := by
  obtain ⟨q,hq⟩ := form_proportional (p := a i) (q := a j) (W := W) fun _ hw h =>
    group_kill hw ((mem_group.mp hj).2.le ⟨hw,h⟩).2 hi
  refine ⟨q,?_,hq⟩
  obtain ⟨w,hw,hn⟩ := mem_used.mp (group_sub _ _ _ hi)
  intro h
  exact hn (by rw [hq _ hw,h,zero_mul])

theorem pair_of_relations {i j : s} (hne : i ≠ j) (q : F)
    (he : ∀ d ∈ relations b s, d i = q * d j) :
    ∃ u, b i u ≠ 0 ∧ supp b u ∩ s ⊆ {(i : Labels),(j : Labels)} := by
  let f : s → F := Pi.single i 1 - Pi.single j q
  have ho (d) (hd : d ∈ relations b s) : (∑ k : s, d k * f k) = 0 := by
    unfold f
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,Pi.single_apply,mul_ite,mul_zero]
    simp [he d hd,mul_comm]
  obtain ⟨u,hu⟩ := of_orth_relations ho
  refine ⟨u,?_,?_⟩
  · change evaluate b s u i ≠ 0
    rw [hu]
    simp [f,hne]
  intro n hn
  obtain ⟨hm,hs⟩ := Finset.mem_inter.mp hn
  by_contra ht
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  have h₁ : (⟨n,hs⟩ : s) ≠ i := fun h => ht.1 (congrArg Subtype.val h)
  have h₂ : (⟨n,hs⟩ : s) ≠ j := fun h => ht.2 (congrArg Subtype.val h)
  apply mem_supp.mp hm
  change evaluate b s u ⟨n,hs⟩ = 0
  rw [hu]
  simp [f,h₁,h₂]

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


omit [Infinite F] in
theorem B_local_mem (hi : i ∈ used a W) (hu : supp b u ∩ s ⊆ group a W i) :
    u ∈ prevKernel z := by
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  have hz : z ∈ commonP (W ⊓ (evaluate a (group a W i)).ker) :=
    mem_P_iff.mpr (inf_le_left.trans h.flag.right)
  apply mem_prev.mpr
  refine hp.incident (mem_N.mpr fun _ hw =>
    ker_of_support h.six.law h.active.le hw (mem_evaluate_ker.mpr ?_)) hz
  intro j hj
  exact notMem_supp.mp fun hn => (Finset.mem_sdiff.mp hj).2
    (hu (Finset.mem_inter.mpr ⟨hn,(Finset.mem_sdiff.mp hj).1⟩))

variable (hz : z ∉ Z) (e : BThree a b W z s l r) (hy : zornPolar x y = 1)
include hz e hy


theorem B_no_double {k n : Labels} (hk : k ∈ used a W)
    (hi : i ∈ group a W k) (hj : j ∈ group a W k)
    (hi' : i ∈ group c Z n) (hj' : j ∈ group c Z n) : i = j := by
  by_contra hn
  let i' : s := ⟨i,h.active.le (group_sub _ _ _ hi)⟩
  let j' : s := ⟨j,h.active.le (group_sub _ _ _ hj)⟩
  obtain ⟨q,_,hq⟩ := group_scalars hi hj
  obtain ⟨p,_,hp⟩ := group_scalars hi' hj'
  have he : ∀ d ∈ relations b s, d i' = q * p * d j' := by
    rw [← h.products_eq hz e hy]
    rintro _ ⟨m,_,rfl⟩
    rw [rowProducts_apply,rowProducts_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change a i _ * c i _ = q * p * (a j _ * c j _)
    rw [hq _ (e.basis.mem _),hp _ (m t).property]
    ring
  obtain ⟨u,hu,hs⟩ := pair_of_relations (show i' ≠ j' from
    fun h => hn (congrArg Subtype.val h)) (q*p) he
  have hm := h.B_local_mem hk (hs.trans (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)))
  have hn' : u ∉ Submodule.span F {x} := by
    intro hh
    exact hu (mem_evaluate_ker.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr
      h.silent hh) _ i'.property)
  have hl := (h.B_local_three hz hm hn').trans (Finset.card_le_card hs)
  change 3 ≤ ({i,j} : LabelSet).card at hl
  rw [Finset.card_pair hn] at hl
  omega


end SixCut

end
end OctonionRank.RankTwenty

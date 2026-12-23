module

public import OctonionRank.RankTwenty.FourChainKill

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}

def tangentCut (b : Factors F) (x : Vec 8 F) (I s : LabelSet) :=
  tangent x ⊓ (evaluate b (I \ s)).ker

def shifted (b : Factors F) (x : Vec 8 F) (I : LabelSet) {s : LabelSet} (δ : s → F) :=
  ((tangentCut b x I s).map (evaluate b s)).map (times δ)

namespace Four
variable (h : Four a b c x I)
include h


theorem B_kernel : (evaluate b I).ker = Submodule.span F {x} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr h.silent)
  rw [← commonP_next h.base]
  exact h.law.ker_usedC h.C_sub

theorem tangent_trim (hu : u ∈ tangentCut b x I s) (hv : v ∈ nextKernel x) (p : Vec 8 F) :
    cyc p u v = ∑ i ∈ s, a i p * b i u * c i v := by
  apply h.law.product_sum
  intro i hi
  obtain ⟨hb,hc⟩ := Finset.mem_inter.mp hi
  by_contra he
  exact mem_supp.mp hb (mem_evaluate_ker.mp hu.2 _ (Finset.mem_sdiff.mpr ⟨h.C_supp hv hc,he⟩))

theorem tangent_rank (s : LabelSet) :
    6 ≤ projDim b (tangentCut b x I s) s + (I \ s).card := by
  let Y := tangentCut b x I s
  have hl : Y ⊓ (evaluate b s).ker ≤ Submodule.span F {x} := by
    rw [← h.B_kernel]
    intro u hu
    apply mem_evaluate_ker.mpr
    intro i hi
    by_cases hh : i ∈ s
    · exact mem_evaluate_ker.mp hu.2 _ hh
    exact mem_evaluate_ker.mp hu.1.2 _ (Finset.mem_sdiff.mpr ⟨hi,hh⟩)
  have hh := Submodule.finrank_mono hl
  rw [finrank_span_singleton h.base.1] at hh
  have hr := projDim_add b (tangent x) (I \ s)
  change projDim b (tangent x) _ + finrank F Y = _ at hr
  have := tangent_dim h.base.1
  have := projDim_le_card b (tangent x) (I \ s)
  have := projDim_add b Y s
  change 6 ≤ projDim b Y s + _
  omega

theorem shifted_dim (hδ : ∀ j, δ j ≠ 0) :
    6 ≤ finrank F (shifted b x I δ) + (I \ s).card := by
  rw [shifted,dim_map (times δ) (times_inj hδ)]
  exact h.tangent_rank s

theorem tangent_shift (hu : u ∈ tangentCut b x I s) (hv : v ∈ tangentCut b x I s)
    (hδ : ∀ j, δ j ≠ 0) (he : times δ (evaluate b s u) = times ε (evaluate b s v))
    (hp : p ∈ nextKernel x) (hq : q ∈ nextKernel x)
    (hs : ∀ j : s, c j q = ε j / δ j * c j p) (w : Vec 8 F) :
    cyc w u p = cyc w v q := by
  rw [h.tangent_trim hu hp,h.tangent_trim hv hq]
  apply Finset.sum_congr rfl
  intro i hi
  let j : s := ⟨i,hi⟩
  have he' : b i u * δ j = b i v * ε j := congrFun he j
  have hh : b i u = b i v * (ε j / δ j) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff (hδ j)).mpr he'
  rw [hs j,hh]
  ring

end Four

end
end OctonionRank.RankTwenty

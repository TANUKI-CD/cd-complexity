module

public import OctonionRank.RankTwenty.SixFullImage

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


/-- For the multiplier d, take differences of A and C evaluations
on arbitrary inputs, including inputs outside the two cuts. -/
def residual (a c : Factors F) {s : LabelSet} (d : s → F) :
    Labels → Dual F (Vec 8 F × Vec 8 F) := fun i =>
  if h : i ∈ s then d ⟨i,h⟩ • ((a i).comp (LinearMap.fst F _ _)) -
    ((c i).comp (LinearMap.snd F _ _)) else 0

theorem residual_apply (hi : i ∈ s) (t : Vec 8 F × Vec 8 F) :
    residual a c d i t = d ⟨i,hi⟩ * a i t.1 - c i t.2 := by
  simp only [residual,hi,↓reduceDIte]
  rfl

theorem residual_ker {t : Vec 8 F × Vec 8 F} (ht : t ∈ (evaluate (residual a c d) s).ker) :
    Fits a c d t.1 t.2 := by
  intro i
  have he := mem_evaluate_ker.mp ht _ i.property
  rw [residual_apply i.property,sub_eq_zero] at he
  exact he.symm

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (r : FullFit a c W Z s d)
include r


theorem residual_dim : finrank F (evaluate (residual a c d) s).ker ≤ 4 := by
  let K := (evaluate (residual a c d) s).ker
  let e := LinearMap.snd F (Vec 8 F) (Vec 8 F)
  have he : K.map e ≤ nextKernel x := by
    rintro _ ⟨t,ht,rfl⟩
    exact h.agree_all r (residual_ker ht)
  have hz : K ⊓ e.ker = ⊥ := by
    apply bot_unique
    intro t ht
    have h₀ : t.2 = 0 := mem_ker.mp ht.2
    have hv : t.1 ∈ (evaluate a s).ker := by
      apply mem_evaluate_ker.mpr
      intro i hi
      have hh := fits_iff.mp (residual_ker ht.1) i hi
      rw [h₀,map_zero,eq_comm] at hh
      exact (mul_eq_zero.mp hh).resolve_left (h.full_live r _)
    exact (Submodule.mem_bot F).mpr (Prod.ext ((Submodule.mem_bot F).mp (h.A_ker.le hv)) h₀)
  have hd := dim_map_inf e K
  rw [hz,finrank_bot,add_zero] at hd
  have hl := Submodule.finrank_mono he
  rwa [hd,next_dim h.flag.first] at hl

theorem residual_rank (hs : G ⊆ s) :
    G.card ≤ finrank F ((evaluate (residual a c d) (s \ G)).ker.map
      (evaluate (residual a c d) G)) + 1 := by
  let p := residual a c d
  have hi := dim_map_inf (evaluate p G) (evaluate p (s \ G)).ker
  rw [← ker_union,Finset.sdiff_union_of_subset hs] at hi
  have hu := localRank_add p (s \ G)
  rw [finrank_prod,finrank_fintype_fun_eq_card,Fintype.card_fin] at hu
  have := localRank_le p (s \ G)
  have := Finset.card_sdiff_add_card_eq_card hs
  have := h.thirteen
  have hd : finrank F (evaluate p s).ker ≤ 4 := h.residual_dim r
  change G.card ≤ finrank F ((evaluate p (s \ G)).ker.map (evaluate p G)) + 1
  omega


end SixCut

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.FourTangent

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}

/-- Relations among the products of a row on P with a row on W. -/
def productRelations (a : Factors F) (P W : Space F) (s : LabelSet) :
    Submodule F (s → F) where
  carrier := {f | ∀ w ∈ W, ∀ p : P, weighted (1 : s → F) f
    (scaleRows (restricted a P s) (weights a w s) p) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg w hw p
    rw [map_add,LinearMap.add_apply,hf w hw p,hg w hw p,zero_add]
  smul_mem' := by
    intro t f hf w hw p
    rw [map_smul,LinearMap.smul_apply,hf w hw p,smul_zero]

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem shift_disjoint (hs : s.card = 14) (e : FullPencil a c W (nextKernel x) δ ε) :
    shifted b x I δ ⊓ shifted b x I ε = ⊥ := by
  obtain ⟨p,q,u,v,g⟩ := h.C_chain hs e
  apply bot_unique
  intro f hf
  obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := hf.1
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := hf.2
  have hm {p q : Vec 8 F} := h.four.tangent_shift (p := p) (q := q) hy hw e.live (hy'.trans hw'.symm)
  have hz := g.kill h.flag.first hy.1 hw.1 (hm g.first g.second g.step₀)
    (hm g.second g.third g.step₁) (hm g.third g.last g.step₂)
  have hh := ker_mono b h.sub (h.four.B_kernel.ge hz)
  rw [← hw',mem_ker.mp hh,map_zero]
  exact Submodule.zero_mem _

omit [IsAlgClosed F] in
theorem shift_le (hd : δ ∈ multiplierSpace a c W (nextKernel x) s) :
    shifted b x I δ ≤ productRelations a (prevKernel x) W s := by
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  intro w hw p
  obtain ⟨v,hv,hf⟩ := fit_exists hd hw
  have hh := pair_vanish h.flag.first p.property hv hu.1
  rw [h.four.tangent_trim hu hv,← Finset.sum_coe_sort s] at hh
  rw [weighted_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) hh
  intro i _
  rw [Pi.one_apply,one_mul,times_apply,evaluate_apply,scaleRows_apply,restricted_apply,hf i]
  unfold weights
  ring

theorem relations_ten (hs : s.card = 14) (e : FullPencil a c W (nextKernel x) δ ε) :
    10 ≤ finrank F (productRelations a (prevKernel x) W s) := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (shifted b x I δ) (shifted b x I ε)
  rw [h.shift_disjoint hs e,finrank_bot] at hh
  have := h.four.shifted_dim e.live
  have := h.four.shifted_dim e.live'
  have := h.holes
  refine le_trans ?_ (Submodule.finrank_mono (sup_le (h.shift_le e.first) (h.shift_le e.second)))
  omega

end FourCut

end
end OctonionRank.RankTwenty

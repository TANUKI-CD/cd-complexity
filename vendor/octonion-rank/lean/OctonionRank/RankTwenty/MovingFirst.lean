module

public import OctonionRank.RankTwenty.MovingImage

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {d' : I → F}

/-- The equations obtained by comparing constant and linear coefficients
when varying the cutting point with velocity q. -/
def Varies (a b : Factors F) (x z q : Vec 8 F) (I : LabelSet) (d d' : I → F) :=
  ∀ w ∈ sectionAt x z, ∀ v, Fits a b d w v → ∃ u v',
    zorn v' z + zorn v q = 0 ∧ ∀ i : I, b i v' = d' i * a i w + d i * a i u

theorem partner_center (hy : Point y) (hv : v ∈ nextKernel y) (hz : z ∈ prevKernel y) :
    partner v z ∈ Submodule.span F {y} := by
  rw [← perp_perp (Submodule.span F {y})]
  apply partner_orth
  intro w hw
  rw [← cyc_rot z]
  exact pair_vanish hy hz hv hw

theorem product_first (hy : Point y) (hz : z ∈ prevKernel y) (hq : Point q)
    (hn : y ∉ nextKernel q) (hv' : v' ∈ nextKernel y)
    (he : zorn v' z + zorn v q = 0) : v ∈ prevKernel q := by
  have hh : partner v q ∈ Submodule.span F {y} := by
    have h₀ : partner v' z + partner v q = 0 := by
      change zornConjugateLinear _ + zornConjugateLinear _ = 0
      rw [← map_add,he,map_zero]
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h₀)]
    exact Submodule.neg_mem _ (partner_center hy hv' hz)
  apply mem_prev.mpr
  apply mem_next.mp
  apply (partner_eq_zero v q).mp
  exact SixCut.regular_zero hn (partner_right hq.2 _) hh

namespace SilentFour
variable (h : SilentFour a b c x I)
include h

variable (e : RootAt a b x z I d y)
include e


theorem root_center (g : GeneralCut a b x q) (hv : v ∈ nextKernel y)
    (hq : v ∈ prevKernel q) : v ∈ Submodule.span F {x} := by
  by_contra hn
  exact root_not_inf e g (Pencil.product g.tip.1 (mem_prev.mpr (mem_next.mp g.incident))
    h.base.1 hq hn e.y_mem.1 (mem_prev.mpr (mem_next.mp hv)))

theorem root_all (g : GeneralCut a b x q) (ha : Varies a b x z q I d d') :
    ¬ ∀ i : I, a i y ≠ 0 → d' i = 0 := by
  intro hh
  obtain ⟨w,hw,v,hv,hf,hn⟩ := h.moving_nonzero e.toMovingValue
  have hy := ((h.root_image e).le (hf.short hv)).2
  obtain ⟨u,v',he,hd⟩ := ha w hw v hf
  apply hn
  refine h.root_center e g hy (product_first (h.root_point e)
    (mem_prev.mpr (mem_next.mp (h.root_y e).2)) g.tip (root_not_inf e g) ?_ he)
  rw [← h.root_kernel e]
  apply mem_evaluate_ker.mpr
  intro k hk
  let i : I := ⟨k,h.H_labels e.y_mem.1 hk⟩
  have h₀ : d i = 0 := by by_contra hn; exact e.missing hk (lanes_mem.mpr hn)
  change b i v' = 0
  rw [hd i,hh i (mem_supp.mp hk),h₀,zero_mul,zero_mul,zero_add]

theorem root_simple (g : GeneralCut a b x q) (ha : Varies a b x z q I d d')
    (k : I) (hk : (k : Labels) ∈ tangentLabels b x I) (h₀ : d k = 0) :
    d' k ≠ 0 ∧ a k y ≠ 0 := by
  apply mul_ne_zero_iff.mp
  intro hh
  have hf : Fits a b d y 0 := by
    intro i
    rw [map_zero]
    by_cases hi : d i = 0
    · rw [hi,zero_mul]
    rw [mem_evaluate_ker.mp e.y_mem.2 i (lanes_mem.mpr hi),mul_zero]
  obtain ⟨u,v,he,hd⟩ := ha _ (h.root_y e) _ hf
  rw [show zorn (0 : Vec 8 F) q = 0 from map_zero (zornRight q),add_zero] at he
  have hm := h.root_one_row e hk (fun hi => lanes_mem.mp hi h₀) (mem_prev.mpr he)
    (by rw [hd k,h₀,hh,zero_mul,zero_add])
  rw [← h.root_kernel e] at hm
  apply h.root_all e g ha
  intro i hi
  have h₀' : d i = 0 := by
    by_contra hn
    exact e.missing (mem_supp.mpr hi) (lanes_mem.mpr hn)
  have hz := hd i
  rw [mem_evaluate_ker.mp hm i (mem_supp.mpr hi),h₀',zero_mul,add_zero,eq_comm] at hz
  exact (mul_eq_zero.mp hz).resolve_right hi

end SilentFour

end
end OctonionRank.RankTwenty

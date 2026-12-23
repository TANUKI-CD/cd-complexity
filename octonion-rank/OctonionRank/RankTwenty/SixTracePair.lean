module

public import OctonionRank.RankTwenty.SixBinary

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {k l : Labels} {t p q r g : Vec 8 F}

structure TracePair (a c : Factors F) (W Z : Space F) (s : LabelSet)
    (t w p q : Vec 8 F) : Prop where
  row : t ∈ W
  row' : w ∈ W
  col : p ∈ Z
  col' : q ∈ Z
  relation : ∀ n ∈ s, a n t * c n p + a n w * c n q = 0
  off : zorn p w = 0
  diag : zorn p t ≠ 0

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem trace_pair (hz : z ∉ Z) (g₁ : SupportedB a b W z s i)
    (g₂ : SupportedB a b W z s j) (hsep : Disjoint (group a W i) (group a W j))
    (h₄ : (group a W i).card = 4)
    (hw : w ∈ W) (hn : w ≠ 0) (hi : a i w = 0) (hj : a j w = 0) :
    ∃ t p q, TracePair a c W Z s t w p q ∧ p ∈ (evaluate c (group a W j)).ker := by
  obtain ⟨t,ht,htj,hti⟩ := separate_groups g₂.active g₁.active hsep.symm
  obtain ⟨p,hp,hpn,q,hq,he⟩ := h.binary_find g₁.active h₄ ht hw hn hti hi
  have hk : p ∈ (evaluate c (group a W j)).ker := by
    apply mem_evaluate_ker.mpr
    intro n hn
    have hh := he n (h.active.le (group_sub _ _ _ hn))
    rw [group_kill hw hj hn,zero_mul,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left
      (mem_supp.mp (group_subset_supp ht (mem_supp.mpr htj) hn))
  have hl := h.off_B g₂ hp hk
  exact ⟨_,_,_,⟨ht,hw,hp,hq,he,hl ⟨hw,hj⟩,fun hd =>
    hpn (regular_zero hz hp (center_of_plane h.flag hl ht htj hd))⟩,hk⟩

variable (m : TracePair a c W Z s t w p q)
include m

omit [Infinite F] in
theorem trace_zero (u : Vec 8 F) : cyc t u p + cyc w u q = 0 := by
  rw [← h.product_sum m.row,← h.product_sum m.row',← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro n _
  rw [← mul_add,m.relation n n.property,mul_zero]

omit [Infinite F] in
theorem trace_diag (hg : zornPolar x g = 1) : cyc t g p ≠ 0 :=
  fun hh => m.diag ((h.flag.q_zero hg (h.right m.col) m.row).mp hh)

omit [Infinite F] in
theorem trace_far (hg : zornPolar x g = 1) : cyc w g q ≠ 0 := by
  intro hh
  have he := h.trace_zero m g
  rw [hh,add_zero] at he
  exact h.trace_diag m hg he

theorem trace_off (f : NullFlag Z y x) (d : OtherB c b Z x y s k) :
    Z ⊓ (c k).ker ≤ prevKernel (c k p • t + c k q • w) := by
  apply h.off_other f d (W.add_mem (W.smul_mem _ m.row) (W.smul_mem _ m.row'))
  apply mem_evaluate_ker.mpr
  intro n hn
  obtain ⟨u,hu,he⟩ := group_scalars hn (group_self d.active)
  have hh := m.relation n (h.Z_full.le (group_sub _ _ _ hn))
  rw [he _ m.col,he _ m.col'] at hh
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply mul_left_cancel₀ hu
  rw [mul_zero]
  linear_combination hh

theorem trace_entry_ne (d : OtherB c b Z x y s k)
    (hg : zornPolar x g = 1) (hl : ∃ n ∈ group c Z k, a n w ≠ 0)
    (hr : r ∈ Z) (hrw : zorn r w = 0) (hrk : c k r = 0)
    (hrp : r ∉ Submodule.span F {p}) : c k p ≠ 0 := by
  intro hp
  obtain ⟨n,hn,hw⟩ := hl
  have he := m.relation n (h.Z_full.le (group_sub _ _ _ hn))
  rw [group_kill m.col hp hn,mul_zero,zero_add] at he
  have hq : c k q = 0 := ((mem_group.mp hn).2.le (show q ∈ Z ⊓ (c n).ker from
    ⟨m.col',(mul_eq_zero.mp he).resolve_left hw⟩)).2
  have hp' : p ≠ 0 := fun h₀ => m.diag (by rw [h₀]; exact map_zero (zornRight t))
  have hpr : Submodule.span F {p} ⊔ Submodule.span F {r} = Z ⊓ (c k).ker := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show p ∈ Z ⊓ (c k).ker from ⟨m.col,hp⟩))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show r ∈ Z ⊓ (c k).ker from ⟨hr,hrk⟩)))
    obtain ⟨v,hv,hn⟩ := mem_used.mp d.active
    have := cut_dim Z hv hn
    rw [span_grow hrp,finrank_span_singleton hp']
    have := h.pair.dimZ
    omega
  have hl' : Z ⊓ (c k).ker ≤ prevKernel w := hpr.ge.trans (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr m.off))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr hrw)))
  exact h.trace_far m hg ((h.flag.q_zero hg (h.right m.col') m.row').mpr (hl' ⟨m.col',hq⟩))


theorem trace_coefficient (f : NullFlag Z y x) (d : OtherB c b Z x y s k)
    (hg : zornPolar x g = 1) (hn : c k p ≠ 0) (hv : v ∈ Z) :
    c k p * cyc t g v + c k q * cyc w g v = cyc t g p * c k v := by
  have hw := W.add_mem (W.smul_mem (c k p) m.row) (W.smul_mem (c k q) m.row')
  obtain ⟨a,ha⟩ := form_proportional (W := Z)
    (p := cycForm (c k p • t + c k q • w) g) (q := c k) fun _ hu he =>
    (h.flag.q_zero hg (h.right hu) hw).mpr (h.trace_off m f d ⟨hu,he⟩)
  have hh := ha p m.col
  rw [cycForm_apply,cyc_add_left,cyc_smul_left,cyc_smul_left,
    (h.flag.q_zero hg (h.right m.col) m.row').mpr m.off,mul_zero,add_zero,mul_comm] at hh
  have he := ha v hv
  rw [cycForm_apply,cyc_add_left,cyc_smul_left,cyc_smul_left,← mul_right_cancel₀ hn hh] at he
  exact he

theorem trace_formula (f : NullFlag Z y x) (d : OtherB c b Z x y s k)
    (hg : zornPolar x g = 1) (hn : c k p ≠ 0) (hv : v ∈ Z) :
    2 * cyc t g p * cyc t g p * c k v =
      c k p * (2 * cyc t g p * cyc t g v + cyc t g q * cyc w g v) := by
  have hq := h.trace_coefficient m f d hg hn m.col'
  have he : c k p * cyc t g q = 2 * cyc t g p * c k q := by
    linear_combination hq - c k q * h.trace_zero m g
  linear_combination -2 * cyc t g p * h.trace_coefficient m f d hg hn hv - cyc w g v * he

theorem trace_false (f : NullFlag Z y x) (d : OtherB c b Z x y s k)
    (d' : OtherB c b Z x y s l) (hd : Disjoint (group c Z k) (group c Z l))
    (hk : c k p ≠ 0) (hl : c l p ≠ 0) : False := by
  obtain ⟨v,hv,h₁,h₂⟩ := separate_groups d.active d'.active hd
  obtain ⟨g,hg⟩ := exists_polar_eq_one h.flag.first.1
  have hh := h.trace_formula m f d' hg hl hv
  rw [h₂,mul_zero,eq_comm] at hh
  have he := h.trace_formula m f d hg hk hv
  rw [(mul_eq_zero.mp hh).resolve_left hl,mul_zero] at he
  have hn := h.trace_diag m hg
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h.six.two hn) hn) h₁ he


end SixCut

end
end OctonionRank.RankTwenty

module

public import OctonionRank.RankTwenty.SixOutsideSize

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {k l : Labels} {t p q : Vec 8 F}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f


theorem outside_relation (d : OtherB c b Z x y s k) (hk : c k z ≠ 0)
    (hi : a i y ≠ 0) (ht : t ∈ W) (hw : w ∈ W) (hti : a i t = 0) (hwi : a i w = 0)
    (hp : p ∈ Z) (hq : q ∈ Z) (hr : ∀ n ∈ s, a n t * c n p + a n w * c n q = 0) :
    c k p • t + c k q • w = 0 := by
  apply span_form_zero hi
  · apply h.other_center f d hk
    refine ⟨W.add_mem (W.smul_mem _ ht) (W.smul_mem _ hw),mem_evaluate_ker.mpr ?_⟩
    intro n hn
    obtain ⟨u,hu,he⟩ := group_scalars hn (group_self d.active)
    have hh := hr n (h.Z_full.le (group_sub _ _ _ hn))
    rw [he _ hp,he _ hq] at hh
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ hu
    rw [mul_zero]
    linear_combination hh
  rw [map_add,map_smul,map_smul,hti,hwi,smul_zero,smul_zero,zero_add]

variable (g : TwoOutside a b W z y s i j)
include g

theorem outside_first (ht : t ∈ W) (hw : w ∈ W)
    (hti : a i t = 0) (htj : a j t ≠ 0) (hwi : a i w = 0) (hwj : a j w = 0)
    (hp : p ∈ Z) (hq : q ∈ Z) (hr : ∀ n ∈ s, a n t * c n p + a n w * c n q = 0) :
    p = 0 := by
  obtain ⟨k,d,hk⟩ := h.back_outside f
  have he := congrArg (a j) (h.outside_relation f d hk g.left ht hw hti hwi hp hq hr)
  rw [map_add,map_smul,map_smul,hwj,smul_zero,add_zero,map_zero,smul_eq_mul] at he
  refine span_form_zero hk (h.outside_kill f g.second g.right hp ?_)
    ((mul_eq_zero.mp he).resolve_right htj)
  apply mem_evaluate_ker.mpr
  intro n hn
  have hh := hr n (h.active.le (group_sub _ _ _ hn))
  rw [group_kill hw hwj hn,zero_mul,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left
    (mem_supp.mp (group_subset_supp ht (mem_supp.mpr htj) hn))

theorem outside_triple : (group a W i).card = 3 := by
  obtain ⟨w,hw,hn,hi,hj⟩ := pair_zero_first h.flag.dim a i j
  obtain ⟨t,ht,htj,hti⟩ := separate_groups g.second.active g.first.active g.sep.symm
  by_contra h₃
  have h₄ : (group a W i).card = 4 := by
    have := h.B_group_four g.first.active
    have := h.outside_size f g.first g.left
    omega
  obtain ⟨p,hp,hpn,q,hq,hr⟩ := h.binary_find g.first.active h₄ ht hw hn hti hi
  exact hpn (h.outside_first f g ht hw hti htj hi hj hp hq hr)

theorem outside_second :
    ∃ q ∈ Z, q ≠ 0 ∧ supp c q ⊆ group a W i ∪ group a W j ∧
      ∀ k, OtherB c b Z x y s k → c k z ≠ 0 → c k q = 0 := by
  obtain ⟨w,hw,hn,hi,hj⟩ := pair_zero_first h.flag.dim a i j
  obtain ⟨t,ht,htj,hti⟩ := separate_groups g.second.active g.first.active g.sep.symm
  have hd := h.binary_dim_bound g.first.active ht hw hti hi
  rw [h.outside_triple f g] at hd
  obtain ⟨m,hm,hne⟩ := exists_nonzero_of_dim (W :=
    (binaryProducts a c Z (s \ group a W i) t w).ker) (by omega)
  have hr (n) (hns : n ∈ s) : a n t * c n m.1 + a n w * c n m.2 = 0 := by
    by_cases hk : n ∈ group a W i
    · rw [group_kill ht hti hk,group_kill hw hi hk,zero_mul,zero_mul,zero_add]
    exact congrFun (mem_ker.mp hm) ⟨n,Finset.mem_sdiff.mpr ⟨hns,hk⟩⟩
  have he := h.outside_first f g ht hw hti htj hi hj m.1.property m.2.property hr
  refine ⟨_,m.2.property,fun hz => hne (Prod.ext (Subtype.ext he) (Subtype.ext hz)),?_,?_⟩
  · intro n hcn
    have hs := h.Z_full.le (supp_subset m.2.property hcn)
    have hh := hr n hs
    rw [he,map_zero,mul_zero,zero_add] at hh
    exact h.outside_secant f g hw hn hi hj
      (Finset.mem_sdiff.mpr ⟨hs,notMem_supp.mpr ((mul_eq_zero.mp hh).resolve_right
        (mem_supp.mp hcn))⟩)
  intro k d hk
  have hh := h.outside_relation f d hk g.left ht hw hti hi m.1.property m.2.property hr
  rw [he,map_zero,zero_smul,zero_add] at hh
  exact (smul_eq_zero.mp hh).resolve_right hn


end SixCut

end
end OctonionRank.RankTwenty

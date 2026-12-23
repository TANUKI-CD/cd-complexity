module

public import OctonionRank.RankTwenty.SixInsideCore

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {k l : Labels} {t p q : Vec 8 F}

variable {L : Fin 3 → Labels} {r : Fin 3 → Vec 8 F} {m n o : Fin 3}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f


theorem mixed_cover (g : TwoOutside a b W z y s i j)
    (e : BackOne c b Z y z s L r m n o)
    (hu : u ∈ liftB a b W z s i) (hn : u ∉ Submodule.span F {x}) :
    supp b u ∩ s ⊆ group c Z (L m) ∪ group c Z (L n) := by
  obtain ⟨v,hv,hv'⟩ := h.B_choose g.second
  obtain ⟨t,ht,he⟩ := scale_same_coset
    (show coreB y z ≤ prevKernel z from inf_le_left)
    (by rw [h.common_dim f,prev_dim h.flag.last])
    hv.1 (h.outside_lift f g.second g.right hv hv') hu.1 (h.outside_lift f g.first g.left hu hn)
  intro k hk
  apply h.back_cover f e he
  obtain ⟨hb,hs⟩ := Finset.mem_inter.mp hk
  refine Finset.mem_inter.mpr ⟨mem_supp.mpr ?_,hs⟩
  have hh := (mem_short.mp hv).2 k hs (Finset.disjoint_left.mp g.sep
    (short_local hu hk))
  rw [map_sub,hh,sub_zero,map_smul,smul_eq_mul]
  exact mul_ne_zero ht (mem_supp.mp hb)

theorem mixed_two (g : SupportedB a b W z s i) (hi : a i y ≠ 0)
    (hu : u ∈ liftB a b W z s i) (hn : u ∉ Submodule.span F {x})
    (hs : supp b u ∩ s ⊆ group c Z k ∪ group c Z l)
    (hk : k ∈ used c Z) (hl : l ∈ used c Z) (hz : c k z = 0)
    (hd : Disjoint (group c Z k) (group c Z l)) :
    2 ≤ ((supp b u ∩ s) ∩ group c Z k).card := by
  obtain ⟨v,hv,hvk,hvl⟩ := separate_groups hk hl hd
  obtain ⟨p,hp,hb,hc⟩ : ∃ p ∈ s, b p u ≠ 0 ∧ c p v ≠ 0 := by
    by_contra! hh
    exact hvk ((Submodule.span_singleton_le_iff_mem _ _).mpr (show z ∈ (c k).ker from hz)
      (h.outside_local f g hi hu hn (Finset.Subset.refl _)
        ⟨hv,mem_evaluate_ker.mpr fun _ he => hh _ (Finset.mem_inter.mp he).2
          (mem_supp.mp (Finset.mem_inter.mp he).1)⟩))
  obtain ⟨w,hw,ha⟩ := mem_used.mp (h.active.ge hp)
  have he := pair_vanish h.flag.first (h.flag.left hw) (h.right hv)
    ((prev_singular h.flag.last.1).tangent (mem_prev.mpr h.flag.product) hu.1)
  rw [cyc_rot,cyc_rot,h.six.law.rot.rot.on_support] at he
  obtain ⟨q,hq,hqp,_,hb'⟩ := weighted_two (fun l => mem_supp.mp l.property)
    he (mem_supp.mpr hc) ha hb
  have hh (p) (hc : p ∈ supp c v) (hb : b p u ≠ 0) : p ∈ (supp b u ∩ s) ∩ group c Z k := by
    have hu' := Finset.mem_inter.mpr ⟨mem_supp.mpr hb,h.Z_full.le (supp_subset hv hc)⟩
    exact Finset.mem_inter.mpr ⟨hu',(Finset.mem_union.mp (hs hu')).resolve_right
      (fun he => mem_supp.mp hc (group_kill hv hvl he))⟩
  exact subset_two (hh q hq hb') (hh p (mem_supp.mpr hc) hb) hqp

theorem no_mixed (g : TwoOutside a b W z y s i j) (e : BackOne c b Z y z s L r m n o) :
    False := by
  obtain ⟨u,hu,hn⟩ := h.B_choose g.first
  have hs := h.mixed_cover f g e hu hn
  have hd := e.three.basis.separate e.mn
  have hk := (e.three.supported m).active
  have hl := (e.three.supported n).active
  rw [conjugate_used] at hk hl
  rw [conjugate_group,conjugate_group] at hd
  have h₁ := h.mixed_two f g.first g.left hu hn hs hk hl
    (by simpa only [pull_apply,conj_twice] using e.left) hd
  rw [Finset.union_comm] at hs
  have h₂ := h.mixed_two f g.first g.left hu hn hs hl hk
    (by simpa only [pull_apply,conj_twice] using e.right) hd.symm
  have hh := Finset.card_le_card (Finset.union_subset
    ((Finset.inter_subset_left.trans (short_local hu)) :
      (supp b u ∩ s) ∩ group c Z (L m) ⊆ group a W i)
    (show (supp b u ∩ s) ∩ group c Z (L n) ⊆ group a W i from
      Finset.inter_subset_left.trans (short_local hu)))
  rw [Finset.card_union_of_disjoint
    (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd),h.outside_triple f g] at hh
  omega

theorem single_basis : ∃ L r m n o, OneOutside a b W z y s L r m n o := by
  rcases h.outside_choice f with ⟨i,j,g⟩|e
  · rcases (h.back f).outside_choice h.flag.dual_flag with ⟨_,_,d⟩|⟨_,_,_,_,_,d⟩
    · exact (h.no_both_pairs f g d).elim
    exact (h.no_mixed f g d).elim
  exact e


end SixCut

end
end OctonionRank.RankTwenty

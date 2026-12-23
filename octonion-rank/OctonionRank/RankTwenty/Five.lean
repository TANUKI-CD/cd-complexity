module

public import OctonionRank.RankTwenty.TenOpposite

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable [IsAlgClosed F]

theorem Five.impossible (h : Five a b c x I) : False := by
  obtain ⟨s,D,Z,h₀⟩ := h.fixed_ten
  exact h₀.impossible

theorem Law.silent_fifteen (h : Law a b c) (h₂ : (2 : F) ≠ 0) (hx : Point x)
    (hs : x ∈ (evaluate b (used a (prevKernel x))).ker) :
    15 ≤ (used a (prevKernel x)).card := by
  have := h.prev_fourteen h₂ hx
  by_contra! hn
  exact Five.impossible (show Five a b c x (used a (prevKernel x)) from
    ⟨⟨h,hx,rfl,hs⟩,h₂,by omega⟩)

theorem Law.silent_fifteen_C (h : Law a b c) (h₂ : (2 : F) ≠ 0) (hx : Point x)
    (hs : x ∈ (evaluate b (used c (nextKernel x))).ker) :
    15 ≤ (used c (nextKernel x)).card := by
  rw [← conj_used]
  apply h.rot.rot.rev.silent_fifteen h₂ hx.conj
  rw [conj_used,mem_evaluate_ker]
  intro i hi
  rw [pull_apply,conj_twice]
  exact mem_evaluate_ker.mp hs i hi

omit [IsAlgClosed F] in
theorem Law.prev_at_four (h : Law a b c) (hx : Point x) (hr : localRank a (supp b x) = 4) :
    (evaluate a (supp b x)).ker = prevKernel x := by
  apply Submodule.eq_of_le_of_finrank_le (fun _ hu => h.rot.kerC hu)
  rw [prev_dim hx]
  have := localRank_add8 a (supp b x)
  omega

omit [IsAlgClosed F] in
theorem Law.next_at_four (h : Law a b c) (hx : Point x) (hr : localRank c (supp b x) = 4) :
    (evaluate c (supp b x)).ker = nextKernel x := by
  apply Submodule.eq_of_le_of_finrank_le (fun _ hu => h.rot.kerB hu)
  rw [next_dim hx]
  have := localRank_add8 c (supp b x)
  omega

theorem Law.not_five (h : Law a b c) (h₂ : (2 : F) ≠ 0) (hx : Point x) :
    (supp b x).card ≠ 5 := by
  intro he
  have hh := h.rot.null_ranks hx.1 hx.2
  have hc := card19 (supp b x)
  rcases (by omega : localRank a (supp b x) = 4 ∨ localRank c (supp b x) = 4) with hr|hr
  · have hp := (h.prev_at_four hx hr).ge
    have hl := used_ker_subset hp
    have := (h.silent_fifteen h₂ hx (supp_disjoint.mp (used_disjoint.mpr hp).symm)).trans
      (Finset.card_le_card hl)
    omega
  have hq := (h.next_at_four hx hr).ge
  have hl := used_ker_subset hq
  have := (h.silent_fifteen_C h₂ hx (supp_disjoint.mp (used_disjoint.mpr hq).symm)).trans
    (Finset.card_le_card hl)
  omega

theorem no_five (h₂ : (2 : F) ≠ 0) : ¬ AtMinimum F 5 := by
  rintro ⟨a,b,c,h,_,x,hx,hs⟩
  exact h.rot.rot.not_five h₂ hx hs

theorem Law.five_six (h : Law a b c) (h₂ : (2 : F) ≠ 0) (hm : Lower b 5) :
    Lower b 6 := by
  intro x hx
  have := h.not_five h₂ hx
  have := hm x hx
  omega

theorem Law.five_ten (h : Law a b c) (h₂ : (2 : F) ≠ 0) (hm : Floor a b c 5) :
    Floor a b c 10 :=
  h.six_ten h₂ ⟨h.rot.rot.five_six h₂ hm.first,h.five_six h₂ hm.second,h.rot.five_six h₂ hm.third⟩

end
end OctonionRank.RankTwenty

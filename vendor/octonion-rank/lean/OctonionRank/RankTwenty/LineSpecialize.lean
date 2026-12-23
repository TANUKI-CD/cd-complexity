module

public import OctonionRank.RankTwenty.LineRoots

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

open Polynomial
variable {A : I → F[X]} {n : ℕ}


open Classical

theorem top_degree (hn : A ≠ 0) :
    ∃ n, (∀ i, (A i).natDegree ≤ n) ∧ atCoeff A n ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let S := Finset.univ.filter fun j => A j ≠ 0
  obtain ⟨k,hk,hk'⟩ := S.exists_max_image (fun j => (A j).natDegree)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨(A k).natDegree,fun j => ?_,fun h => ?_⟩
  · by_cases hj : A j = 0
    · simp [hj]
    exact hk' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  exact (leadingCoeff_ne_zero.mpr (Finset.mem_filter.mp hk).2)
    (coeff_natDegree.symm.trans (congrFun h k))

theorem kill_of_two {τ : Type*} [Fintype τ] {R : Submodule F (τ → F)}
    (hh : 2 ≤ finrank F R) (i : τ) : ∃ d ∈ R, d ≠ 0 ∧ d i = 0 := by
  obtain ⟨V,hl,hv,hj⟩ := cut_space (d := 1) R hh (LinearMap.proj i)
  obtain ⟨d,hd,hn⟩ := exists_nonzero_of_dim (W := V) (by omega)
  exact ⟨d,hl hd,hn,hj d hd⟩

theorem two_of_kill {τ : Type*} [Fintype τ] [Nonempty τ] {R : Submodule F (τ → F)}
    (hh : ∀ i : τ, ∃ d ∈ R, d ≠ 0 ∧ d i = 0) : 2 ≤ finrank F R := by
  obtain ⟨d,hd,hn,_⟩ := hh (Classical.arbitrary τ)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨e,he,hen,he'⟩ := hh i
  have hv : 0 < finrank F ↥(R ⊓ (LinearMap.proj i : Dual F (τ → F)).ker) :=
    finrank_pos_iff.mpr ⟨⟨⟨e,he,he'⟩,0,fun h => hen (congrArg Subtype.val h)⟩⟩
  have := cut_dim R hd (show (LinearMap.proj i : Dual F (τ → F)) d ≠ 0 from hi)
  omega

theorem line_specialize [Infinite F] (g : CutLine a b x p q I)
    {S : Set F} (hi : S.Infinite) (hI : I.Nonempty)
    (h : ∀ t ∈ S, 2 ≤ matchDim a c (sectionAt x (p + t • q)) (nextKernel x) I) :
    2 ≤ matchDim a c (sectionAt x q) ⊤ I := by
  have : Nonempty I := hI.to_subtype
  apply two_of_kill
  intro i
  obtain ⟨T,hT,ht⟩ := hi.exists_subset_card_eq (I.card+1)
  have he (k : T) := kill_of_two (h k (hT k.property)) i
  choose D₀ hd hn hz using he
  let L := Fintype.linearCombination F D₀
  have hl := L.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le L.range
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at hl hr
  obtain ⟨μ,hμ,hm⟩ := exists_nonzero_of_dim (W := L.ker) (by omega)
  have hs : OnLine a c x p q I (bary D₀ μ) := by
    apply bary_line g (fun k => matching_mono _ (Submodule.map_mono le_top) (hd k))
    simpa only [L,Fintype.linearCombination_apply] using mem_ker.mp hμ
  obtain ⟨n,hb,he'⟩ := top_degree (bary_ne hn hm)
  refine ⟨_,hs.top_match g hb,he',?_⟩
  simp [atCoeff,bary,hz]
namespace SilentFour
variable [Infinite F] (h : SilentFour a b c x I)
include h


theorem cutC_two [IsAlgClosed F] (h₂ : (2 : F) ≠ 0) (hc : I.card = 14) (G : GeneralCut a b x q) :
    2 ≤ matchDim a c (sectionAt x q) (nextKernel x) I := by
  obtain ⟨p,_,hp⟩ := h.choose_moving G
  have g : CutLine a b x p q I := ⟨G,hp⟩
  have hs := Set.infinite_univ.sdiff (h.live_finite h₂ g hc)
  have hk := line_specialize (c := c) g hs (Finset.card_pos.mp (by omega)) (by
    intro t ht
    have hn : ¬ 0 < matchDim a b (sectionAt x (p + t • q)) (prevKernel (p + t • q)) I := ht.2
    have hl := (g.flag t).koszul h.law h₂ (h.moving_active (hp t))
    rw [h.ranks.1,h.ranks.2] at hl
    omega)
  refine hk.trans (Submodule.finrank_mono ?_)
  intro d hd
  apply fits_choose
  intro w hw
  obtain ⟨u,_,hf⟩ := fit_exists hd hw
  exact ⟨u,g.flag_inf.match_C h.law h₂ (h.cut_active G) hd hw hf,hf⟩

end SilentFour

end
end OctonionRank.RankTwenty

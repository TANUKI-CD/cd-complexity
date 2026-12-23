module

public import OctonionRank.RankTwenty.LineDerivative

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

variable {T : Finset F} {D₀ : T → I → F} {μ : T → F}

def bary (D₀ : T → I → F) (μ : T → F) : I → F[X] := fun i =>
  ∑ k : T, C (μ k * D₀ k i) * ∏ l ∈ Finset.univ.erase k, (X - C (l : F))

theorem bary_eval (t : F) (i : I) : atScalar (bary D₀ μ) t i =
    ∑ k : T, μ k * D₀ k i * ∏ l ∈ Finset.univ.erase k, (t - (l : F)) := by
  simp only [atScalar,bary,eval_finsetSum,eval_mul,eval_prod,eval_C,eval_sub,eval_X]

theorem bary_ne (hn : ∀ k, D₀ k ≠ 0) (hm : μ ≠ 0) : bary D₀ μ ≠ 0 := by
  intro he
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn k)
  have hz : atScalar (bary D₀ μ) (k:F) i = 0 := by rw [he]; exact eval_zero
  rw [bary_eval,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at hz
  · apply mul_ne_zero (mul_ne_zero hk hi) _ hz
    exact Finset.prod_ne_zero_iff.mpr fun l hl =>
      sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hl).1 (Subtype.ext e.symm))
  intro l _ hl
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hl,Finset.mem_univ _⟩)
    (show (k:F)-(k:F) = 0 from sub_self _),mul_zero]

theorem bary_line (g : CutLine a c x p q I)
    (hd : ∀ k : T, D₀ k ∈ multiplierSpace a b (sectionAt x (p + (k : F) • q)) ⊤ I)
    (hm : ∑ k, μ k • D₀ k = 0) : OnLine a b x p q I (bary D₀ μ) := by
  intro t
  apply match_top.mpr
  intro w hw
  obtain ⟨u,_,hu⟩ := g.move hw
  let L := fun k : T => ∏ l ∈ Finset.univ.erase k, (t - (l : F))
  let P := ∏ l : T, (t - (l:F))
  have hh (k : T) : L k * (t - (k:F)) = P :=
    Finset.prod_erase_mul _ (fun l : T => t - (l:F)) (Finset.mem_univ k)
  have hs := Submodule.sum_mem (evaluate b I).range (t := Finset.univ) (fun k _ =>
    Submodule.smul_mem _ (μ k * L k) (match_top.mp (hd k) _ (hu k)))
  convert hs using 1
  funext i
  have hi : ∑ k, μ k * D₀ k i = 0 := by
    simpa only [Fintype.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hm i
  rw [bary_eval,Fintype.sum_apply,Finset.sum_mul]
  change (∑ k, μ k * D₀ k i * L k * a i w) = _
  conv_lhs => rw [← sub_zero (∑ k, _),← zero_mul (P * a i u),← hi,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hh k,Pi.smul_apply,smul_eq_mul,map_add,map_smul,smul_eq_mul]
  ring

def liveB (a b : Factors F) (x p q : Vec 8 F) (I : LabelSet) : Set F :=
  {t | 0 < matchDim a b (sectionAt x (p + t • q)) (prevKernel (p + t • q)) I}

theorem interpolate_line (g : CutLine a b x p q I) (hh : (liveB a b x p q I).Infinite) :
    ∃ A : I → F[X], A ≠ 0 ∧ OnLine a b x p q I A := by
  obtain ⟨T,hT,ht⟩ := hh.exists_subset_card_eq (I.card+1)
  have he (k : T) : ∃ d ∈ multiplierSpace a b (sectionAt x (p + (k:F) • q)) ⊤ I, d ≠ 0 := by
    have hw : 0 < matchDim a b (sectionAt x (p + (k:F) • q)) (prevKernel (p + (k:F) • q)) I :=
      hT k.property
    obtain ⟨d,hd,hn⟩ := exists_nonzero_of_dim hw
    exact ⟨d,matching_mono _ (Submodule.map_mono le_top) hd,hn⟩
  choose D₀ hd hn using he
  let L := Fintype.linearCombination F D₀
  have hl := L.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le L.range
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at hl hr
  obtain ⟨μ,hμ,hm⟩ := exists_nonzero_of_dim (W := L.ker) (by omega)
  refine ⟨_,bary_ne hn hm,bary_line g hd ?_⟩
  simpa only [L,Fintype.linearCombination_apply] using mem_ker.mp hμ

end
end OctonionRank.RankTwenty

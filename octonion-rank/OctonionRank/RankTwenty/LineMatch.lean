module

public import OctonionRank.RankTwenty.CutLine

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

open Polynomial
variable {A : I → F[X]} {n : ℕ}


def atScalar (A : I → F[X]) (t : F) : I → F := fun i => (A i).eval t

def atCoeff (A : I → F[X]) (n : ℕ) : I → F := fun i => (A i).coeff n

def OnLine (a b : Factors F) (x p q : Vec 8 F) (I : LabelSet) (A : I → F[X]) :=
  ∀ t : F, atScalar A t ∈ multiplierSpace a b (sectionAt x (p + t • q)) ⊤ I

theorem match_top :
    d ∈ multiplierSpace a b W ⊤ I ↔
      ∀ w ∈ W, (fun i : I => d i * a i w) ∈ (evaluate b I).range := by
  constructor
  · intro hd w hw
    obtain ⟨u,_,hf⟩ := fit_exists hd hw
    exact ⟨u,funext hf⟩
  intro h
  apply fits_choose
  intro w hw
  obtain ⟨u,hu⟩ := h w hw
  exact ⟨u,Submodule.mem_top,congrFun hu⟩

theorem extend_line [Infinite F] {D : Set F} (hi : D.Infinite) (g : CutLine a b x p q I)
    (hh : ∀ t ∈ D, atScalar A t ∈ multiplierSpace a b (sectionAt x (p + t • q)) ⊤ I) :
    OnLine a b x p q I A := by
  intro t
  apply match_top.mpr
  intro w hw
  obtain ⟨u,_,hu⟩ := g.move hw
  let E : I → F[X] := fun i => A i * (C (a i w) + (X - C t) * C (a i u))
  have he (r : F) : (fun i => (E i).eval r) =
      (fun i : I => atScalar A r i * a i (w + (r-t) • u)) := by
    funext i
    simp only [E,eval_mul,eval_add,eval_C,eval_sub,eval_X,map_add,map_smul,
      smul_eq_mul,atScalar]
  have hh' := poly_mem hi (evaluate b I).range E (by
    intro r hr
    rw [he]
    exact match_top.mp (hh r hr) _ (hu r)) (leval t)
  simp only [leval_apply] at hh'
  simpa only [he t,sub_self,zero_smul,add_zero] using hh'

theorem OnLine.top_match [Infinite F] (hh : OnLine a b x p q I A) (g : CutLine a c x p q I)
    (hn : ∀ i, (A i).natDegree ≤ n) : atCoeff A n ∈ multiplierSpace a b (sectionAt x q) ⊤ I := by
  apply match_top.mpr
  intro w hw
  obtain ⟨u,hu⟩ := g.from_inf hw
  let E : I → F[X] := fun i => C (a i u) * A i + X * (C (a i w) * A i)
  have hl (r : F) : (fun i => (E i).eval r) ∈ (evaluate b I).range := by
    have he : (fun i => (E i).eval r) =
        (fun i : I => atScalar A r i * a i (u + r • w)) := by
      funext i
      simp only [E,eval_mul,eval_add,eval_C,eval_X,map_add,map_smul,smul_eq_mul,atScalar]
      ring
    rw [he]
    exact match_top.mp (hh r) _ (hu r)
  have he : (fun i => lcoeff F (n + 1) (E i)) =
      (fun i : I => atCoeff A n i * a i w) := by
    funext i
    rw [lcoeff_apply,show E i = _ from rfl,coeff_add,coeff_X_mul,coeff_C_mul,coeff_C_mul,
      natDegree_le_iff_coeff_eq_zero.mp (hn i) _ (Nat.lt_succ_self _),mul_zero,zero_add,
      mul_comm]
    rfl
  rw [← he]
  exact poly_mem Set.infinite_univ (evaluate b I).range E (fun r _ => hl r) _

theorem SilentFour.on_line_values (h : SilentFour a b c x I) (h₂ : (2 : F) ≠ 0)
    (g : CutLine a b x p q I) (hh : OnLine a b x p q I A) (t : F) :
    atScalar A t ∈ multiplierSpace a b (sectionAt x (p + t • q)) (prevKernel (p + t • q)) I :=
  (g.flag t).change_B h.law h₂ (h.moving_active (g.cut t)) (hh t)


end
end OctonionRank.RankTwenty

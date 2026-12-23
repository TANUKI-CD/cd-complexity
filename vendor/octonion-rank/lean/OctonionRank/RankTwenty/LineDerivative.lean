module

public import OctonionRank.RankTwenty.LineMatch

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

open Polynomial
variable {A : I → F[X]} {n : ℕ}


def pairedEval (b : Factors F) (I : LabelSet) (p q : Vec 8 F) :=
  ((zornRight p).coprod (zornRight q)).ker.map ((evaluate b I).prodMap (evaluate b I))

theorem pairedEval_iff {d' : I → F} : (d,d') ∈ pairedEval b I p q ↔
    ∃ v u, zorn v p + zorn u q = 0 ∧ evaluate b I v = d ∧ evaluate b I u = d' := by
  constructor
  · rintro ⟨⟨v,u⟩,hu,he⟩
    exact ⟨v,u,mem_ker.mp hu,(Prod.mk.inj he).1,(Prod.mk.inj he).2⟩
  rintro ⟨v,u,hz,he,he'⟩
  exact ⟨(v,u),mem_ker.mpr hz,Prod.ext he he'⟩

def atDerivative (A : I → F[X]) (t : F) : I → F := fun i => (derivative (A i)).eval t

theorem paired_derivative [Infinite F]
    (h : ∀ r : F, ∃ v ∈ prevKernel (p + r • q), evaluate b I v = atScalar A r)
    (t : F) :
    (atDerivative A t, atScalar A t + t • atDerivative A t) ∈ pairedEval b I p q := by
  let A' : I → F[X] := fun i => X * A i
  have hm (r : F) : ((fun i => (A i).eval r),(fun i => (A' i).eval r)) ∈
      pairedEval b I p q := by
    obtain ⟨v,hv,he⟩ := h r
    apply pairedEval_iff.mpr
    refine ⟨v,r • v,?_,he,?_⟩
    · rw [zorn_smul_left,← zorn_smul_right,← zorn_add_right]
      exact hv
    rw [map_smul,he]
    funext i
    simp [atScalar,A']
  have hh := poly_pair_mem (pairedEval b I p q) A A' hm ((leval t).comp derivative)
  have he : (fun i => (derivative (A' i)).eval t) = atScalar A t + t • atDerivative A t := by
    funext i
    simp [A',derivative_mul,atDerivative,atScalar]
  rw [← he]
  exact hh

namespace SilentFour
variable [Infinite F] (h : SilentFour a b c x I)
include h


theorem on_line_varies (h₂ : (2 : F) ≠ 0) (g : CutLine a b x p q I)
    (hh : OnLine a b x p q I A) (t : F) :
    Varies a b x (p + t • q) q I (atScalar A t) (atDerivative A t) := by
  intro w hw v hv
  obtain ⟨u,_,hu⟩ := g.move hw
  let E : I → F[X] := fun i => A i * (C (a i w) + (X - C t) * C (a i u))
  have hs (r : F) : ∃ v ∈ prevKernel (p + r • q), evaluate b I v = atScalar E r := by
    obtain ⟨v',hv',hf⟩ := fit_exists (h.on_line_values h₂ g hh r) (hu r)
    refine ⟨_,hv',?_⟩
    funext i
    rw [evaluate_apply,hf i]
    simp only [E,eval_mul,eval_add,eval_C,eval_sub,eval_X,map_add,map_smul,smul_eq_mul,atScalar]
  have he : evaluate b I v = atScalar E t := by
    funext i
    rw [evaluate_apply,hv i]
    simp [atScalar,E]
  obtain ⟨r,s,h₀,h₁,h₂'⟩ := pairedEval_iff.mp (paired_derivative hs t)
  have hm : s - (v + t • r) ∈ Submodule.span F {x} := by
    rw [← h.kerB,mem_ker,map_sub,map_add,map_smul,he,h₁,h₂',sub_self]
  have hq : s - (v + t • r) ∈ prevKernel q :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      (mem_prev.mpr (mem_next.mp g.top.incident)) hm
  have hq' : zorn s q = zorn v q + t • zorn r q := by
    rw [← zorn_smul_left,← zorn_add_left]
    exact sub_eq_zero.mp ((map_sub (zornRight q) s (v + t • r)).symm.trans (mem_prev.mp hq))
  refine ⟨u,r,?_,?_⟩
  · rw [zorn_add_right,zorn_smul_right,add_assoc,add_comm (t • _),← hq']
    exact h₀
  intro i
  rw [← evaluate_apply,h₁]
  simp [E,atScalar,atDerivative,derivative_mul]

end SilentFour

end
end OctonionRank.RankTwenty

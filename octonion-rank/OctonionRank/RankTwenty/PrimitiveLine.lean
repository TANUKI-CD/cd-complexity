module

public import OctonionRank.RankTwenty.LineInterpolate

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

open Polynomial
variable {A : I → F[X]} {n : ℕ}


structure PrimitiveLine (a b : Factors F) (x p q : Vec 8 F) (I : LabelSet)
    (A : I → F[X]) (n : ℕ) : Prop where
  line : OnLine a b x p q I A
  bound : ∀ i, (A i).natDegree ≤ n
  ne : A ≠ 0
  least : ∀ B : I → F[X], B ≠ 0 → OnLine a b x p q I B →
    ∀ m, (∀ i, (B i).natDegree ≤ m) → n ≤ m

theorem primitive_exists (g : CutLine a b x p q I) (hh : (liveB a b x p q I).Infinite) :
    ∃ n A, PrimitiveLine a b x p q I A n := by
  classical
  obtain ⟨A,ha,hA⟩ := interpolate_line g hh
  have he : ∃ n : ℕ, ∃ B : I → F[X], B ≠ 0 ∧ OnLine a b x p q I B ∧
      ∀ i, (B i).natDegree ≤ n :=
    ⟨Finset.univ.sup (fun i => (A i).natDegree),A,ha,hA,fun i => Finset.le_sup (f := fun i => (A i).natDegree) (Finset.mem_univ i)⟩
  obtain ⟨B,hB,hB',hb⟩ := Nat.find_spec he
  exact ⟨_,B,hB',hb,hB,fun C hc hc' m hm => Nat.find_min' he ⟨C,hc,hc',hm⟩⟩

namespace PrimitiveLine
variable (e : PrimitiveLine a b x p q I A n)
include e

theorem top_ne : atCoeff A n ≠ 0 := by
  intro he
  have h₀ (i : I) : (A i).coeff n = 0 := congrFun he i
  cases n with
  | zero =>
    apply e.ne
    funext i
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (e.bound i)),h₀,map_zero]
    rfl
  | succ n =>
    apply Nat.not_succ_le_self n
    apply e.least A e.ne e.line
    intro i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hk) with h|h
    · rw [← h,h₀]
    exact natDegree_le_iff_coeff_eq_zero.mp (e.bound i) k h

theorem at_zero_degree (h : n = 0) (t : F) : atScalar A t = atCoeff A n := by
  subst n
  funext i
  change (A i).eval t = (A i).coeff 0
  conv_lhs => rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (e.bound i)),eval_C]

theorem value_ne [Infinite F] (g : CutLine a b x p q I) (t : F) : atScalar A t ≠ 0 := by
  by_cases h : n = 0
  · rw [e.at_zero_degree h]
    exact e.top_ne
  intro he
  let B := fun i => A i /ₘ (X - C t)
  have hm (i : I) : (X - C t) * B i = A i := mul_divByMonic_eq_iff_isRoot.mpr (congrFun he i)
  have hn : B ≠ 0 := by
    intro hv
    apply e.ne
    funext i
    rw [← hm i,hv,Pi.zero_apply,mul_zero]
  have hl : OnLine a b x p q I B := by
    apply extend_line (Set.infinite_univ.sdiff (Set.finite_singleton t)) g
    intro r hr
    have hs : atScalar B r = (r-t)⁻¹ • atScalar A r := by
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,atScalar]
      rw [← hm i,eval_mul,eval_sub,eval_X,eval_C,inv_mul_cancel_left₀ (sub_ne_zero.mpr hr.2)]
    rw [hs]
    exact Submodule.smul_mem _ _ (e.line r)
  have he' := e.least B hn hl (n-1) (by
    intro i
    rw [show B i = _ from rfl,natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
    exact Nat.sub_le_sub_right (e.bound i) 1)
  omega

end PrimitiveLine

end
end OctonionRank.RankTwenty

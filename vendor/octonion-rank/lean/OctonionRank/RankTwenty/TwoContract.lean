module

public import OctonionRank.RankTwenty.TwoTensor

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Numerical Hilbert.System
variable {X : Type*} {B : Cone F Γ X σ}
  {x : X} {g h a b d k : Γ} {S U : Set X} {f : X → F}
  {u v : X → E}

namespace TwoStep
variable {C D : TwoStep B E}

open Tensor
variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
  {R : TwoStep B (ρ → F)} {t : X → F}


theorem left_sum {p q i j : Module.End F (ρ → F)} {r : F}
    (h : ∀ w, q (i w) + j (p w) = r • w) (v : ρ → E) :
    left E q (left E i v) + left E j (left E p v) = r • v := by
  have ht : (left E q).comp (left E i) + (left E j).comp (left E p) =
      r • (LinearMap.id : Module.End F (ρ → E)) := by
    apply linear_ext
    intro a u
    simp only [LinearMap.add_apply,comp_apply,left_pure,LinearMap.smul_apply,id_apply]
    funext l
    have he := congrFun (h a) l
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
    simp only [pureVec,Pi.add_apply,Pi.smul_apply,← add_smul,he,mul_smul]
  exact DFunLike.congr_fun ht v

theorem right_sum {p q i j : Module.End F E} {r : F}
    (h : ∀ w, q (i w) + j (p w) = r • w) (v : ρ → E) :
    right ρ q (right ρ i v) + right ρ j (right ρ p v) = r • v := by
  have ht : (right ρ q).comp (right ρ i) + (right ρ j).comp (right ρ p) =
      r • (LinearMap.id : Module.End F (ρ → E)) := by
    apply linear_ext
    intro a u
    simp only [LinearMap.add_apply,comp_apply,right_pure,LinearMap.smul_apply,id_apply]
    funext l
    simp only [pureVec,Pi.add_apply,Pi.smul_apply,← smul_add,h]
    exact smul_comm _ _ _
  exact DFunLike.congr_fun ht v

def onLeft (E : Type*) [AddCommGroup E] [Module F E] (i j : Module.End F (ρ → F)) :
    Module.End F ((ρ → E) × (ρ → E)) := block 0 (left E j) (left E i) 0

def onRight (ρ : Type*) [Fintype ρ] [DecidableEq ρ] (i j : Module.End F E) :
    Module.End F ((ρ → E) × (ρ → E)) := block (right ρ i) 0 0 (-(right ρ j))

theorem left_homotopy {p q i j : Module.End F (ρ → F)} {r : F}
    (h1 : ∀ w, q (i w) + j (p w) = r • w)
    (h2 : ∀ w, p (j w) + i (q w) = r • w)
    (u v : Module.End F E) (w : (ρ → E) × (ρ → E)) :
    diff p q v u (onLeft E i j w) + onLeft E i j (diff p q u v w) = r • w := by
  apply Prod.ext <;> simp only [onLeft,diff,block_apply,LinearMap.zero_apply,zero_add,add_zero,
    LinearMap.neg_apply,map_add,map_neg,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,commute]
  · rw [← left_sum h1 w.1]; abel
  rw [← left_sum h2 w.2]; abel

theorem right_homotopy {u v i j : Module.End F E} {r : F}
    (h1 : ∀ w, v (i w) + j (u w) = r • w)
    (h2 : ∀ w, u (j w) + i (v w) = r • w)
    (p q : Module.End F (ρ → F)) (w : (ρ → E) × (ρ → E)) :
    diff p q v u (onRight ρ i j w) + onRight ρ j i (diff p q u v w) = r • w := by
  apply Prod.ext <;> simp only [onRight,diff,block_apply,LinearMap.zero_apply,zero_add,add_zero,
    LinearMap.neg_apply,map_add,map_neg,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,commute]
  · rw [← right_sum h1 w.1]; abel
  rw [← right_sum h2 w.2]; abel

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert

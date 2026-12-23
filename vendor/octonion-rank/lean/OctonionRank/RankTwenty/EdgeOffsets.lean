module

public import OctonionRank.RankTwenty.EdgeControl

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Edge
variable {A B C D : Edge Γ} {F : Index (Γ × ℤ × ℤ)} {k : ℕ} {g : Γ} {n b c m : ℤ}

open Triality CyclicTest
variable {x z u v w : Γ} {l r : ℤ}


def shiftedBand (A : Edge Γ) (l m r : ℤ) :=
  cut A.1 l m - subst (reverse Γ) (cut A.2 (l+r) (m+r))

theorem cut_join (P : ℤ → Index (Γ × ℤ)) (hl : l ≤ r) (hm : r ≤ m) :
    cut P l m = cut P l r + cut P r m := by
  have he : Finset.Ico l m = Finset.Ico l r ∪ Finset.Ico r m := by
    ext i; simp only [Finset.mem_Ico,Finset.mem_union]; omega
  rw [cut,he,cut,cut,Finset.sum_union]
  rw [Finset.disjoint_left]
  intro i hi hi'
  exact (Finset.mem_Ico.mp hi).2.not_ge (Finset.mem_Ico.mp hi').1

theorem small.cut_zero (h : A.small r) (l : ℤ) : cut A.2 l r = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [(h _ (Finset.mem_Ico.mp hi).2).2]
  rfl

def upper (Γ : Type*) [AddCommGroup Γ] : Γ × ℤ →+ Γ × ℤ × ℤ :=
  { toFun := fun p => (p.1,0,p.2),map_zero' := rfl,map_add' := by intros; simp }

theorem Corner.right_order (hc : A.Corner F m) (ho : Order F k) (hn : m ≤ n) :
    Order (A.2 n) k := by
  have he : A.2 n = subst (upper Γ) (twist (t (0,-n,0)) F) := by
    apply index_ext
    rintro ⟨g,c⟩
    rw [hc.2 _ hn,value_subst,value_shift]
    simp [upper,Prod.mk_sub_mk]
  rw [he]
  exact (ho.twist _).subst _

theorem Corner.upper_cut (hc : A.Corner F m) (ho : Order F k) (n : ℤ) :
    Order (cut A.2 m n) k := by
  intro p hp
  rw [cut,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i hi => ((hc.right_order ho (Finset.mem_Ico.mp hi).1).twist _) p hp

theorem shifted_order (hl : A.small (l+r)) (hm : A.large m) (hr : 0 ≤ r) (he : l+r ≤ m) :
    Order (A.residue - shiftedBand A l m r) 6 := by
  obtain ⟨F,hc,ho⟩ := hm
  have h := cutoff_order (l := l) (hl.mono (by omega)) hc ho
  have h' := ((hc.upper_cut ho (m+r)).subst (reverse Γ)).mono (by decide : 5 ≤ 6)
  have hh : cut A.2 (l+r) (m+r) = cut A.2 l m + cut A.2 m (m+r) := by
    rw [cut_join _ he (show m ≤ m+r by omega),cut_join _ (show l ≤ l+r by omega) he,
      hl.cut_zero,zero_add]
  rw [shiftedBand,hh]
  change Order (A.residue - (cut A.1 l m - (subst (reverse Γ) (cut A.2 l m) +
    subst (reverse Γ) (cut A.2 m (m+r))))) 6
  rw [← sub_sub,sub_sub_eq_add_sub,add_sub_right_comm]
  exact h.add h'

end Edge

end
end OctonionRank.RankTwenty.Hilbert

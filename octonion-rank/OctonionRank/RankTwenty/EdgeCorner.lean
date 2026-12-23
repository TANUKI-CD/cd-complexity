module

public import OctonionRank.RankTwenty.DifferenceRules

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Edge
variable {A B C D : Edge Γ} {F : Index (Γ × ℤ × ℤ)} {k : ℕ} {g : Γ} {n b c m : ℤ}

def remnant (F : Index (Γ × ℤ × ℤ)) (m : ℤ) (g : Γ) (n c : ℤ) :=
  (if m ≤ c then value F (g,n+c,c) else 0) -
    (if m ≤ n+c then value F (g,n+c,c) else 0)

theorem remnant_finite (F : Index (Γ × ℤ × ℤ)) (m : ℤ) (g : Γ) (n : ℤ) :
    Function.HasFiniteSupport (remnant F m g n) := by
  refine (Set.finite_Icc (min m (m-n)) (max m (m-n))).subset ?_
  intro c hc
  by_contra hh
  apply hc
  rw [Set.mem_Icc] at hh
  unfold remnant
  split_ifs <;> first | exact sub_self _ | omega

def correction (F : Index (Γ × ℤ × ℤ)) (m : ℤ) : Index (Γ × ℤ) :=
  ofFun fun p => ∑ᶠ c, remnant F m p.1 p.2 c

theorem value_correction (F : Index (Γ × ℤ × ℤ)) (m : ℤ) (g : Γ) (n : ℤ) :
    value (correction F m) (g,n) = ∑ᶠ c, remnant F m g n c := value_ofFun _ _

theorem correction_base (F : Index (Γ × ℤ × ℤ)) (m : ℤ) (u : Γ) :
    twist (gap (u,0)) (correction F m) = correction (twist (gap (u,0,0)) F) m := by
  apply index_ext
  rintro ⟨g,n⟩
  rw [value_gap,Prod.mk_sub_mk,sub_zero,value_correction,value_correction,value_correction,
    ← finsum_sub_distrib (remnant_finite _ _ _ _) (remnant_finite _ _ _ _)]
  apply finsum_congr
  intro c
  simp only [remnant,value_gap,Prod.mk_sub_mk,sub_zero]
  split_ifs <;> ring

def lastColumn (F : Index (Γ × ℤ × ℤ)) (m : ℤ) : Index (Γ × ℤ) :=
  ofFun fun p => value F (p.1,m-1,m-p.2)

theorem column_order (h : Order F k) (m : ℤ) : Order (lastColumn F m) k := by
  let e : Γ × ℤ →+ Γ × ℤ × ℤ := {
    toFun := fun p => (p.1,0,-p.2)
    map_zero' := by simp
    map_add' := by intro p q; simp [add_comm] }
  have he : lastColumn F m = subst e (twist (t (0,1-m,-m)) F) := by
    apply index_ext
    rintro ⟨g,n⟩
    rw [value_subst,value_shift,lastColumn,value_ofFun]
    change value F (g,m-1,m-n) = value F ((g,0,-n)-(0,1-m,-m))
    rw [Prod.mk_sub_mk,Prod.mk_sub_mk,sub_zero,show 0-(1-m) = m-1 by omega,
      show -n - -m = m-n by omega]
  rw [he]
  exact (h.twist _).subst _

theorem correction_weight (F : Index (Γ × ℤ × ℤ)) (m : ℤ) :
    twist (gap (0,1)) (correction F m) =
      correction (twist (gap (0,1,0)) F) m - lastColumn F m := by
  apply index_ext
  rintro ⟨g,n⟩
  rw [value_gap,Prod.mk_sub_mk,sub_zero,value_sub,value_correction,value_correction,
    value_correction,← finsum_sub_distrib (remnant_finite _ _ _ _) (remnant_finite _ _ _ _)]
  let j (c : ℤ) := if c = m-n then value F (g,m-1,c) else (0:ℚ)
  have hj : Function.HasFiniteSupport j := by
    refine (Set.finite_singleton (m-n)).subset ?_
    intro c hc
    by_contra he
    exact hc (ite_eq_right he)
  have hh : value (lastColumn F m) (g,n) = ∑ᶠ c, j c := by
    rw [finsum_eq_single j (m-n) (fun c h => ite_eq_right h),lastColumn,value_ofFun]
    simp [j]
  rw [hh,← finsum_sub_distrib (remnant_finite _ _ _ _) hj]
  apply finsum_congr
  intro c
  simp only [remnant,value_gap,Prod.mk_sub_mk,sub_zero,show n-1+c = n+c-1 by omega,j]
  by_cases hc : c = m-n
  · rw [ite_eq_left hc,show n+c=m by omega]
    simp
    split <;> ring
  simp only [ite_eq_right hc,show (m ≤ n+c-1) = (m ≤ n+c) by apply propext; omega]
  split_ifs <;> ring

theorem correction_order (h : Order F k) (m : ℤ) : Order (correction F m) (k+1) := by
  induction k generalizing F with
  | zero =>
    have he : correction F m = 0 := by
      rw [h.eq_zero]
      apply index_ext
      rintro ⟨g,n⟩
      rw [value_correction]
      simp [remnant,value]
    rw [he]
    exact Order.zero _
  | succ k ih =>
    apply Order.step
    · intro g
      rw [correction_base]
      exact ih (h.diff _)
    rw [correction_weight]
    exact (ih (h.diff _)).sub (column_order h _)

end Edge

end
end OctonionRank.RankTwenty.Hilbert

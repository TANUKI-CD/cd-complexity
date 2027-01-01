import CDComplexity.SmallPower.Selection

/-!
# One alternating step

The coefficient of an unequal pair of directions belongs to a unique
mask. We subtract the sum over the masks after reversing the edge and
switching the two input arrays.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (State Coefs Block Arrays centered_eq)
open MachineProofs.LoopAlgebras Classical
variable {L a b d : ℕ} {P H T : Type} {A : Type*} [CommRing A]

theorem Code.mask_sum (κ : Code L a b) (i j : Fin L) (x : A) :
    (∑ m, if κ.matches i j m then x else 0) = if i = j then 0 else x := by
  by_cases h : i = j
  · subst j; simp [Code.matches]
  · simp [κ.matches_iff i j h,h]

variable [Fintype H]

theorem Code.separate_sum (κ : Code L a b) (B : Index L → Fin L → Fin L × H → A) :
    (∑ v, ∑ i, ∑ h, B v i (i,h)) = (∑ v, ∑ i, ∑ jh, B v i jh) -
      ∑ m, ∑ v, ∑ i, ∑ jh, if κ.matches i jh.1 m then B v i jh else 0 := by
  conv_rhs => rhs;rw [Finset.sum_comm]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  conv_rhs => rhs;rw [Finset.sum_comm]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rhs;rw [Finset.sum_comm]
  rw [←Finset.sum_sub_distrib,Fintype.sum_prod_type]
  simp [mask_sum,sub_ite]

namespace Code
variable (κ : Code L a b) (E : State L a b P H) [Fintype P] [Fintype T]
    (c : Coefs A L H) (x y : Arrays A L (T × Block a b d) E.Space)

def contribution (v : Index L) (i : Fin L) (jh : Fin L × H) :=
  c v jh.1 jh.2 * ∑ t, κ.freshEntry E i jh.1 jh.2
    (E.freshData x v t) (E.freshData y (toggle v i) t)

theorem main_sum : κ.mainTerm E c x y = ∑ v, ∑ i, ∑ jh, κ.contribution E c x y v i jh := by
  rw [Code.mainTerm,centered_eq]
  simp only [Fintype.sum_prod_type,main_pairing,contribution]

theorem diag_sum : κ.value E c x y = ∑ v, ∑ i, ∑ h, κ.contribution E c x y v i (i,h) := by
  simp only [value,contribution,fresh_diag,Fintype.sum_prod_type,State.freshData]

theorem remainder_sum (m : Mask a) :
    κ.remainder E m c x y =
      ∑ v, ∑ i, ∑ jh, if κ.matches i jh.1 m then κ.contribution E c x y v i jh else 0 := by
  rw [remainder,value,Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (toggleEquiv i)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun jh _ => ?_
  simp only [toggleEquiv,Equiv.coe_fn_mk,nextCoefs,toggle_twice]
  by_cases h : κ.matches i jh.1 m
  · rw [ite_eq_left h,ite_eq_left h,contribution]
    congr 1
    exact Finset.sum_congr rfl fun t _ => (κ.fresh_off E jh.2
      (E.freshData x v t) (E.freshData y (toggle v i) t) h).symm
  · rw [ite_eq_right h,zero_mul,ite_eq_right h]

/-- Equation (6.11) with the sign of the remainder taken outside the sum. -/
theorem step :
    κ.value E c x y = κ.mainTerm E c x y - ∑ m, κ.remainder E m c x y := by
  rw [κ.diag_sum E c x y,κ.main_sum]
  simp_rw [remainder_sum]
  exact κ.separate_sum _

end Code
end CDComplexity.SmallPower

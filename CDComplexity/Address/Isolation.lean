import CDComplexity.Address.Slot

/-!
# Isolation of the prescribed motion

The products over single slots are genuine tensor products. Summing
over all intermediate words subject to the prescribed letters therefore
gives the product of the single-slot factors, including the zero factors
at mismatched marks.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Walsh Finset Classical

variable {C D K : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]

abbrev before (D K : Type) [Fintype D] [Fintype K] [DecidableEq K] :=
  grid (fun _ : D × K => enter K)

abbrev after (D K : Type) [Fintype D] [Fintype K] [DecidableEq K] :=
  grid (fun _ : D × K => leave K)

omit [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] in
theorem matches_iff (a x : D → K) (w : Word D K) :
    (∀ s, On a s → w s = star (x s.1)) ↔ Matches a x w := by
  refine ⟨fun h i => h _ rfl,?_⟩
  rintro h ⟨i,k⟩ hk
  change k = a i at hk
  subst k
  exact h i

theorem transfer_sum (a x : D → K) (j i : Word D K) :
    (∑ w, if Matches a x w then after D K j w * before D K w i else 0) = transfer a x j i := by
  rw [transfer]
  simp only [factor,Fintype.prod_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : Matches a x w
  · rw [ite_eq_left h,after,before,grid_apply,grid_apply,←prod_mul_distrib]
    exact prod_congr rfl fun s _ => (ite_eq_left ((matches_iff a x w).mpr h s)).symm
  · rw [ite_eq_right h]
    obtain ⟨s,hs⟩ := not_forall.mp (mt (matches_iff a x w).mp h)
    exact (prod_eq_zero (mem_univ s) (ite_eq_right hs)).symm

def face (p : C ↪ (D → K)) (r : Site C D K) := line (p r.1) r.2

theorem isolate (p : C ↪ (D → K)) (x : D → K) (a : C) (j i : Site C D K) :
    (∑ w, if Matches (p a) x w then
      after D K (face p j) w * before D K w (face p i) else 0) =
      if j.1 = a ∧ j = i then 1 else 0 := by
  rw [transfer_sum]
  obtain ⟨b,t⟩ := j
  obtain ⟨c,u⟩ := i
  by_cases hb : b = a
  · subst b
    by_cases hc : c = a
    · subst c
      simp [face,transfer_eq]
    · rw [face,face,vanish_right _ _ (p.injective.ne hc)]
      simp [Ne.symm hc]
  · rw [face,face,vanish_left _ _ (p.injective.ne hb)]
    simp [hb]

end CDComplexity.Address

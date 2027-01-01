import CDComplexity.Address.Sites

/-!
# The two changes of letters

On an unselected slot the product transmits ordinary letters and
annihilates the marked row and column. On a selected slot the middle
letter is prescribed, and a marked input reaches a marked output with
coefficient one. All coefficients are integers.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Classical Matrix Finset

variable {K D : Type} [Fintype K] [DecidableEq K]

def enter (K : Type) [DecidableEq K] : Matrix (Letter K) (Letter K) ℤ := of fun m i =>
  match m,i with
  | some (some x), some (some y) => if x = y then 1 else 0
  | none, some (some _) => -1
  | some _, some none => 1
  | _,_ => 0

def leave (K : Type) [Fintype K] [DecidableEq K] : Matrix (Letter K) (Letter K) ℤ := of fun j m =>
  match j,m with
  | some (some x), some (some y) => if x = y then 1 else 0
  | some (some _), some none => -1
  | some none, some none => -(Fintype.card K:ℤ)
  | some none, _ => 1
  | _,_ => 0

def factor (a x : D → K) (s : D × K) (j i : Letter K) : ℤ :=
  ∑ m, if On a s → m = star (x s.1) then leave K j m * enter K m i else 0

variable {a x : D → K} {s : D × K}

theorem off_star (h : ¬ On a s) (j i : K) :
    factor a x s (star j) (star i) = if j = i then 1 else 0 := by
  simp [factor,h,Fintype.sum_option,leave,enter,star]

theorem off_mark_left (h : ¬ On a s) (i : Letter K) :
    factor a x s (mark K) i = 0 := by
  rcases i with _|(_|i) <;> simp [factor,h,Fintype.sum_option,leave,enter,mark]

theorem off_mark_right (h : ¬ On a s) (j : Letter K) :
    factor a x s j (mark K) = 0 := by
  rcases j with _|(_|j) <;> simp [factor,h,Fintype.sum_option,leave,enter,mark]

theorem on_mark (h : On a s) :
    factor a x s (mark K) (mark K) = 1 := by
  simp [factor,h,leave,enter,star,mark]

variable [Fintype D]

def transfer (a x : D → K) (j i : Word D K) := ∏ s, factor a x s (j s) (i s)

theorem vanish_left (a x : D → K) {c : D → K} (hc : c ≠ a)
    (u : Spare D K → K) (i : Word D K) :
    transfer a x (line c u) i = 0 := by
  obtain ⟨k,h⟩ := Function.ne_iff.mp hc
  refine prod_eq_zero (mem_univ (slot c k)) ?_
  rw [line_slot,off_mark_left (show ¬On a (slot c k) from h)]

theorem vanish_right (a x : D → K) {c : D → K} (hc : c ≠ a)
    (j : Word D K) (u : Spare D K → K) :
    transfer a x j (line c u) = 0 := by
  obtain ⟨k,h⟩ := Function.ne_iff.mp hc
  refine prod_eq_zero (mem_univ (slot c k)) ?_
  rw [line_slot,off_mark_right (show ¬On a (slot c k) from h)]

theorem transfer_eq [DecidableEq D] (a x : D → K) (t u : Spare D K → K) :
    transfer a x (line a t) (line a u) = if t = u then 1 else 0 := by
  by_cases ht : t = u
  · subst t
    rw [ite_eq_left rfl]
    apply prod_eq_one
    intro s _
    by_cases h : On a s
    · rw [line_on h,on_mark h]
    · rw [line_off h,off_star h,ite_eq_left rfl]
  · obtain ⟨i,h⟩ := Function.ne_iff.mp ht
    obtain ⟨q,rfl⟩ := (spare a).surjective i
    rw [ite_eq_right ht]
    refine prod_eq_zero (mem_univ q.val) ?_
    rw [line_off q.property,line_off q.property,off_star q.property]
    exact ite_eq_right h

end CDComplexity.Address

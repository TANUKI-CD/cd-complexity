import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.Units
import Mathlib.Tactic.Ring

/-!
# Interpolation in the integral binomial basis

The predictor needs interpolation on consecutive integers. Routing
needs interpolation at every other integer. A finite difference of
step two lowers degree with leading coefficient 2 in the binomial
basis, so both problems are solvable over every ring with 2 a unit.
-/

set_option autoImplicit false
namespace CDComplexity.Walsh

variable {R : Type*} [CommRing R] {k d e s : ℕ} {f g : ℕ → R}

inductive Binomial (d : ℕ) : (ℕ → R) → Prop
  | term (k : ℕ) (hk : k ≤ d) (r : R) : Binomial d (fun n => r * n.choose k)
  | add {f g : ℕ → R} : Binomial d f → Binomial d g → Binomial d (fun n => f n + g n)

namespace Binomial

theorem mono (h : Binomial d f) (hde : d ≤ e) : Binomial e f := by
  induction h with
  | term k hk r => exact .term _ (hk.trans hde) r
  | add _ _ hf hg => exact .add hf hg

theorem const (r : R) : Binomial d (fun _ => r) := by
  simpa using (term 0 (Nat.zero_le d) r)

theorem scale (h : Binomial d f) (r : R) : Binomial d (fun n => r * f n) := by
  induction h with
  | term k hk a => simpa only [mul_assoc] using (term k hk (r*a))
  | add _ _ hf hg => simp only [mul_add];exact .add hf hg

theorem sub (h : Binomial d f) (h' : Binomial d g) : Binomial d (fun n => f n - g n) := by
  simpa [sub_eq_add_neg] using h.add (h'.scale (-1))

theorem choose (R : Type*) [CommRing R] (k : ℕ) : Binomial k (fun n => (n.choose k:R)) := by
  simpa using (term k le_rfl (1:R))

theorem diff_two (R : Type*) [CommRing R] (n k : ℕ) :
    ((n+2).choose (k+2):R) - n.choose (k+2) =
      2 * n.choose (k+1) + (n.choose k:R) := by
  simp only [Nat.choose_succ_succ,Nat.cast_add]
  ring

theorem integral_term (h2 : IsUnit (2:R)) (hs : s=1 ∨ s=2) (k : ℕ) :
    ∃ P : ℕ → R, Binomial (k+1) P ∧ ∀ n, P (n+s) - P n = n.choose k := by
  rcases hs with rfl | rfl
  · refine ⟨_,choose R (k+1),fun n => ?_⟩
    rw [Nat.choose_succ_succ,Nat.cast_add,add_sub_cancel_right]
  obtain ⟨a,ha⟩ : ∃ a : R, a*2 = 1 := by
    obtain ⟨u,hu⟩ := h2
    exact ⟨↑u⁻¹,by rw [←hu,Units.inv_mul]⟩
  induction k with
  | zero =>
    refine ⟨_,(choose R 1).scale a,fun n => ?_⟩
    simp only [Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    rw [mul_add,add_sub_cancel_left,ha]
  | succ k ih =>
    obtain ⟨P,hP,h⟩ := ih
    refine ⟨_,((choose R (k+2)).sub (hP.mono (by omega))).scale a,fun n => ?_⟩
    calc
      _ = a * ((((n+2).choose (k+2):R) - n.choose (k+2)) - (P (n+2) - P n)) := by ring
      _ = _ := by rw [diff_two,h,add_sub_cancel_right,←mul_assoc,ha,one_mul]

theorem integral (h : Binomial d f) (h2 : IsUnit (2:R)) (hs : s=1 ∨ s=2) :
    ∃ P : ℕ → R, Binomial (d+1) P ∧ ∀ n, P (n+s) - P n = f n := by
  induction h with
  | term k hk r =>
    obtain ⟨P,hP,he⟩ := integral_term h2 hs k
    exact ⟨_,(hP.mono (Nat.succ_le_succ hk)).scale r,fun n => by rw [←mul_sub,he]⟩
  | add _ _ hf hg =>
    obtain ⟨P,hP,he⟩ := hf
    obtain ⟨Q,hQ,hq⟩ := hg
    exact ⟨_,hP.add hQ,fun n => by simp only [←he,←hq];ring⟩

theorem interpolate (h2 : IsUnit (2:R)) (hs : s=1 ∨ s=2) (u d : ℕ) (y : ℕ → R) :
    ∃ P : ℕ → R, Binomial d P ∧ ∀ i ≤ d, P (u+s*i) = y i := by
  induction d generalizing y with
  | zero => exact ⟨_,const (y 0),fun i hi => by rw [Nat.eq_zero_of_le_zero hi]⟩
  | succ d ih =>
    obtain ⟨P,hP,he⟩ := ih (fun i => y (i+1) - y i)
    obtain ⟨Q,hQ,hq⟩ := hP.integral h2 hs
    refine ⟨_,hQ.add (const (y 0 - Q u)),fun i hi => ?_⟩
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,←add_assoc]
      have h := (hq (u+s*i)).trans (he i (by omega))
      rw [←sub_add_cancel (Q (u+s*i+s)) (Q (u+s*i)),h,add_assoc,ih (by omega),sub_add_cancel]

end Binomial
end CDComplexity.Walsh

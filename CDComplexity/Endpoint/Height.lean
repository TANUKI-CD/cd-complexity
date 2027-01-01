import CDComplexity.Endpoint.FiniteWalsh
import Alman.Sharp.HSharpWalsh
import Mathlib.Algebra.CharP.Invertible

/-!
# The upper bound as a function of the available denominators

At level n the threshold is a tower of twos of fixed height in n+2.
It is sufficient to invert the positive integers up to this threshold.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Endpoint

universe u
variable {R : Type u} [CommRing R] {n t : ℕ}

theorem Endpoint.UnitsTo.two (ht : UnitsTo R (Sharp.tower t (n+2))) :
    IsUnit (2:R) := by
  have h : 2 ≤ Sharp.tower t (n+2) := (Nat.le_add_left 2 n).trans (Sharp.tower.input ..)
  simpa only [Nat.cast_ofNat] using ht 2 (by decide) (h.trans Nat.lt_two_pow_self.le)

theorem Endpoint.UnitsTo.of_prime (p : ℕ) [CharP R p] (hp : p.Prime)
    (h : 2^t < p) : UnitsTo R t := by
  intro m hm hle
  exact (CharP.isUnit_natCast_iff hp).mpr fun hd => (hle.trans_lt h).not_ge (Nat.le_of_dvd hm hd)

theorem theoremB_height :
    ∃ (B : ℝ) (e : ℕ), 0 < B ∧
      ∀ (R : Type u) [CommRing R] [Nontrivial R], ∀ n : ℕ,
        UnitsTo R (Sharp.tower e (n+2)) →
        let b := B * 2^n * growth (1/2) n
        omegaArith R n ≤ b ∧ cdArith R n ≤ b ∧ loopArith R n ≤ b := by
  obtain ⟨C,hC,hc⟩ := cube_arithmetic_pos.{u} (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨a,e,_,hf⟩ := Sharp.hsquare_root
  have hh : (0:ℝ) ≤ 3*a+1 := by positivity
  refine ⟨4000*(C+(3*a+1)+4),e,by positivity,?_⟩
  intro R _ _ n h
  obtain ⟨d,hx,hd⟩ := cost_at_level h (hf n)
  exact arithmetic_bounds_at hC hh hc hx hd h.two

end CDComplexity

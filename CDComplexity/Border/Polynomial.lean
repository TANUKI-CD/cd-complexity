import CDComplexity.Border.Formal
import OpenTanuki.Border.Approximation
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Div

/-!
# Finite polynomial approximations from arbitrary Laurent decompositions

Clear a common power of the parameter from the three lists of factors.
Truncating at three times that power retains all coefficients through
the first surviving one. This gives an Open TANUKI polynomial
approximation over the same ring.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Border OpenTanuki Filter
variable {R : Type*} [CommRing R] {r m n k : ℕ}

namespace Border

theorem clear_factors {I : Type*} [Finite I] (a : Fin r → I → LaurentSeries R) :
    ∀ᶠ d : ℕ in atTop, ∀ i j, ∃ p : PowerSeries R, seriesPS p = mon R d * a i j := by
  simp only [eventually_all]
  intro i j
  obtain ⟨l,c,h⟩ := Lead.exists_lead (a i j)
  filter_upwards [eventually_ge_atTop (1-l).toNat] with d hd
  obtain ⟨p,_,hp⟩ := ((h.shift (d:ℤ)).weaker (l := 0) (by omega)).to_powerSeries
  exact ⟨p,hp⟩

private theorem trunc_triple (a b c : PowerSeries R) {i d : ℕ} (hi : i < d) :
    (PowerSeries.trunc d a * PowerSeries.trunc d b * PowerSeries.trunc d c).coeff i =
      PowerSeries.coeff i (a*b*c) := by
  open PowerSeries in
    have h : trunc d ((trunc d a * trunc d b * trunc d c : Polynomial R) : PowerSeries R) =
        trunc d (a*b*c) := by
      rw [Polynomial.coe_mul, Polynomial.coe_mul, trunc_mul_trunc, mul_assoc,
        trunc_trunc_mul, ← mul_assoc, mul_right_comm a, trunc_mul_trunc, mul_right_comm a]
  have he := congrArg (fun p : Polynomial R => p.coeff i) h
  simpa only [PowerSeries.coeff_trunc, ite_eq_left hi, Polynomial.coeff_coe] using he

theorem cleared_sum {d : ℕ} (a b c : Fin r → PowerSeries R) (p : PowerSeries R)
    (ha : ∑ l, a l * b l * c l = PowerSeries.X ^ d * p) :
    ∃ q : Polynomial R, q.coeff 0 = PowerSeries.constantCoeff p ∧
      Polynomial.X ^ d * q =
        ∑ l, PowerSeries.trunc (d+1) (a l) * PowerSeries.trunc (d+1) (b l) *
          PowerSeries.trunc (d+1) (c l) := by
  let Q := ∑ l, PowerSeries.trunc (d+1) (a l) * PowerSeries.trunc (d+1) (b l) *
    PowerSeries.trunc (d+1) (c l)
  have hc (i : ℕ) (hi : i ≤ d) :
      Q.coeff i = PowerSeries.coeff i (PowerSeries.X ^ d * p) := by
    rw [← ha, map_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun l _ => trunc_triple _ _ _ (Nat.lt_succ_of_le hi)
  have hd : Polynomial.X^d ∣ Q := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    rw [hc i hi.le, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hi)]
  obtain ⟨q,hq⟩ := hd
  refine ⟨q,?_,hq.symm⟩
  have h := hc d le_rfl
  rw [hq, Polynomial.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at h
  simpa using h

theorem cancel_shift {d : ℕ} {a b c : Fin r → LaurentSeries R} {a' b' c' : Fin r → PowerSeries R}
    (ha : ∀ l, seriesPS (a' l) = mon R d * a l) (hb : ∀ l, seriesPS (b' l) = mon R d * b l)
    (hc : ∀ l, seriesPS (c' l) = mon R d * c l) (p : PowerSeries R)
    (hp : seriesPS p = ∑ l, a l * b l * c l) :
    ∑ l, a' l * b' l * c' l = PowerSeries.X ^ (3*d) * p := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  change seriesPS _ = seriesPS _
  rw [map_sum, map_mul, hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : seriesPS (PowerSeries.X ^ (3*d) : PowerSeries R) = mon R d ^ 3 := by
    rw [mon_pow, show (↑(3:ℕ) : ℤ) * ↑d = ↑(3*d) by push_cast; rfl]
    exact HahnSeries.ofPowerSeries_X_pow _
  rw [he, map_mul, map_mul, ha, hb, hc]
  ring

end Border

theorem FormalLE.polynomial {T : Tensor m n k R} (h : FormalLE T r) :
    ∃ d, HasPolynomialApproximation T r d := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨d, ha, hb, hc⟩ := ((clear_factors a).and ((clear_factors b).and (clear_factors c))).exists
  choose A hA using ha
  choose B hB using hb
  choose C hC using hc
  choose P hP hP' using fun i j o => (h i j o).to_powerSeries
  have hQ (i j o) := cleared_sum (fun l => A l i) (fun l => B l j) (fun l => C l o) (P i j o)
    (cancel_shift (fun l => hA l i) (fun l => hB l j) (fun l => hC l o) _ (hP' i j o))
  choose Q hq he using hQ
  exact ⟨3*d,Q,by funext i j o; exact (hq i j o).trans (hP i j o),⟨⟨
    fun l i => PowerSeries.trunc (3*d+1) (A l i), fun l j => PowerSeries.trunc (3*d+1) (B l j),
    fun l o => PowerSeries.trunc (3*d+1) (C l o), he⟩⟩⟩

end CDComplexity

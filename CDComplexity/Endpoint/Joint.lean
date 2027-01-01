import CDComplexity.Endpoint.Transport
import CDComplexity.Endpoint.Theta

/-!
# Joint programs and real doubling parameters

The same constants work for any number of products. In particular
the lower bounds allow sharing of gates among the products, even
when the program has access to nonlinear operations.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki.StraightLine

universe u

/-- The sharp order for the general input arrangement of Theorem A,
including the fixed multiplier and simultaneous products. -/
theorem products_theta :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (R : Type u) [CommRing R] [Nontrivial R] [Algebra ℚ R]
        (n J d : ℕ) (I : ProductInputs n J d), 3 ≤ n → 1 ≤ J →
        let s := (J : ℝ) * 2^n * Real.sqrt n
        (∀ m (P : Program R d m), ComputesProducts P I → a*s ≤ P.cost Costs.total) ∧
        ∃ m, ∃ P : Program R d m, ComputesProducts P I ∧ (P.cost Costs.total : ℝ) ≤ b*s := by
  obtain ⟨_,b,_,hb,h⟩ := arithmetic_theta_rational.{u}
  refine ⟨lowerConstant,b,lowerConstant_pos,hb,?_⟩
  intro R _ _ _ n J d I hn hJ
  obtain ⟨_,P,hP,hc⟩ := products_program R I
  refine ⟨fun m Q hQ => ?_,_,P,hP,?_⟩
  · rw [← mul_assoc,← mul_assoc]
    exact theoremA (Endpoint.two_unit (algebraMap ℚ R)) hn hJ hQ
  · refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (h R n hn).2.1 (Nat.cast_nonneg J)).trans_eq (by ring)

/-- For independent pairs, a single quadratic extension suffices
whenever each parameter is a square up to sign. -/
theorem parameter_theta :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (R : Type u) [CommRing R] [Nontrivial R] [Algebra ℚ R]
        (μ : ℕ → R) (n J : ℕ), 3 ≤ n → 1 ≤ J →
        (∀ k, 1 ≤ k → k ≤ n → IsUnit (μ k)) →
        (∀ k, 1 ≤ k → k ≤ n → ∃ r : R, r^2 = -μ k ∨ r^2 = μ k) →
        let s := (J : ℝ) * 2^n * Real.sqrt n
        (∀ m (P : Program R (J * 2^n + J * 2^n) m),
          ComputesParameterized μ n J P → a*s ≤ P.cost Costs.total) ∧
        ∃ m, ∃ P : Program R (J * 2^n + J * 2^n) m,
          ComputesParameterized μ n J P ∧ (P.cost Costs.total : ℝ) ≤ b*s := by
  obtain ⟨_,b,_,hb,h⟩ := arithmetic_theta_rational.{u}
  refine ⟨lowerConstant,6*(b+6),lowerConstant_pos,by positivity,?_⟩
  intro R _ _ _ μ n J hn hJ hu hs
  obtain ⟨_,P,hP,hc⟩ := parameter_program hu hs J
  refine ⟨fun m Q hQ => ?_,_,P,hP,?_⟩
  · rw [← mul_assoc,← mul_assoc]
    exact parameter_lower (Endpoint.two_unit (algebraMap ℚ R)) hn hJ hu hQ
  · refine (Nat.cast_le.mpr hc).trans ?_
    push_cast
    have hn' : 1 ≤ Real.sqrt n :=
      Real.one_le_sqrt.mpr (by exact_mod_cast show 1 ≤ n by omega)
    have hg := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^n) hn'
    calc
      _ ≤ (J:ℝ)*(6*(b*(2^n*Real.sqrt n)+6*(2^n*Real.sqrt n))) := by
        gcongr
        exact (h R n hn).2.1
      _ = _ := by ring

/-- All nonzero real doubling parameters, of either sign. -/
theorem real_parameter_theta :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (μ : ℕ → ℝ) (n J : ℕ), 3 ≤ n → 1 ≤ J →
      (∀ k, 1 ≤ k → k ≤ n → μ k ≠ 0) →
      let s := (J : ℝ) * 2^n * Real.sqrt n
      (∀ m (P : Program ℝ (J * 2^n + J * 2^n) m),
        ComputesParameterized μ n J P → a*s ≤ P.cost Costs.total) ∧
      ∃ m, ∃ P : Program ℝ (J * 2^n + J * 2^n) m,
        ComputesParameterized μ n J P ∧ (P.cost Costs.total : ℝ) ≤ b*s := by
  obtain ⟨a,b,ha,hb,h⟩ := parameter_theta.{0}
  refine ⟨a,b,ha,hb,fun μ n J hn hJ hu =>
    h ℝ μ n J hn hJ (fun k hk he => isUnit_iff_ne_zero.mpr (hu k hk he)) ?_⟩
  intro k _ _
  rcases le_total (μ k) 0 with h|h
  · exact ⟨_,Or.inl (Real.sq_sqrt (neg_nonneg.mpr h))⟩
  · exact ⟨_,Or.inr (Real.sq_sqrt h)⟩

end CDComplexity

import CDComplexity.Endpoint.Theta
import CDComplexity.Endpoint.Pointwise

/-!
# The two bounds directly on programs and ordinary inputs

Both comparisons use the natural logarithm and N = 2^n, also for the
loop algebra. The statements of correctness here use the original
recursive multiplication and the signed basis rule.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki.StraightLine MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
universe u

/-- Lower bounds on every successful program and upper bounds witnessed
by programs. No formal polynomials occur in the statement. -/
theorem programs_theta :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (R : Type u) [CommRing R] [Nontrivial R] [Algebra ℚ R], ∀ n : ℕ, 3 ≤ n →
        let N : ℕ := 2^n
        let s := (N:ℝ) * Real.sqrt (Real.log N)
        let cd := fun m (P : Program R (N+N) m) =>
          ∃ out : Index n → Fin m, ∀ (x y : Index n → R) i,
            P.run (Fin.append (x ∘ (enumWord n).symm) (y ∘ (enumWord n).symm)) (out i) =
              multiply (fun _ => -1) n x y i
        let loop := fun m (P : Program R (2*N+2*N) m) =>
          ∃ out : SignedIndex n → Fin m, ∀ (x y : SignedIndex n → R) i,
            P.run (Fin.append (x ∘ (enumLoop n).symm) (y ∘ (enumLoop n).symm)) (out i) =
              ∑ j, ∑ k, if signedMultiply n j k = i then x j * y k else 0
        (∀ m P, cd m P → a*s ≤ P.cost Costs.total) ∧
        (∃ m, ∃ P, cd m P ∧ (P.cost Costs.total : ℝ) ≤ b*s) ∧
        (∀ m P, loop m P → a*s ≤ P.cost Costs.total) ∧
        (∃ m, ∃ P, loop m P ∧ (P.cost Costs.total : ℝ) ≤ b*s) := by
  obtain ⟨a,b,ha,hb,h⟩ := arithmetic_theta_rational.{u}
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.sqrt (Real.log 2) := by positivity
  refine ⟨a / Real.sqrt (Real.log 2), b / Real.sqrt (Real.log 2),
    by positivity, by positivity, ?_⟩
  intro R _ _ _ n hn
  obtain ⟨l₁,u₁,l₂,u₂⟩ := h R n hn
  have e (t : ℝ) : t / Real.sqrt (Real.log 2) *
      ((↑(2^n:ℕ):ℝ) * Real.sqrt (Real.log (↑(2^n:ℕ):ℝ))) =
      t * (2^n * Real.sqrt n) := by
    push_cast
    rw [Real.log_pow,Real.sqrt_mul (by positivity),← mul_assoc,← mul_assoc]
    field_simp
  dsimp only
  rw [e,e]
  obtain ⟨m,P,hP,o,ho⟩ := (cd_arith_iff_pointwise (R := R) (n := n)).mp le_rfl
  obtain ⟨k,Q,hQ,p,hp⟩ := (loop_arith_iff_pointwise (R := R) (n := n)).mp le_rfl
  refine ⟨fun i U hU => ?_,⟨m,P,⟨o,ho⟩,(Nat.cast_le.mpr hP).trans u₁⟩,
    fun i U hU => ?_,⟨k,Q,⟨p,hp⟩,(Nat.cast_le.mpr hQ).trans u₂⟩⟩
  · exact l₁.trans (Nat.cast_le.mpr (cd_arith_iff_pointwise.mpr ⟨i,U,le_rfl,hU⟩))
  · exact l₂.trans (Nat.cast_le.mpr (loop_arith_iff_pointwise.mpr ⟨i,U,le_rfl,hU⟩))

end CDComplexity

import CDComplexity.Consequences.Separation

/-!
# Linear operations in programs with few products

In a bilinear algorithm the products of two computed linear forms use
`mul`, and the linear maps use `add`, `sub` and `smul`. We count these
instructions in the same program, allowing shared intermediate results.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Filter Topology OpenTanuki.StraightLine
universe u

theorem program_cost_split {R : Type*} {d m : ℕ} (P : Program R d m) :
    P.cost Costs.total = P.cost Costs.multiplicative +
      (P.cost Costs.additive + P.cost Costs.scalar) := by
  induction P with
  | input => rfl
  | step P op ih =>
    simp only [Program.cost, ih]
    cases op <;>
      simp only [Instr.cost, Costs.total, Costs.multiplicative,
        Costs.additive, Costs.scalar] <;> omega

/-- For a fixed product budget per block, the threshold on the level is
uniform in the coefficient ring and the number of products in a batch.
Only the Walsh inequality at that batch size is needed. -/
theorem linear_gates_of_walsh {a : ℝ} (ha : 0 < a) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {J : ℕ}, WalshLowerAt.{u} J a →
      ∀ {R : Type u} [CommRing R] [Nontrivial R], IsUnit (2:R) →
        ∀ {d m : ℕ} {P : Program R d m} {I : ProductInputs n J d}, ComputesProducts P I →
          P.cost Costs.multiplicative ≤ J * (B * (1 + logStar n) * 2^n) →
          a / (4 * Real.sqrt 3) / 2 * J * 2^n * Real.sqrt n ≤
            (P.cost Costs.additive + P.cost Costs.scalar : ℕ) := by
  let c := a / (4 * Real.sqrt 3)
  have hc : 0 < c := transferConstant_pos ha
  have hb := logStar_small.const_mul (B:ℝ)
  rw [mul_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds (half_pos hc)), eventually_ge_atTop 3] with n h hn
  intro J hw R _ _ h2 d m P I hp hm
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  change B * ((1 + (logStar n:ℝ)) / Real.sqrt n) < c / 2 at h
  rw [← mul_div_assoc, div_lt_iff₀ hs] at h
  have hmul : (P.cost Costs.multiplicative : ℝ) ≤
      J * ((B:ℝ) * (1 + logStar n) * 2^n) := by exact_mod_cast hm
  have hhalf := mul_le_mul_of_nonneg_right h.le (by positivity : (0:ℝ) ≤ J * (2:ℝ)^n)
  have htotal := theoremA_of_walsh hw ha h2 hn hp
  rw [program_cost_split, Nat.cast_add] at htotal
  dsimp [c] at hhalf
  linarith only [htotal, hhalf, hmul]

end CDComplexity

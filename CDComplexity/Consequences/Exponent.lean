import CDComplexity.TheoremB
import CDComplexity.Arithmetic.LowerTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic exponent

The level n is the binary logarithm of the dimension. Taking the
same logarithm in the numerator and denominator cancels the base
change, so we use the natural logarithm in Lean.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Filter Topology
universe u

def exponent (f : ℕ → ℕ) (n : ℕ) :=
  Real.log ((f n:ℝ)/2^n) / Real.log n

def ArithmeticUpper (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
    (f n:ℝ) ≤ B*2^n*growth (1/2+ε) n

def ArithmeticLower (f : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → c * 2^n * Real.sqrt n ≤ f n

variable {c : ℝ} {f : ℕ → ℕ} {n : ℕ}

theorem growth_le (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    growth s n ≤ (2:ℝ)^s * (n:ℝ)^s := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hs

theorem ArithmeticLower.pos (h : ArithmeticLower f c) (hc : 0 < c) (hn : 3 ≤ n) :
    0 < (f n:ℝ) := by
  have : 0 < n := by omega
  exact lt_of_lt_of_le (by positivity) (h n hn)

theorem exponent_lower (h : ArithmeticLower f c) (hc : 0 < c) (hn : 3 ≤ n) :
    Real.log c / Real.log n + 1/2 ≤ exponent f n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp := Real.log_pos hn'
  have h₁ : c * Real.sqrt n ≤ (f n:ℝ)/2^n := by
    rw [le_div_iff₀ (by positivity),mul_right_comm]
    exact h n hn
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul hc.ne' (by positivity),Real.log_sqrt (by positivity)] at h₂
  unfold exponent
  field_simp
  linarith

theorem exponent_upper (hn : 3 ≤ n) (hpos : 0 < (f n:ℝ))
    {s B : ℝ} (hs : 0 ≤ s) (hb : 0 < B) (h : (f n:ℝ) ≤ B*2^n*growth s n) :
    exponent f n ≤ Real.log (B*2^s) / Real.log n + s := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp := Real.log_pos hn'
  have h₁ : (f n:ℝ)/2^n ≤ B*2^s*(n:ℝ)^s := by
    rw [div_le_iff₀ (by positivity)]
    exact (h.trans (mul_le_mul_of_nonneg_left (growth_le (by omega) hs)
      (by positivity))).trans (le_of_eq (by ring))
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity)] at h₂
  unfold exponent
  field_simp
  linarith

theorem exponent_limit (hl : ArithmeticLower f c) (hc : 0 < c) (hu : ArithmeticUpper f) :
    Tendsto (exponent f) atTop (𝓝 (1/2)) := by
  have hab (a b : ℝ) : Tendsto (fun n : ℕ => a / Real.log n + b) atTop (𝓝 b) := by
    simpa using ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop a).add
      (tendsto_const_nhds (x := b))
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [(hab (Real.log c) (1/2)).eventually (lt_mem_nhds ha),
      eventually_ge_atTop 3] with n h hn
    exact lt_of_lt_of_le h (exponent_lower hl hc hn)
  · intro a ha
    obtain ⟨s,h₁,h₂⟩ := exists_between ha
    obtain ⟨B,hB,hb⟩ := hu (s-1/2) (by linarith)
    rw [show 1/2+(s-1/2) = s by ring] at hb
    filter_upwards [(hab (Real.log (B*2^s)) s).eventually (gt_mem_nhds h₂),
      eventually_ge_atTop 3] with n h hn
    exact lt_of_le_of_lt (exponent_upper hn (hl.pos hc hn) (by linarith) hB (hb n)) h

variable {R : Type u} [CommRing R] [Nontrivial R]

theorem arithmetic_upper (h2 : IsUnit (2:R)) :
    ArithmeticUpper (cdArith R) ∧ ArithmeticUpper (loopArith R) ∧ ArithmeticUpper (omegaArith R) := by
  refine ⟨?_,?_,?_⟩ <;> intro ε he <;> obtain ⟨B,hB,h⟩ := theoremB.{u} he
  · exact ⟨B,hB,fun n => (h R h2 n).2.1⟩
  · exact ⟨B,hB,fun n => (h R h2 n).2.2⟩
  · exact ⟨B,hB,fun n => (h R h2 n).1⟩

variable {a : ℝ}

theorem cd_exponent_of_walsh (hw : WalshLowerAt.{u} 1 a) (ha : 0 < a)
    (h2 : IsUnit (2:R)) : Tendsto (exponent (cdArith R)) atTop (𝓝 (1/2)) :=
  exponent_limit (fun _ hn => cd_arith_lower_of_walsh hw ha h2 hn) (transferConstant_pos ha) (arithmetic_upper h2).1

theorem loop_exponent_of_walsh (hw : WalshLowerAt.{u} 1 a) (ha : 0 < a)
    (h2 : IsUnit (2:R)) : Tendsto (exponent (loopArith R)) atTop (𝓝 (1/2)) :=
  exponent_limit (fun _ hn => loop_arith_lower_of_walsh hw ha h2 hn) (transferConstant_pos ha)
    (arithmetic_upper h2).2.1

end CDComplexity

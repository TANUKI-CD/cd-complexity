import CDComplexity.Arithmetic.Complexity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pointwise evaluation over a rational algebra

Over a ℚ-algebra one can test polynomial identities on ordinary
inputs, including when the coefficient ring has zero divisors.
Apply a rational linear functional to the coefficients and evaluate
at rational points. Such functionals separate the coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open MvPolynomial OpenTanuki StraightLine

variable {σ R : Type*} [CommRing R] [Algebra ℚ R] {n k m : ℕ}

private def project (ℓ : Module.Dual ℚ R) (p : MvPolynomial σ R) : MvPolynomial σ ℚ :=
  ∑ d ∈ p.support, monomial d (ℓ (p.coeff d))

private theorem project_eval (ℓ : Module.Dual ℚ R) (p : MvPolynomial σ R) (x : σ → ℚ) :
    eval x (project ℓ p) = ℓ (eval (algebraMap ℚ R ∘ x) p) := by
  rw [project,map_sum,eval_eq (algebraMap ℚ R ∘ x),map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial,Finsupp.prod,mul_comm,mul_comm (p.coeff d)]
  simp only [Function.comp_apply,← map_pow,← map_prod,← Algebra.smul_def,map_smul,smul_eq_mul]

private theorem project_coeff (ℓ : Module.Dual ℚ R) (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (project ℓ p).coeff d = ℓ (p.coeff d) := by
  classical
  rw [project,coeff_sum]
  simp only [coeff_monomial,Finset.sum_ite_eq']
  split
  · rfl
  · rw [notMem_support_iff.mp ‹_›,map_zero]

theorem polynomial_ext {p q : MvPolynomial σ R}
    (h : ∀ x : σ → R, aeval x p = aeval x q) : p = q := by
  apply MvPolynomial.ext
  intro d
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro ℓ
  have he : project ℓ p = project ℓ q := by
    apply MvPolynomial.funext
    intro x
    rw [project_eval,project_eval]
    exact congrArg ℓ (h (algebraMap ℚ R ∘ x))
  rw [map_sub,← project_coeff,← project_coeff,he,sub_self]

theorem computes_iff (P : Program R n m) (out : Fin k → Fin m)
    (f : Fin k → MvPolynomial (Fin n) R) :
    P.Computes out f ↔ ∀ (x : Fin n → R) i, P.run x (out i) = aeval x (f i) := by
  refine ⟨fun h x i => h.run_eq x i,fun h i => polynomial_ext fun x => ?_⟩
  rw [Program.run_algHom,show aeval x ∘ X = x by ext;simp]
  exact h x i

end CDComplexity.Endpoint

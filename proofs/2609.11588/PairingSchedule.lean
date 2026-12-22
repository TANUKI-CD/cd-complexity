module

public import specs.«2609.11588».PairingSchedule
public import proofs.«2609.11588».Basic
public import proofs.Arithmetic.Reduction
public import Mathlib.Data.Fintype.BigOperators

/-! Proofs of the weight formula and concrete weighted-pairing program
specified in `specs/2609.11588/PairingSchedule.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem pairing_weight_halves (μ : ℕ → R) : Statements.PairingWeightHalves μ := by
  intro n
  exact ⟨left_pair n _ _, right_pair n _ _⟩

theorem pairing_weight_formula (μ : ℕ → R) : Statements.PairingWeightFormula μ := by
  intro n
  induction n with
  | zero =>
    intro x y
    simp only [pairing, pairingWeights, one_mul]
    have h : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => True.intro⟩
    rw [h, Finset.sum_singleton]
  | succ n ih =>
    intro x y
    let f : (Fin (n + 1) → Bool) → R := fun i => pairingWeights μ (n + 1) i * (x i * y i)
    have hs := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f
    rw [← hs]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, f, pairingWeights, pair, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true,
      ite_true, ite_false, Pi.smul_apply, smul_eq_mul]
    simp only [pairing, ih, left, right, Finset.mul_sum]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring_nf

theorem quadratic_weight_formula (μ : ℕ → R) : Statements.QuadraticWeightFormula μ := by
  intro n x
  simpa only [quadratic, pow_two] using pairing_weight_formula μ n x x

theorem pairing_program_correct (μ : ℕ → R) : Statements.PairingProgramCorrect μ := by
  intro n
  rcases Arithmetic.Proofs.weighted_dot_program_correct (pairingWeights μ n) with
    ⟨hc, hs, ht, hm, hw⟩
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  refine ⟨?_, hs, ?_, ?_, ?_⟩
  · intro input
    funext o
    exact (congrFun (hc input) o).trans (pairing_weight_formula μ n _ _).symm
  · simpa only [pairingProgram, hcard] using ht
  · simpa only [pairingProgram, hcard] using hm
  · simpa only [pairingProgram, hcard] using hw

end MachineProofs.CayleyDickson.Proofs

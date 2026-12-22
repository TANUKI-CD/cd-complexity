module

public import specs.LoopAlgebras.UniformSchedules
public import proofs.LoopAlgebras.ScalarSchedule
public import proofs.LoopAlgebras.Coefficients
public import proofs.«2609.11588».PackedOneMultiplication
public import proofs.«2609.11588».PackedMultiplication
public import proofs.«2609.11588».PackedKernel
public import proofs.«2609.11588».CoefficientFormula
public import proofs.«2609.11588».Coefficients
public import proofs.«2609.11588».Bilinear
public import proofs.Arithmetic.Counts

/-! Proofs of the scalar-schedule statements specified in
`specs/LoopAlgebras/UniformSchedules.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem remark_product_arithmetic : Statements.RemarkProductArithmetic := by
  refine ⟨by norm_num, fun j hj => ?_, fun n hn => ?_, by norm_num, by norm_num⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h1 : 3 + k - 1 = k + 2 := by omega
    rw [h1]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : 3 + k - 1 = k + 2 := by omega
    rw [h1]
    push_cast
    ring

theorem remark_three_product_identity : Statements.RemarkThreeProductIdentity (R := R) := by
  intro a b c d
  ext <;> simp [loopCoefficientRoot, QuadraticAlgebra.omega] <;> ring

theorem remark_kernel_products : Statements.RemarkKernelProducts (R := R) := by
  intro S _ _ model data hβ j hj
  rw [CayleyDickson.Proofs.packed_kernel_program_variable_products model data j hj, hβ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : 2 + k - 2 = k := by omega
  have h2 : 2 + k - 1 = k + 1 := by omega
  rw [h1, h2]
  push_cast
  ring

theorem uniform_scalar_schedules : Statements.UniformScalarSchedules.{u} := by
  refine ⟨200, 352, ?_⟩
  intro R _ htwo n hn
  let model : CayleyDickson.CoefficientModel R (LoopCoefficientAlgebra R) := {
    dimension := 2
    dimension_pos := by decide
    generator := ![1, loopCoefficientRoot]
    represent := fun z => ![z.re, z.im]
    represent_correct := by
      intro z
      ext <;> simp [Fintype.linearCombination_apply, Fin.sum_univ_succ, Algebra.smul_def,
        loopCoefficientRoot, QuadraticAlgebra.omega]
  }
  let unit : CayleyDickson.CoefficientUnit model := { index := 0, generator_eq_one := rfl }
  obtain ⟨formula⟩ := CayleyDickson.Proofs.quadratic_coefficient_formula_exists model
    (Equiv.refl (Fin 2)) (-1) loopCoefficientRoot rfl rfl loop_coefficient_properties.1
  obtain ⟨half, ρinv, hh, hp⟩ := CayleyDickson.Proofs.choose_kernel_parameters
    (fun _ => (-1 : R)) (fun _ => (loopCoefficientRoot : LoopCoefficientAlgebra R)) htwo
    (fun _ _ => isUnit_neg_one) (fun _ _ => loop_coefficient_properties.1)
  obtain ⟨choices⟩ := CayleyDickson.Proofs.packed_kernel_choices_exist
  let kernel : CayleyDickson.PackedKernelData model := {
    choices := choices
    beta := 3
    beta_pos := by decide
    formula := formula
    parameter := fun _ => -1
    half := half
    root := fun _ => loopCoefficientRoot
    rootInv := ρinv
  }
  let data : CayleyDickson.PackedOneRootData model := {
    kernel := kernel
    unit := unit
    projectionZero := fun _ => loopCoefficientReal
    projectionOne := fun _ => loopCoefficientImaginary
  }
  let p := CayleyDickson.packedOneMultiplicationProgram model data n
  have hrec : 3 ≤ n → CayleyDickson.OneRootRecoveryAt model data n := fun _ =>
    ⟨fun r s => (loop_coefficient_properties.2.2 r s).1, fun r s => (loop_coefficient_properties.2.2 r s).2⟩
  have hc : p.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
      (fun i => input (false, i)) (fun i => input (true, i))) :=
    CayleyDickson.Proofs.packed_one_multiplication_program_correct model data hh hp n hrec
  have hsep : p.SeparatedProducts :=
    CayleyDickson.Proofs.packed_one_multiplication_program_separated model data n
  -- exact product count and cost bound
  have hcounts : (p.variableProducts : ℤ) = (9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10 ∧
      p.cost ≤ 200 * n * 2 ^ n := by
    have hparts := program_cost_parts p
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have hn1 : n = 1 := by omega
      subst hn1
      have h := CayleyDickson.Proofs.packed_multiplication_one_correct (fun _ => (-1 : R)) half
        choices hh
      have hpv : p.variableProducts = 4 := h.2.1
      have hpa : p.additions = 2 := h.2.2.1
      have hpf : p.fixedScalarProducts = 1 := h.2.2.2.1
      refine ⟨by rw [hpv]; norm_num, ?_⟩
      rw [hparts, hpv, hpa, hpf]
      norm_num
    · have hv := CayleyDickson.Proofs.packed_one_multiplication_program_variable_products model data n h2
      have hb := CayleyDickson.Proofs.packed_one_multiplication_evaluation_linear_bounds model data n h2
      have hq := CayleyDickson.Proofs.quadratic_one_call_product_budget n
      have hv' : (p.variableProducts : ℤ) = (9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10 := by
        rw [hv]; exact hq
      refine ⟨hv', ?_⟩
      have hkA : CayleyDickson.arithmeticKappaA model.dimension data.kernel.beta = 66 := by
        simp [CayleyDickson.arithmeticKappaA, model, data, kernel]
      have hkE : CayleyDickson.arithmeticKappaE model.dimension data.kernel.beta = 83 := by
        simp [CayleyDickson.arithmeticKappaE, model, data, kernel]
      rw [hkA] at hb
      rw [hkE] at hb
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
      have hpow : 2 ^ (2 + k) = 2 * 2 ^ (2 + k - 1) := by
        rw [show 2 + k - 1 = k + 1 by omega]; ring
      set P := 2 ^ (2 + k - 1) with hP
      have hPpos : 1 ≤ P := Nat.one_le_two_pow
      have hvle : p.variableProducts ≤ 9 * (2 + k) * P + 10 := by
        have : ((p.variableProducts : ℕ) : ℤ) ≤ 9 * ((2 + k : ℕ) : ℤ) * (P : ℤ) + 10 := by
          rw [hv']; push_cast; nlinarith
        exact_mod_cast this
      have e1 : 2 + k - 1 = 1 + k := by omega
      have ha' : p.additions ≤ (1 + k) * 66 * P + 6 * P := by
        have h := hb.1
        rw [e1, hpow] at h
        exact h.trans (by omega)
      have hf' : p.fixedScalarProducts ≤ (1 + k) * 83 * P + 2 * P := by
        have h := hb.2
        rw [e1, hpow] at h
        exact h.trans (by omega)
      rw [hparts, hpow]
      nlinarith [hvle, ha', hf', hPpos]
  have hstore : p.auxiliaryStorage ≤ 351 * 2 ^ n := by
    have h := CayleyDickson.Proofs.packed_one_multiplication_program_storage model data n
    have hconst : CayleyDickson.packedOneRootStorageConstant model data = 329 := by
      simp [CayleyDickson.packedOneRootStorageConstant, CayleyDickson.packedKernelStorageConstant,
        model, data, kernel]
    rw [hconst] at h
    simpa using h
  obtain ⟨f, hf⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (-1 : R)) n
  have hpf : p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    simpa only [hf] using hc
  have hsc : (scalarProgram p).Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
      (fun i => input (false, i)) (fun i => input (true, i))) := by
    simpa only [hf] using scalar_normalization_correct n p hsep f hpf
  obtain ⟨hsep', hzero⟩ := scalar_normalization_separated n p hsep
  have hnc := scalar_normalization_counts n p
  refine ⟨model, data, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    ⟨hsc, scalar_schedule_contract_correct n _ hzero hsep' hsc, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [model]
  · rw [hnc.2.1]; exact hcounts.1
  · rw [hnc.1]; exact hcounts.2
  · rw [hnc.2.2]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

end MachineProofs.LoopAlgebras.Proofs

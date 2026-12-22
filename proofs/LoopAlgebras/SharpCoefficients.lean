module

public import specs.LoopAlgebras.SharpCoefficients
public import proofs.LoopAlgebras.Coefficients
public import proofs.«2609.11588».SharpRank
public import proofs.«2609.11588».CoefficientFormula

/-! Proofs of the arbitrary-ring sharp coefficient data specified
in `specs/LoopAlgebras/SharpCoefficients.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem loop_sharp_coefficient_data : Statements.LoopSharpCoefficientData (R := R) := by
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
  have hformula := CayleyDickson.Proofs.quadratic_coefficient_formula_exists model (Equiv.refl (Fin 2))
    (-1) loopCoefficientRoot rfl rfl loop_coefficient_properties.1
  exact ⟨model, rfl, ⟨unit⟩, hformula⟩

theorem standard_cd_sharp_rank : Statements.StandardCDSharpRank (R := R) := by
  intro htwo n hn
  obtain ⟨model, _hdim, ⟨unit⟩, ⟨formula⟩⟩ := loop_sharp_coefficient_data (R := R)
  have h := CayleyDickson.Proofs.sharp_one_bilinear_source_bound model unit 3 (by decide) formula
    (fun _ => (-1 : R)) (fun _ => loopCoefficientRoot) loopCoefficientReal loopCoefficientImaginary htwo
    (fun _ _ => isUnit_neg_one) (fun _ _ => loop_coefficient_properties.1) n hn
    (fun _ => ⟨fun r s => (loop_coefficient_properties.2.2 r s).1, fun r s => (loop_coefficient_properties.2.2 r s).2⟩)
  rw [CayleyDickson.Proofs.quadratic_one_call_product_budget n] at h
  exact h

end MachineProofs.LoopAlgebras.Proofs

module

public import specs.«2609.11588».CoordinatePrograms
public import proofs.«2609.11588».FiniteModel
public import proofs.Arithmetic.Matrices

/-! Proofs of the concrete base-ring coefficient programs specified
in `specs/2609.11588/CoordinatePrograms.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem coefficient_fixed_program_correct : Statements.CoefficientFixedProgramCorrect (R := R) (S := S) := by
  intro model c
  have h := Arithmetic.Proofs.matrix_program_correct (fun h i => model.represent (c * model.generator i) h)
  have hv : (coefficientFixedProgram model c).Computes (coefficientFixedMultiply model c) := by
    intro a
    funext i
    simpa only [coefficientFixedProgram, coefficientFixedMultiply, coefficientLinearCombination, mul_comm] using congrFun (h.1 a) i
  refine ⟨hv, ?_, ?_, h.2.2.1, ?_⟩
  · intro a
    rw [hv a]
    exact decode_fixed_multiply model c a
  · simpa [coefficientFixedProgram, pow_two, Nat.mul_assoc] using h.2.1
  · simpa [coefficientFixedProgram, pow_two, two_mul, Nat.add_assoc] using h.2.2.2

theorem coefficient_projection_program_correct : Statements.CoefficientProjectionProgramCorrect (R := R) (S := S) := by
  intro model π
  have h := Arithmetic.Proofs.matrix_program_correct (fun _ : Unit => fun i => π (model.generator i))
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · intro a
    funext o
    have hv : (coefficientProjectionProgram model π).run a o = coefficientProjection model π a := by
      simpa only [coefficientProjectionProgram, coefficientProjection, mul_comm] using congrFun (h.1 a) o
    exact hv.trans (projection_decode model π a)
  · simpa [coefficientProjectionProgram] using h.2.1
  · simpa [coefficientProjectionProgram, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.2.2.2

theorem coefficient_inclusion_program_correct : Statements.CoefficientInclusionProgramCorrect (R := R) (S := S) := by
  intro model
  have h := Arithmetic.Proofs.matrix_program_correct (fun i : Fin model.dimension => fun _ : Unit => model.represent 1 i)
  have hv : (coefficientInclusionProgram model).Computes (fun input => coefficientInclude model (input ())) := by
    intro input
    funext i
    simpa [coefficientInclusionProgram, coefficientInclude, mul_comm] using congrFun (h.1 input) i
  refine ⟨hv, ?_, ?_, h.2.2.1, ?_⟩
  · intro input
    rw [hv input]
    exact decode_include model (input ())
  · simpa [coefficientInclusionProgram] using h.2.1
  · simpa [coefficientInclusionProgram, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.2.2.2

end MachineProofs.CayleyDickson.Proofs

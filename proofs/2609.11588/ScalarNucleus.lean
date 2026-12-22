module

public import specs.«2609.11588».ScalarNucleus
public import proofs.«2609.11588».Basic

/-! Proofs of the source scalar associating identities in
`specs/2609.11588/ScalarNucleus.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem scalar_left_nucleus : Statements.ScalarLeftNucleus (R := R) := by
  intro μ n r x y
  rw [(scalar_multiplication μ n).1, (scalar_multiplication μ n).1, smul_multiply]

theorem scalar_middle_nucleus : Statements.ScalarMiddleNucleus (R := R) := by
  intro μ n r x y
  rw [(scalar_multiplication μ n).2, (scalar_multiplication μ n).1, smul_multiply, multiply_smul]

theorem scalar_right_nucleus : Statements.ScalarRightNucleus (R := R) := by
  intro μ n r x y
  rw [(scalar_multiplication μ n).2, (scalar_multiplication μ n).2, multiply_smul]

end MachineProofs.CayleyDickson.Proofs

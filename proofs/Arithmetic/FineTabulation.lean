module

public import specs.Arithmetic.FineTabulation

/-! Proof of the fine elementary-array counters specified in
`specs/Arithmetic/FineTabulation.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w

theorem fine_tabulate_program_counts {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} [Fintype ο] :
    Statements.FineTabulateProgramCounts (R := R) (ι := ι) (ο := ο) := by
  intro count constants rows
  constructor <;> simp only [Program.fineFixedScalarProducts, Program.fineCost, tabulateProgram,
    Schedule.fineFixedScalarProducts, Schedule.fineCost, tabulateSchedule, List.map_map,
    Finset.sum_map_toList] <;> rfl

end MachineProofs.Arithmetic.Proofs

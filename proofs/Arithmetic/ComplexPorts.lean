module

public import specs.Arithmetic.ComplexPorts
public import proofs.Arithmetic.BilinearOperations

/-! Proofs of actual real-port complex bilinear extraction
specified in `specs/Arithmetic/ComplexPorts.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w
variable {ι : Type v} {ο : Type w}

theorem complex_coordinate_join_value : Statements.ComplexCoordinateJoinValue (ι := ι) := by
  intro data i
  apply Complex.ext <;> simp [complexCoordinateJoin]

theorem complex_coordinate_inverse : Statements.ComplexCoordinateInverse (ι := ι) := by
  constructor
  · intro z
    funext i
    rw [complex_coordinate_join_value]
    apply Complex.ext <;> rfl
  · intro data
    funext ⟨i, part⟩
    cases part <;> simp [complexCoordinateParts, complex_coordinate_join_value]

theorem complex_real_bilinear_value : Statements.ComplexRealBilinearValue (ι := ι) (ο := ο) := by
  intro f x y
  rfl

theorem complex_program_bilinear_rank [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.ComplexProgramBilinearRank (ι := ι) (ο := ο) := by
  intro p f hsep hc
  have hr := separated_program_bilinear_rank p (complexRealBilinear f) hsep hc
  have h := bilinear_rank_linear_composition (fun x y => complexRealBilinear f x y) p.variableProducts hr
    complexCoordinateParts complexCoordinateParts complexCoordinateJoin
  have he : (fun x y : ι → ℂ => complexCoordinateJoin
      (complexRealBilinear f (complexCoordinateParts x) (complexCoordinateParts y))) = fun x y => f x y := by
    funext x y
    rw [complex_real_bilinear_value, complex_coordinate_inverse.1, complex_coordinate_inverse.1,
      complex_coordinate_inverse.1]
  rw [he] at h
  exact h

end MachineProofs.Arithmetic.Proofs

module

public import specs.LoopAlgebras.NormalSection
public import proofs.LoopAlgebras.NormalAveraging

/-! Multiplication and centrality proofs for de Barros's averaging
section, as specified in `NormalSection.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u v w
variable {R : Type w} [CommRing R]
variable {L : Type u} {Q : Type v} [MulOneClass L] [MulOneClass Q]

theorem normal_average_basis_left : Statements.NormalAverageBasisLeft (R := R) (L := L) (Q := Q) := by
  intro c D a t r
  have hsingle : MonoidAlgebra.single a r = r • MonoidAlgebra.single a (1 : R) := by simp
  rw [hsingle, smul_mul_assoc, normalAverage, mul_smul_comm, normal_fiber_sum_left]
  rfl

theorem normal_average_basis_right : Statements.NormalAverageBasisRight (R := R) (L := L) (Q := Q) := by
  intro c D a t r
  have hsingle : MonoidAlgebra.single a r = r • MonoidAlgebra.single a (1 : R) := by simp
  rw [hsingle, mul_smul_comm, normalAverage, smul_mul_assoc, normal_fiber_sum_right]
  rfl

theorem normal_basis_section_left : Statements.NormalBasisSectionLeft (R := R) (L := L) (Q := Q) := by
  intro c D a r y
  obtain ⟨f, rfl⟩ := MonoidAlgebra.coeffEquiv.symm.surjective y
  change MonoidAlgebra.single a r * normalQuotientSection R c D (MonoidAlgebra.ofCoeff f) =
    normalQuotientSection R c D (MonoidAlgebra.single (D.quotient a) r * MonoidAlgebra.ofCoeff f)
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [MonoidAlgebra.ofCoeff_add, map_add, mul_add, hf, hg]
  | single t s =>
    change MonoidAlgebra.single a r * normalQuotientSection R c D (MonoidAlgebra.single t s) =
      normalQuotientSection R c D (MonoidAlgebra.single (D.quotient a) r * MonoidAlgebra.single t s)
    rw [normal_quotient_section_single, mul_smul_comm, normal_average_basis_left,
      MonoidAlgebra.single_mul_single, normal_quotient_section_single, smul_smul, mul_comm s r]

theorem normal_basis_section_right : Statements.NormalBasisSectionRight (R := R) (L := L) (Q := Q) := by
  intro c D a r y
  obtain ⟨f, rfl⟩ := MonoidAlgebra.coeffEquiv.symm.surjective y
  change normalQuotientSection R c D (MonoidAlgebra.ofCoeff f) * MonoidAlgebra.single a r =
    normalQuotientSection R c D (MonoidAlgebra.ofCoeff f * MonoidAlgebra.single (D.quotient a) r)
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [MonoidAlgebra.ofCoeff_add, map_add, add_mul, hf, hg]
  | single t s =>
    change normalQuotientSection R c D (MonoidAlgebra.single t s) * MonoidAlgebra.single a r =
      normalQuotientSection R c D (MonoidAlgebra.single t s * MonoidAlgebra.single (D.quotient a) r)
    rw [normal_quotient_section_single, smul_mul_assoc, normal_average_basis_right,
      MonoidAlgebra.single_mul_single, normal_quotient_section_single, smul_smul]

theorem normal_section_left : Statements.NormalSectionLeft (R := R) (L := L) (Q := Q) := by
  intro c D x y
  obtain ⟨f, rfl⟩ := MonoidAlgebra.coeffEquiv.symm.surjective x
  change MonoidAlgebra.ofCoeff f * normalQuotientSection R c D y =
    normalQuotientSection R c D (normalQuotientAlgebraMap R D (MonoidAlgebra.ofCoeff f) * y)
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [MonoidAlgebra.ofCoeff_add, map_add, add_mul, hf, hg]
  | single a r =>
    change MonoidAlgebra.single a r * normalQuotientSection R c D y =
      normalQuotientSection R c D (normalQuotientAlgebraMap R D (MonoidAlgebra.single a r) * y)
    rw [normal_quotient_algebra_map_single]
    exact normal_basis_section_left c D a r y

theorem normal_section_right : Statements.NormalSectionRight (R := R) (L := L) (Q := Q) := by
  intro c D x y
  obtain ⟨f, rfl⟩ := MonoidAlgebra.coeffEquiv.symm.surjective x
  change normalQuotientSection R c D y * MonoidAlgebra.ofCoeff f =
    normalQuotientSection R c D (y * normalQuotientAlgebraMap R D (MonoidAlgebra.ofCoeff f))
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [MonoidAlgebra.ofCoeff_add, map_add, mul_add, hf, hg]
  | single a r =>
    change normalQuotientSection R c D y * MonoidAlgebra.single a r =
      normalQuotientSection R c D (y * normalQuotientAlgebraMap R D (MonoidAlgebra.single a r))
    rw [normal_quotient_algebra_map_single]
    exact normal_basis_section_right c D a r y

theorem normal_section_multiply : Statements.NormalSectionMultiply (R := R) (L := L) (Q := Q) := by
  intro c D hcard x y
  rw [normal_section_left, normal_quotient_section_right_inverse c D hcard]

theorem normal_section_one : Statements.NormalSectionOne (R := R) (L := L) (Q := Q) := by
  intro c D
  change normalQuotientSection R c D (MonoidAlgebra.single 1 1) = _
  rw [normal_quotient_section_single, one_smul]
  rfl

theorem normal_averaging_element_projection : Statements.NormalAveragingElementProjection (R := R) (L := L) (Q := Q) := by
  intro c D x
  rw [← normal_section_one c D]
  constructor
  · rw [normal_section_left, mul_one]
  · rw [normal_section_right, one_mul]

theorem normal_averaging_central_idempotent : Statements.NormalAveragingCentralIdempotent (R := R) (L := L) (Q := Q) := by
  intro c D hcard
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← normal_section_one c D, ← normal_section_multiply c D hcard, one_mul]
  · intro x
    rw [(normal_averaging_element_projection c D x).1, (normal_averaging_element_projection c D x).2]
  · intro x y
    rw [(normal_averaging_element_projection c D x).2, normal_section_right,
      (normal_averaging_element_projection c D (x * y)).2, normal_quotient_algebra_map_multiply]
  · intro x y
    rw [(normal_averaging_element_projection c D x).1, normal_section_right,
      (normal_averaging_element_projection c D y).2, normal_section_left]
  · intro x y
    rw [(normal_averaging_element_projection c D (x * y)).1, normal_quotient_algebra_map_multiply,
      (normal_averaging_element_projection c D y).1, normal_section_left]

end MachineProofs.LoopAlgebras.Proofs

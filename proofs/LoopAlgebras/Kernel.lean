module

public import specs.LoopAlgebras.Kernel
public import proofs.LoopAlgebras.Decomposition
public import proofs.LoopAlgebras.Basic

/-! Proofs of the quotient ideal and its source difference basis
specified in `specs/LoopAlgebras/Kernel.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem kernel_coordinate_maps : Statements.KernelCoordinateMaps (R := R) := by
  intro n x
  exact ⟨rfl, rfl⟩

theorem quotient_kernel_membership : Statements.QuotientKernelMembership (R := R) := by
  intro n x
  change quotientLinear R n x = 0 ↔ quotientCoordinates x = 0
  rfl

theorem kernel_lift_join : Statements.KernelLiftJoin (R := R) := by
  intro half n z
  funext a
  rcases a with ⟨side, p⟩
  cases side <;> simp [kernelLift, joinCoordinates]

theorem kernel_lift_quotient : Statements.KernelLiftQuotient (R := R) := by
  intro half n z
  funext p
  simp [quotientCoordinates, kernelLift]

theorem kernel_lift_inverse : Statements.KernelLiftInverse (R := R) := by
  intro half hh n
  constructor
  · intro x hx
    have hq := (quotient_kernel_membership n x).mp hx
    rw [kernel_lift_join, ← hq]
    exact (decomposition_inverse half hh n).1 x
  · intro z
    rw [kernel_lift_join]
    exact ((decomposition_inverse half hh n).2 0 z).2

theorem kernel_evaluation_equivalence : Statements.KernelEvaluationEquivalence (R := R) := by
  intro half hh n
  let f : quotientKernel R n →ₗ[R] CayleyDickson.Coordinates R n :=
    (evaluationLinear R n).comp (quotientKernel R n).subtype
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      change evaluationCoordinates x.val = evaluationCoordinates y.val at h
      calc
        x.val = kernelLift half n (evaluationCoordinates x.val) := ((kernel_lift_inverse half hh n).1 x.val x.property).symm
        _ = kernelLift half n (evaluationCoordinates y.val) := congrArg (kernelLift half n) h
        _ = y.val := (kernel_lift_inverse half hh n).1 y.val y.property
    · intro z
      refine ⟨⟨kernelLift half n z, (quotient_kernel_membership n _).mpr (kernel_lift_quotient half n z)⟩, ?_⟩
      exact (kernel_lift_inverse half hh n).2 z
  let e := LinearEquiv.ofBijective f hf
  refine ⟨e, fun _ => rfl, ?_⟩
  intro z
  have he : evaluationCoordinates (e.symm z).val = z := e.apply_symm_apply z
  have hi := (kernel_lift_inverse half hh n).1 (e.symm z).val (e.symm z).property
  rw [he] at hi
  exact hi.symm

theorem kernel_lift_basis_vector : Statements.KernelLiftBasisVector (R := R) := by
  intro half n p
  funext a
  rcases a with ⟨side, i⟩
  cases side <;> by_cases hi : i = p <;>
    simp [kernelLift, differenceVector, coefficient_basis_apply, hi]

theorem difference_vector_quotient : Statements.DifferenceVectorQuotient (R := R) := by
  intro half n p
  rw [← kernel_lift_basis_vector]
  exact kernel_lift_quotient half n _

theorem difference_vector_evaluation : Statements.DifferenceVectorEvaluation (R := R) := by
  intro half hh n p
  rw [← kernel_lift_basis_vector]
  exact (kernel_lift_inverse half hh n).2 _

theorem quotient_kernel_basis : Statements.QuotientKernelBasis (R := R) := by
  intro half hh n
  obtain ⟨e, _he, hi⟩ := kernel_evaluation_equivalence half hh n
  let b := (Pi.basisFun R (Index n)).map e.symm
  refine ⟨b, ?_⟩
  intro p
  change (e.symm (Pi.basisFun R (Index n) p)).val = _
  rw [hi]
  have hb : Pi.basisFun R (Index n) p = coefficientBasis R n p := by
    funext i
    simp [Pi.basisFun_apply, coefficient_basis_apply, Pi.single_apply, eq_comm]
  rw [hb, kernel_lift_basis_vector]

theorem kernel_coordinates_ext : Statements.KernelCoordinatesExt (R := R) := by
  intro half hh n x y hq he
  calc
    x = joinCoordinates half (quotientCoordinates x) (evaluationCoordinates x) := ((decomposition_inverse half hh n).1 x).symm
    _ = joinCoordinates half (quotientCoordinates y) (evaluationCoordinates y) := by rw [hq, he]
    _ = y := (decomposition_inverse half hh n).1 y

theorem quotient_kernel_ideal : Statements.QuotientKernelIdeal (R := R) := by
  intro n x y hx
  have hq := (quotient_kernel_membership n x).mp hx
  constructor
  · rw [quotient_kernel_membership, (decomposition_multiplicative n x y).1, hq]
    funext k
    simp [xorProduct]
  · rw [quotient_kernel_membership, (decomposition_multiplicative n y x).1, hq]
    funext k
    simp [xorProduct]

theorem difference_vector_product : Statements.DifferenceVectorProduct (R := R) := by
  intro half hh n p q
  apply kernel_coordinates_ext half hh n
  · rw [(decomposition_multiplicative n _ _).1,
      ((decomposition_linear n).2 (signCoefficient R (twist n p q)) (differenceVector half n (xorIndex p q))).1,
      difference_vector_quotient, difference_vector_quotient, difference_vector_quotient]
    funext k
    simp [xorProduct]
  · rw [(decomposition_multiplicative n _ _).2,
      ((decomposition_linear n).2 (signCoefficient R (twist n p q)) (differenceVector half n (xorIndex p q))).2,
      difference_vector_evaluation half hh, difference_vector_evaluation half hh, difference_vector_evaluation half hh,
      coefficient_basis_product]

theorem kernel_algebra_identification : Statements.KernelAlgebraIdentification (R := R) := by
  intro half hh n
  obtain ⟨e, he, _hi⟩ := kernel_evaluation_equivalence half hh n
  refine ⟨e, he, ?_⟩
  intro x y
  let z : quotientKernel R n := ⟨loopProduct n x.val y.val, (quotient_kernel_ideal n x.val y.val x.property).1⟩
  refine ⟨z, rfl, ?_⟩
  rw [he, he, he]
  exact (decomposition_multiplicative n x.val y.val).2

end MachineProofs.LoopAlgebras.Proofs

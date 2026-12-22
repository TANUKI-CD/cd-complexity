module

public import specs.LoopAlgebras.Structure
public import proofs.LoopAlgebras.Kernel
public import proofs.LoopAlgebras.SignedLoop
public import proofs.LoopAlgebras.Hadamard

/-! Proofs of the explicit source decomposition equivalences
specified in `specs/LoopAlgebras/Structure.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem kernel_projection_properties : Statements.KernelProjectionProperties (R := R) := by
  intro half hh n x
  have he : evaluationCoordinates (kernelProjection half n x) = evaluationCoordinates x :=
    (kernel_lift_inverse half hh n).2 _
  refine ⟨kernel_lift_quotient half n _, he, ?_⟩
  change kernelLift half n (evaluationCoordinates (kernelProjection half n x)) = kernelLift half n (evaluationCoordinates x)
  rw [he]

theorem kernel_projection_multiplicative : Statements.KernelProjectionMultiplicative (R := R) := by
  intro half hh n x y
  have hx := kernel_projection_properties half hh n x
  have hy := kernel_projection_properties half hh n y
  apply kernel_coordinates_ext half hh n
  · rw [(kernel_projection_properties half hh n (loopProduct n x y)).1,
      (decomposition_multiplicative n (kernelProjection half n x) (kernelProjection half n y)).1, hx.1, hy.1]
    funext k
    simp [xorProduct]
  · rw [(kernel_projection_properties half hh n (loopProduct n x y)).2.1,
      (decomposition_multiplicative n x y).2,
      (decomposition_multiplicative n (kernelProjection half n x) (kernelProjection half n y)).2, hx.2.1, hy.2.1]

theorem loop_decomposition_equivalence : Statements.LoopDecompositionEquivalence (R := R) := by
  intro half hh n
  let f := decompositionLinear (R := R) n
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply kernel_coordinates_ext half hh n x y
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro z
      refine ⟨joinCoordinates half z.1 z.2, ?_⟩
      exact Prod.ext ((decomposition_inverse half hh n).2 z.1 z.2).1
        ((decomposition_inverse half hh n).2 z.1 z.2).2
  let e := LinearEquiv.ofBijective f hf
  refine ⟨e, fun _ => rfl, ?_, ?_⟩
  · intro z
    have hq : quotientCoordinates (e.symm z) = z.1 := congrArg Prod.fst (e.apply_symm_apply z)
    have he : evaluationCoordinates (e.symm z) = z.2 := congrArg Prod.snd (e.apply_symm_apply z)
    have h := (decomposition_inverse half hh n).1 (e.symm z)
    rw [hq, he] at h
    exact h.symm
  · intro x y
    exact Prod.ext (decomposition_multiplicative n x y).1 (decomposition_multiplicative n x y).2

theorem quotient_kernel_decomposition : Statements.QuotientKernelDecomposition (R := R) := by
  intro half hh n
  obtain ⟨d, hd, _hi, _hm⟩ := loop_decomposition_equivalence half hh n
  obtain ⟨k, _hk, hki⟩ := kernel_evaluation_equivalence half hh n
  let e := d.trans (LinearEquiv.prodCongr (LinearEquiv.refl R (CayleyDickson.Coordinates R n)) k.symm)
  have he (x : LoopCoordinates R n) : (e x).1 = quotientCoordinates x ∧ ((e x).2).val = kernelProjection half n x := by
    change (d x).1 = quotientCoordinates x ∧ (k.symm (d x).2).val = kernelProjection half n x
    rw [hd x, hki]
    exact ⟨rfl, rfl⟩
  refine ⟨e, he, ?_⟩
  intro x y
  constructor
  · rw [(he (loopProduct n x y)).1, (he x).1, (he y).1]
    exact (decomposition_multiplicative n x y).1
  · rw [(he (loopProduct n x y)).2, (he x).2, (he y).2]
    exact kernel_projection_multiplicative half hh n x y

theorem hadamard_linear_equivalence : Statements.HadamardLinearEquivalence (R := R) := by
  intro half hh n
  let f : CayleyDickson.Coordinates R n →ₗ[R] CayleyDickson.Coordinates R n := {
    toFun := hadamard n
    map_add' := hadamard_add n
    map_smul' := fun r x => hadamard_smul n r x
  }
  let inv := fun z : CayleyDickson.Coordinates R n => (half ^ n) • hadamard n z
  have hs : half ^ n * (2 : R) ^ n = 1 := by rw [← mul_pow, hh, one_pow]
  have hl : Function.LeftInverse inv f := by
    intro x
    change (half ^ n) • hadamard n (hadamard n x) = x
    rw [hadamard_square, smul_smul, hs, one_smul]
  have hr : Function.RightInverse inv f := by
    intro z
    change hadamard n ((half ^ n) • hadamard n z) = z
    rw [hadamard_smul, hadamard_square, smul_smul, hs, one_smul]
  let e : CayleyDickson.Coordinates R n ≃ₗ[R] CayleyDickson.Coordinates R n :=
    { f with invFun := inv, left_inv := hl, right_inv := hr }
  exact ⟨e, fun _ => rfl, fun _ => rfl, hadamard_convolution n⟩

theorem loop_diagonalized_equivalence : Statements.LoopDiagonalizedEquivalence (R := R) := by
  intro half hh n
  obtain ⟨d, hd, hdi, hdm⟩ := loop_decomposition_equivalence half hh n
  obtain ⟨h, hhmap, hhi, hhm⟩ := hadamard_linear_equivalence half hh n
  let e := d.trans (LinearEquiv.prodCongr h (LinearEquiv.refl R (CayleyDickson.Coordinates R n)))
  have he (x : LoopCoordinates R n) : e x = (hadamard n (quotientCoordinates x), evaluationCoordinates x) := by
    change (h (d x).1, (d x).2) = _
    rw [hd x, hhmap]
  have hei (z : CayleyDickson.Coordinates R n × CayleyDickson.Coordinates R n) :
      e.symm z = joinCoordinates half ((half ^ n) • hadamard n z.1) z.2 := by
    change d.symm (h.symm z.1, z.2) = _
    rw [hhi, hdi]
  refine ⟨e, he, hei, ?_⟩
  intro x y
  apply Prod.ext
  · change h (d (loopProduct n x y)).1 = coordinateProduct n (h (d x).1) (h (d y).1)
    rw [hdm]
    exact hhm (d x).1 (d y).1
  · change (d (loopProduct n x y)).2 = CayleyDickson.multiply (fun _ => (-1 : R)) n (d x).2 (d y).2
    exact congrArg Prod.snd (hdm x y)

end MachineProofs.LoopAlgebras.Proofs

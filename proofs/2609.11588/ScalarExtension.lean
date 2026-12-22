module

public import specs.«2609.11588».ScalarExtension
public import proofs.«2609.11588».CoordinateModules
public import proofs.«2609.11588».Coefficients

/-! Proofs identifying the source's actual scalar-extension
tensor products with the standard coordinates of its algorithms. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem scalar_extension_pure_tensors : Statements.ScalarExtensionPureTensors (R := R) (S := S) := by
  intro n a s
  funext i
  change a i • s = s * algebraMap R S (a i)
  rw [Algebra.smul_def, mul_comm]

theorem scalar_extension_inverse_basis : Statements.ScalarExtensionInverseBasis (R := R) (S := S) := by
  classical
  intro n x
  apply (scalarExtensionCoordinates R S n).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  ext i
  simp [scalar_extension_pure_tensors, coordinate_module_basis_apply, mapCoefficients,
    Pi.smul_apply, smul_eq_mul]

theorem scalar_extension_inclusion : Statements.ScalarExtensionInclusion (R := R) (S := S) := by
  intro n a
  rw [scalar_extension_pure_tensors, one_smul]

theorem scalar_extension_right_scalars : Statements.ScalarExtensionRightScalars (R := R) (S := S) := by
  intro n s z
  induction z using TensorProduct.inductionOn with
  | tmul a t =>
    change scalarExtensionCoordinates R S n (TensorProduct.tmul R a (s * t)) =
      s • scalarExtensionCoordinates R S n (TensorProduct.tmul R a t)
    rw [scalar_extension_pure_tensors, scalar_extension_pure_tensors, smul_smul]
  | add z w hz hw =>
    rw [_root_.map_add, _root_.map_add, hz, hw, _root_.map_add, smul_add]

theorem scalar_extension_recovery : Statements.ScalarExtensionRecovery (R := R) (S := S) := by
  intro π n a s
  rw [scalar_extension_pure_tensors]
  funext i
  change π (s * algebraMap R S (a i)) = π s * a i
  rw [mul_comm s]
  rw [← Algebra.smul_def (a i) s, π.map_smul, smul_eq_mul, mul_comm]

theorem scalar_extension_bilinear : Statements.ScalarExtensionBilinear (R := R) (S := S) := by
  intro n f g hfg
  let P := TensorProduct.map₂ f (LinearMap.mul R S)
  have hP (a b : Coordinates R n) (s t : S) :
      P (TensorProduct.tmul R a s) (TensorProduct.tmul R b t) =
        TensorProduct.tmul R (f a b) (s * t) := rfl
  have hcoord : ∀ x y, scalarExtensionCoordinates R S n (P x y) =
      g (scalarExtensionCoordinates R S n x) (scalarExtensionCoordinates R S n y) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a s =>
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul b t =>
        rw [hP, scalar_extension_pure_tensors, scalar_extension_pure_tensors,
          scalar_extension_pure_tensors, hfg, g.map_smul, LinearMap.smul_apply,
          (g _).map_smul, smul_smul]
      | add y z hy hz =>
        rw [(P _).map_add, _root_.map_add, hy, hz, _root_.map_add, (g _).map_add]
    | add x z hx hz =>
      intro y
      rw [P.map_add, LinearMap.add_apply, _root_.map_add, hx, hz, _root_.map_add,
        g.map_add, LinearMap.add_apply]
  refine ⟨P, ⟨hP, hcoord, ?_⟩, ?_⟩
  · intro s x y
    constructor
    · apply (scalarExtensionCoordinates R S n).injective
      rw [hcoord, scalar_extension_right_scalars, scalar_extension_right_scalars,
        g.map_smul, LinearMap.smul_apply, hcoord]
    · apply (scalarExtensionCoordinates R S n).injective
      rw [hcoord, scalar_extension_right_scalars, scalar_extension_right_scalars,
        (g _).map_smul, hcoord]
  · intro Q hQ
    apply TensorProduct.ext'
    intro a s
    apply TensorProduct.ext'
    intro b t
    exact (hQ.1 a b s t).trans (hP a b s t).symm

theorem scalar_extension_multiplication : Statements.ScalarExtensionMultiplication (R := R) (S := S) := by
  intro μ n
  let f := LinearMap.mk₂ R (multiply μ n) (add_multiply μ n) (smul_multiply μ n)
    (multiply_add μ n) (multiply_smul μ n)
  let ν := fun k => algebraMap R S (μ k)
  let g := LinearMap.mk₂ S (multiply ν n) (add_multiply ν n) (smul_multiply ν n)
    (multiply_add ν n) (multiply_smul ν n)
  exact scalar_extension_bilinear n f g (map_multiply (algebraMap R S) μ n)

theorem scalar_extension_conjugation : Statements.ScalarExtensionConjugation (R := R) (S := S) := by
  intro n
  let c : Coordinates R n →ₗ[R] Coordinates R n := {
    toFun := conjugate n
    map_add' := conjugate_add n
    map_smul' := conjugate_smul n }
  let C := TensorProduct.map c (LinearMap.id : S →ₗ[R] S)
  have hC (a : Coordinates R n) (s : S) :
      C (TensorProduct.tmul R a s) = TensorProduct.tmul R (conjugate n a) s := rfl
  refine ⟨C, ⟨hC, ?_⟩, ?_⟩
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
      rw [hC, scalar_extension_pure_tensors, scalar_extension_pure_tensors,
        conjugate_smul, map_conjugate]
    | add z w hz hw =>
      rw [C.map_add, _root_.map_add, hz, hw, _root_.map_add, conjugate_add]
  · intro D hD
    apply TensorProduct.ext'
    intro a s
    exact (hD.1 a s).trans (hC a s).symm

theorem scalar_extension_alternating : Statements.ScalarExtensionAlternating (R := R) (S := S) := by
  intro μ half n
  obtain ⟨hf1, hf2, hf3, hf4⟩ := alternating_bilinear μ half n
  let f := LinearMap.mk₂ R (alternating μ half n) hf1 hf3 hf2 hf4
  let ν := fun k => algebraMap R S (μ k)
  obtain ⟨hg1, hg2, hg3, hg4⟩ := alternating_bilinear ν (algebraMap R S half) n
  let g := LinearMap.mk₂ S (alternating ν (algebraMap R S half) n) hg1 hg3 hg2 hg4
  exact scalar_extension_bilinear n f g (map_alternating (algebraMap R S) μ half n)

theorem scalar_extension_pairing : Statements.ScalarExtensionPairing (R := R) (S := S) := by
  intro μ n
  let f := LinearMap.mk₂ R (pairing μ n) (pairing_additive μ n).1
    (fun r a b => by simpa only [smul_eq_mul] using (pairing_homogeneous μ n).1 r a b)
    (pairing_additive μ n).2
    (fun r a b => by simpa only [smul_eq_mul] using (pairing_homogeneous μ n).2 r a b)
  let B := (TensorProduct.map₂ f (LinearMap.mul R S)).compr₂ₛₗ
    (TensorProduct.lid R S).toLinearMap
  let ν := fun k => algebraMap R S (μ k)
  have hB (a b : Coordinates R n) (s t : S) :
      B (TensorProduct.tmul R a s) (TensorProduct.tmul R b t) =
        algebraMap R S (pairing μ n a b) * (s * t) := by
    change pairing μ n a b • (s * t) = _
    exact Algebra.smul_def _ _
  have hcoord : ∀ x y, B x y = pairing ν n
      (scalarExtensionCoordinates R S n x) (scalarExtensionCoordinates R S n y) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a s =>
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul b t =>
        rw [hB, scalar_extension_pure_tensors, scalar_extension_pure_tensors,
          (pairing_homogeneous ν n).1, (pairing_homogeneous ν n).2,
          ← map_pairing (algebraMap R S) μ n]
        ring
      | add y z hy hz =>
        rw [(B _).map_add, hy, hz, _root_.map_add, (pairing_additive ν n).2]
    | add x z hx hz =>
      intro y
      rw [B.map_add, LinearMap.add_apply, hx, hz, _root_.map_add, (pairing_additive ν n).1]
  refine ⟨B, ⟨hB, hcoord, ?_⟩, ?_⟩
  · intro s x y
    constructor
    · rw [hcoord, scalar_extension_right_scalars, (pairing_homogeneous ν n).1, hcoord]
    · rw [hcoord, scalar_extension_right_scalars, (pairing_homogeneous ν n).2, hcoord]
  · intro C hC
    apply TensorProduct.ext'
    intro a s
    apply TensorProduct.ext'
    intro b t
    exact (hC.1 a b s t).trans (hB a b s t).symm

theorem imaginary_scalar_extension_equivalence : Statements.ImaginaryScalarExtensionEquivalence (R := R) (S := S) := by
  classical
  intro n
  obtain ⟨BR, hreadR, _⟩ := imaginary_coordinates_equiv (R := R) n
  obtain ⟨BS, _, hinsertS⟩ := imaginary_coordinates_equiv (R := S) n
  let P : TensorProduct R (NonunitIndex n → R) S ≃ₗ[R] (NonunitIndex n → S) :=
    (TensorProduct.comm R (NonunitIndex n → R) S).trans
      ((TensorProduct.piScalarRight R S S (NonunitIndex n)).restrictScalars R)
  let e := (TensorProduct.congr BR (LinearEquiv.refl R S)).trans
    (P.trans (BS.symm.restrictScalars R))
  have hP (a : NonunitIndex n → R) (s : S) : P (TensorProduct.tmul R a s) =
      s • (fun i => algebraMap R S (a i)) := by
    ext i
    change a i • s = s * algebraMap R S (a i)
    rw [Algebra.smul_def, mul_comm]
  have hBR (a : imaginaryCoordinateSubmodule R n) : BR a = readImaginaryCoordinates n a := by
    change BR.toLinearMap a = _
    rw [hreadR]
  have hBS (a : NonunitIndex n → S) : (BS.symm a).val = insertNonunit n a := by
    change (BS.symm.toLinearMap a).val = _
    rw [hinsertS]
    rfl
  have he (a : imaginaryCoordinateSubmodule R n) (s : S) :
      (e (TensorProduct.tmul R a s)).val = s • mapCoefficients (algebraMap R S) n a.val := by
    change (BS.symm (P (TensorProduct.tmul R (BR a) s))).val = _
    rw [hP, hBS, hBR]
    have ha0 := a.property
    change a.val (fun _ => false) = 0 at ha0
    ext i
    by_cases hi : i = (fun _ => false)
    · subst i
      simp [insertNonunit, mapCoefficients, Pi.smul_apply, ha0]
    · simp [insertNonunit, readImaginaryCoordinates, restrictNonunit,
        mapCoefficients, Pi.smul_apply, hi]
  refine ⟨e, he, ?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a s =>
    rw [he, TensorProduct.map_tmul, scalar_extension_pure_tensors]
    rfl
  | add z w hz hw =>
    simpa only [_root_.map_add, Submodule.coe_add] using congrArg₂ (· + ·) hz hw

theorem scalar_extension_imaginary_range : Statements.ScalarExtensionImaginaryRange (R := R) (S := S) := by
  intro half hhalf n z
  obtain ⟨e, _, hdiagram⟩ := imaginary_scalar_extension_equivalence (R := R) (S := S) n
  have hhalfS : algebraMap R S half * 2 = 1 := by
    simpa only [_root_.map_mul, map_ofNat, map_one] using congrArg (algebraMap R S) hhalf
  constructor
  · intro hz
    have hm : scalarExtensionCoordinates R S n z ∈ imaginaryCoordinateSubmodule S n :=
      (imaginary_coordinate_submodule_iff (algebraMap R S half) hhalfS n _).mpr hz
    let w : imaginaryCoordinateSubmodule S n := ⟨scalarExtensionCoordinates R S n z, hm⟩
    refine ⟨e.symm w, ?_⟩
    apply (scalarExtensionCoordinates R S n).injective
    rw [← hdiagram, e.apply_symm_apply]
  · rintro ⟨w, rfl⟩
    rw [← hdiagram]
    exact (imaginary_coordinate_submodule_iff (algebraMap R S half) hhalfS n _).mp (e w).property

end MachineProofs.CayleyDickson.Proofs

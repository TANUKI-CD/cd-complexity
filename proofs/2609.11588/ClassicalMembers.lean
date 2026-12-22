module

public import specs.«2609.11588».ClassicalMembers
public import proofs.«2609.11588».Basic

/-! Proofs of the explicit classical-member identifications in
`specs/2609.11588/ClassicalMembers.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem classical_scalar_equivalence : Statements.ClassicalScalarEquivalence (R := R) := by
  let E : Coordinates R 0 ≃ₗ[R] R :=
    { toFun := classicalScalarCoordinates
      invFun := scalar 0
      left_inv := by
        intro x
        funext i
        have hi : i = Fin.elim0 := Subsingleton.elim _ _
        subst i
        rfl
      right_inv := by intro r; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  refine ⟨E, (fun _ => rfl), (fun _ => rfl), rfl, ?_, (fun _ => rfl)⟩
  intro μ x y
  rfl

theorem classical_complex_equivalence : Statements.ClassicalComplexEquivalence := by
  let E : Coordinates ℝ 1 ≃ₗ[ℝ] ℂ :=
    { toFun := classicalComplexCoordinates
      invFun := classicalComplexInverse
      left_inv := by
        intro x
        apply halves_ext 0 <;> funext i
        all_goals
          have hi : i = Fin.elim0 := Subsingleton.elim _ _
          subst i
          rfl
      right_inv := by intro z; apply Complex.ext <;> rfl
      map_add' := by intro x y; apply Complex.ext <;> rfl
      map_smul' := by
        intro r x
        apply Complex.ext <;> simp [classicalComplexCoordinates, left, right, smul_eq_mul] }
  refine ⟨E, (fun _ => rfl), (fun _ => rfl), ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [E, classicalComplexCoordinates, unitVector, scalar, left, right, pair]
  · intro x y
    change classicalComplexCoordinates (multiply (fun _ => (-1 : ℝ)) 1 x y) =
      classicalComplexCoordinates x * classicalComplexCoordinates y
    apply Complex.ext <;>
      simp [classicalComplexCoordinates, multiply, conjugate, left, right, pair] <;> ring
  · intro x
    change classicalComplexCoordinates (conjugate 1 x) = star (classicalComplexCoordinates x)
    apply Complex.ext <;> simp [classicalComplexCoordinates, conjugate, left, right, pair]

theorem classical_quaternion_equivalence : Statements.ClassicalQuaternionEquivalence (R := R) := by
  let E : Coordinates R 2 ≃ₗ[R] Quaternion R :=
    { toFun := classicalQuaternionCoordinates
      invFun := classicalQuaternionInverse
      left_inv := by
        intro x
        apply halves_ext 1 <;> apply halves_ext 0 <;> funext i
        all_goals
          have hi : i = Fin.elim0 := Subsingleton.elim _ _
          subst i
          rfl
      right_inv := by intro z; ext <;> rfl
      map_add' := by intro x y; ext <;> rfl
      map_smul' := by intro r x; ext <;> rfl }
  refine ⟨E, (fun _ => rfl), (fun _ => rfl), ?_, ?_, ?_⟩
  · ext <;> simp [E, classicalQuaternionCoordinates, unitVector, scalar, left, right, pair]
  · intro x y
    change classicalQuaternionCoordinates (multiply (fun _ => (-1 : R)) 2 x y) =
      classicalQuaternionCoordinates x * classicalQuaternionCoordinates y
    ext <;> simp [classicalQuaternionCoordinates, multiply, conjugate, left, right, pair] <;> ring
  · intro x
    change classicalQuaternionCoordinates (conjugate 2 x) = star (classicalQuaternionCoordinates x)
    ext <;> simp [classicalQuaternionCoordinates, conjugate, left, right, pair]

theorem classical_octonion_equivalence : Statements.ClassicalOctonionEquivalence (R := R) := by
  obtain ⟨Q, hQ, hQinv, hQunit, hQmul, hQstar⟩ := classical_quaternion_equivalence (R := R)
  have hQneg (z : Coordinates R 2) : Q (-z) = -Q z := Q.map_neg z
  let E : Coordinates R 3 ≃ₗ[R] ClassicalOctonion R :=
    { toFun := fun x => (Q (left x), Q (right x))
      invFun := fun z => pair (Q.symm z.1) (Q.symm z.2)
      left_inv := by
        intro x
        simp only [Q.symm_apply_apply]
        exact pair_halves 2 x
      right_inv := by
        intro z
        simp only [left_pair, right_pair, Q.apply_symm_apply, Prod.mk.eta]
      map_add' := by
        intro x y
        simp only [left_add, right_add, Q.map_add, Prod.mk_add_mk]
      map_smul' := by
        intro r x
        simp only [left_smul, right_smul, Q.map_smul, Prod.smul_mk]
        rfl }
  refine ⟨E, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Prod.ext (hQ (left x)) (hQ (right x))
  · intro z
    change pair (Q.symm z.1) (Q.symm z.2) = _
    rw [hQinv, hQinv]
    rfl
  · change (Q (unitVector 2), Q 0) = (1, 0)
    rw [hQunit, Q.map_zero]
  · intro x y
    change
      (Q (multiply (fun _ => (-1 : R)) 2 (left x) (left y) +
        (-1 : R) • multiply (fun _ => (-1 : R)) 2 (conjugate 2 (right y)) (right x)),
       Q (multiply (fun _ => (-1 : R)) 2 (right y) (left x) +
        multiply (fun _ => (-1 : R)) 2 (right x) (conjugate 2 (left y)))) =
      (Q (left x) * Q (left y) - star (Q (right y)) * Q (right x),
       Q (right y) * Q (left x) + Q (right x) * star (Q (left y)))
    simp only [Q.map_add, hQneg, hQmul, hQstar, neg_one_smul, sub_eq_add_neg]
  · intro x
    change (Q (conjugate 2 (left x)), Q (-right x)) =
      (star (Q (left x)), -Q (right x))
    rw [hQstar]
    exact Prod.ext rfl (hQneg (right x))

end MachineProofs.CayleyDickson.Proofs

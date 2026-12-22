module

public import specs.LoopAlgebras.NormalDecomposition
public import proofs.LoopAlgebras.NormalSection
public import Mathlib.Tactic.Abel

/-! Proof of the full finite-normal-subloop splitting in de Barros,
Proposition 3.1, specified in `NormalDecomposition.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u v w
variable {R : Type w} [CommRing R]
variable {L : Type u} {Q : Type v} [MulOneClass L] [MulOneClass Q]

theorem normal_kernel_projection_apply : Statements.NormalKernelProjectionApply (R := R) (L := L) (Q := Q) := by
  intro c D x
  rfl

theorem normal_kernel_projection_membership : Statements.NormalKernelProjectionMembership (R := R) (L := L) (Q := Q) := by
  intro c D hcard x
  change normalQuotientAlgebraMap R D (normalKernelProjection R c D x) = 0
  rw [normal_kernel_projection_apply, map_sub, normal_quotient_section_right_inverse c D hcard, sub_self]

theorem normal_kernel_projection_complement : Statements.NormalKernelProjectionComplement (R := R) (L := L) (Q := Q) := by
  intro c D x
  rw [normal_kernel_projection_apply, mul_sub, mul_one, (normal_averaging_element_projection c D x).1]

theorem normal_kernel_projection_multiply : Statements.NormalKernelProjectionMultiply (R := R) (L := L) (Q := Q) := by
  intro c D hcard x y
  rw [normal_kernel_projection_apply, normal_kernel_projection_apply, normal_kernel_projection_apply,
    normal_quotient_algebra_map_multiply]
  have hleft := normal_section_left c D x (normalQuotientAlgebraMap R D y)
  have hright := normal_section_right c D y (normalQuotientAlgebraMap R D x)
  have hsection := (normal_section_multiply c D hcard (normalQuotientAlgebraMap R D x)
    (normalQuotientAlgebraMap R D y)).symm
  rw [mul_sub, sub_mul, sub_mul, hleft, hright, hsection]
  abel

theorem normal_kernel_projection_fixes_kernel : Statements.NormalKernelProjectionFixesKernel (R := R) (L := L) (Q := Q) := by
  intro c D x hx
  change normalQuotientAlgebraMap R D x = 0 at hx
  rw [normal_kernel_projection_apply, hx, map_zero, sub_zero]

theorem normal_kernel_projection_kills_section : Statements.NormalKernelProjectionKillsSection (R := R) (L := L) (Q := Q) := by
  intro c D hcard x
  rw [normal_kernel_projection_apply, normal_quotient_section_right_inverse c D hcard, sub_self]

theorem normal_averaging_principal_factor : Statements.NormalAveragingPrincipalFactor (R := R) (L := L) (Q := Q) := by
  intro c D hcard
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨normalQuotientSection R c D a, ?_⟩
    change normalQuotientSection R c D a * normalAveragingElement R c D = normalQuotientSection R c D a
    rw [(normal_averaging_element_projection c D _).1, normal_quotient_section_right_inverse c D hcard]
  · rintro ⟨a, rfl⟩
    exact ⟨normalQuotientAlgebraMap R D a, (normal_averaging_element_projection c D a).1.symm⟩

theorem normal_kernel_principal_factor : Statements.NormalKernelPrincipalFactor (R := R) (L := L) (Q := Q) := by
  intro c D hcard
  ext x
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    change x * (1 - normalAveragingElement R c D) = x
    rw [← normal_kernel_projection_complement, normal_kernel_projection_fixes_kernel c D x hx]
  · rintro ⟨a, rfl⟩
    change a * (1 - normalAveragingElement R c D) ∈ normalQuotientKernel R D
    rw [← normal_kernel_projection_complement]
    exact normal_kernel_projection_membership c D hcard a

theorem general_normal_quotient_decomposition : Statements.GeneralNormalQuotientDecomposition (R := R) (L := L) (Q := Q) := by
  intro c D hcard
  let E : MonoidAlgebra R L ≃ₗ[R] (MonoidAlgebra R Q × normalQuotientKernel R D) := {
    toFun := fun x => (normalQuotientAlgebraMap R D x,
      ⟨normalKernelProjection R c D x, normal_kernel_projection_membership c D hcard x⟩)
    invFun := fun z => normalQuotientSection R c D z.1 + z.2.val
    left_inv := by
      intro x
      change normalQuotientSection R c D (normalQuotientAlgebraMap R D x) + normalKernelProjection R c D x = x
      rw [normal_kernel_projection_apply]
      abel
    right_inv := by
      rintro ⟨a, b⟩
      have hb : normalQuotientAlgebraMap R D b.val = 0 := b.property
      have hquotient : normalQuotientAlgebraMap R D (normalQuotientSection R c D a + b.val) = a := by
        rw [map_add, normal_quotient_section_right_inverse c D hcard, hb, add_zero]
      apply Prod.ext
      · exact hquotient
      · apply Subtype.ext
        change normalKernelProjection R c D (normalQuotientSection R c D a + b.val) = b.val
        rw [normal_kernel_projection_apply, hquotient]
        abel
    map_add' := by
      intro x y
      apply Prod.ext
      · exact map_add (normalQuotientAlgebraMap R D) x y
      · apply Subtype.ext
        exact map_add (normalKernelProjection R c D) x y
    map_smul' := by
      intro r x
      apply Prod.ext
      · exact map_smul (normalQuotientAlgebraMap R D) r x
      · apply Subtype.ext
        exact map_smul (normalKernelProjection R c D) r x }
  refine ⟨E, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, ?_⟩
  intro x y
  exact ⟨normal_quotient_algebra_map_multiply D x y, normal_kernel_projection_multiply c D hcard x y⟩

theorem de_barros_proposition_31 : Statements.DeBarrosProposition31 (R := R) (L := L) (Q := Q) := by
  intro D hunit
  obtain ⟨m, hm⟩ := hunit
  have hcard : (↑(m⁻¹) : R) * (D.kernel.card : R) = 1 := by
    rw [← hm]
    simp
  obtain ⟨E, hE, _, hmul⟩ := general_normal_quotient_decomposition (↑(m⁻¹) : R) D hcard
  exact ⟨E, fun x => (hE x).1, hmul⟩

end MachineProofs.LoopAlgebras.Proofs

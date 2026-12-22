module

public import specs.LoopAlgebras.NormalQuotient

/-! Proofs of the finite normal quotient facts used in de Barros,
Proposition 3.1, as specified in `NormalQuotient.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u v
variable {L : Type u} {Q : Type v} [MulOneClass L] [MulOneClass Q]

theorem normal_quotient_kernel_one : Statements.NormalQuotientKernelOne (L := L) (Q := Q) := by
  intro D
  exact (D.mem_kernel 1).mpr (map_one D.quotient)

theorem normal_quotient_kernel_multiply : Statements.NormalQuotientKernelMultiply (L := L) (Q := Q) := by
  intro D a b ha hb
  apply (D.mem_kernel _).mpr
  rw [map_mul, (D.mem_kernel a).mp ha, (D.mem_kernel b).mp hb, one_mul]

theorem normal_quotient_representative_map : Statements.NormalQuotientRepresentativeMap (L := L) (Q := Q) := by
  intro D t
  exact Classical.choose_spec (D.onto t)

theorem normal_quotient_fiber_membership : Statements.NormalQuotientFiberMembership (L := L) (Q := Q) := by
  classical
  intro D t a
  constructor
  · rintro ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    rw [map_mul, normal_quotient_representative_map, (D.mem_kernel n).mp hn, mul_one]
  · intro ha
    obtain ⟨n, hn⟩ := (D.source_division (normalQuotientRepresentative D t)).1.surjective a
    apply Finset.mem_image.mpr
    refine ⟨n, (D.mem_kernel n).mpr ?_, hn⟩
    apply (D.quotient_division t).1.injective
    calc
      t * D.quotient n = D.quotient (normalQuotientRepresentative D t * n) := by
        rw [map_mul, normal_quotient_representative_map]
      _ = D.quotient a := congrArg D.quotient hn
      _ = t * 1 := by rw [ha, mul_one]

theorem normal_quotient_fiber_card : Statements.NormalQuotientFiberCard (L := L) (Q := Q) := by
  classical
  intro D t
  exact Finset.card_image_of_injective _ (D.source_division (normalQuotientRepresentative D t)).1.injective

theorem normal_quotient_fiber_left : Statements.NormalQuotientFiberLeft (L := L) (Q := Q) := by
  classical
  intro D a t
  ext b
  constructor
  · rintro hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    apply (normal_quotient_fiber_membership D _ _).mpr
    rw [map_mul, (normal_quotient_fiber_membership D t c).mp hc]
  · intro hb
    obtain ⟨c, hc⟩ := (D.source_division a).1.surjective b
    refine Finset.mem_image.mpr ⟨c, (normal_quotient_fiber_membership D t c).mpr ?_, hc⟩
    apply (D.quotient_division (D.quotient a)).1.injective
    calc
      D.quotient a * D.quotient c = D.quotient (a * c) := (map_mul D.quotient a c).symm
      _ = D.quotient b := congrArg D.quotient hc
      _ = D.quotient a * t := (normal_quotient_fiber_membership D _ _).mp hb

theorem normal_quotient_fiber_right : Statements.NormalQuotientFiberRight (L := L) (Q := Q) := by
  classical
  intro D a t
  ext b
  constructor
  · rintro hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    apply (normal_quotient_fiber_membership D _ _).mpr
    rw [map_mul, (normal_quotient_fiber_membership D t c).mp hc]
  · intro hb
    obtain ⟨c, hc⟩ := (D.source_division a).2.surjective b
    refine Finset.mem_image.mpr ⟨c, (normal_quotient_fiber_membership D t c).mpr ?_, hc⟩
    apply (D.quotient_division (D.quotient a)).2.injective
    calc
      D.quotient c * D.quotient a = D.quotient (c * a) := (map_mul D.quotient c a).symm
      _ = D.quotient b := congrArg D.quotient hc
      _ = t * D.quotient a := (normal_quotient_fiber_membership D _ _).mp hb

theorem normal_quotient_cosets : Statements.NormalQuotientCosets (L := L) (Q := Q) := by
  classical
  intro D a
  have hone : normalQuotientFiber D 1 = D.kernel := by
    ext b
    exact (normal_quotient_fiber_membership D 1 b).trans (D.mem_kernel b).symm
  constructor
  · simpa only [hone, mul_one] using normal_quotient_fiber_left D a 1
  · simpa only [hone, one_mul] using normal_quotient_fiber_right D a 1

theorem normal_quotient_kernel_card_positive : Statements.NormalQuotientKernelCardPositive (L := L) (Q := Q) := by
  intro D
  exact Finset.card_pos.mpr ⟨1, normal_quotient_kernel_one D⟩

end MachineProofs.LoopAlgebras.Proofs

module

public import specs.LoopAlgebras.NormalAveraging
public import proofs.LoopAlgebras.NormalQuotient

/-! Proofs of the averaging and quotient statements for de Barros,
Proposition 3.1, specified in `NormalAveraging.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u v w
variable {R : Type w} [CommRing R]
variable {L : Type u} {Q : Type v} [MulOneClass L] [MulOneClass Q]

theorem loop_quotient_kernel_ideal : Statements.LoopQuotientKernelIdeal (R := R) (L := L) (Q := Q) := by
  intro q x y hx
  let p := MonoidAlgebra.mapDomainLinearMap R R q
  change p x = 0 at hx
  constructor
  · change p (x * y) = 0
    rw [show p (x * y) = p x * p y from MonoidAlgebra.mapDomain_mul q x y, hx, zero_mul]
  · change p (y * x) = 0
    rw [show p (y * x) = p y * p x from MonoidAlgebra.mapDomain_mul q y x, hx, mul_zero]

theorem loop_quotient_kernel_generated : Statements.LoopQuotientKernelGenerated (R := R) (L := L) (Q := Q) := by
  classical
  intro q hL hQ honto
  let p := MonoidAlgebra.mapDomainLinearMap R R q
  let generators : Set (MonoidAlgebra R L) := {z | ∃ a n : L, q n = 1 ∧
    z = MonoidAlgebra.single a (1 : R) * (1 - MonoidAlgebra.single n (1 : R))}
  let S := Submodule.span R generators
  let representative (t : Q) : L := Classical.choose (honto t)
  have hrepresentative (t : Q) : q (representative t) = t := Classical.choose_spec (honto t)
  let sectionMap : MonoidAlgebra R Q →ₗ[R] MonoidAlgebra R L :=
    (Finsupp.linearCombination R (fun t => MonoidAlgebra.single (representative t) (1 : R))).comp
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have hsection (t : Q) (r : R) : sectionMap (MonoidAlgebra.single t r) =
      r • MonoidAlgebra.single (representative t) (1 : R) := by
    change Finsupp.linearCombination R (fun t => MonoidAlgebra.single (representative t) (1 : R))
      (Finsupp.single t r) = _
    simp
  have hbasic (a : L) : MonoidAlgebra.single a (1 : R) -
      MonoidAlgebra.single (representative (q a)) (1 : R) ∈ S := by
    obtain ⟨n, hn⟩ := (hL a).1.surjective (representative (q a))
    change a * n = representative (q a) at hn
    have hqn : q n = 1 := by
      apply (hQ (q a)).1.injective
      change q a * q n = q a * 1
      rw [← map_mul, hn, hrepresentative, mul_one]
    have heq : MonoidAlgebra.single a (1 : R) * (1 - MonoidAlgebra.single n (1 : R)) =
        MonoidAlgebra.single a (1 : R) - MonoidAlgebra.single (representative (q a)) (1 : R) := by
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, hn]
    rw [← heq]
    exact Submodule.subset_span ⟨a, n, hqn, rfl⟩
  have hdecompose (x : MonoidAlgebra R L) : x - sectionMap (p x) ∈ S := by
    obtain ⟨f, rfl⟩ := MonoidAlgebra.coeffEquiv.symm.surjective x
    change MonoidAlgebra.ofCoeff f - sectionMap (p (MonoidAlgebra.ofCoeff f)) ∈ S
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [MonoidAlgebra.ofCoeff_add, map_add]
      rw [add_sub_add_comm]
      exact S.add_mem hf hg
    | single a r =>
      change MonoidAlgebra.single a r - sectionMap (p (MonoidAlgebra.single a r)) ∈ S
      rw [show p (MonoidAlgebra.single a r) = MonoidAlgebra.single (q a) r from
        MonoidAlgebra.mapDomainLinearMap_single q r a, hsection]
      simpa only [smul_sub, MonoidAlgebra.smul_single, smul_eq_mul, mul_one] using S.smul_mem r (hbasic a)
  change p.ker = S
  apply le_antisymm
  · intro x hx
    change p x = 0 at hx
    simpa only [hx, map_zero, sub_zero] using hdecompose x
  · apply Submodule.span_le.2
    rintro z ⟨a, n, hn, rfl⟩
    change p (MonoidAlgebra.single a (1 : R) * (1 - MonoidAlgebra.single n (1 : R))) = 0
    rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, map_sub]
    simp [p, map_mul, hn]

theorem normal_quotient_kernel_generated : Statements.NormalQuotientKernelGenerated (R := R) (L := L) (Q := Q) := by
  intro D
  change (MonoidAlgebra.mapDomainLinearMap R R D.quotient).ker = _
  rw [loop_quotient_kernel_generated D.quotient D.source_division D.quotient_division D.onto]
  congr 1
  ext z
  constructor
  · rintro ⟨a, n, hn, rfl⟩
    exact ⟨a, n, (D.mem_kernel n).mpr hn, rfl⟩
  · rintro ⟨a, n, hn, rfl⟩
    exact ⟨a, n, (D.mem_kernel n).mp hn, rfl⟩

theorem normal_averaging_element_formula : Statements.NormalAveragingElementFormula (R := R) (L := L) (Q := Q) := by
  intro c D
  have hone : normalQuotientFiber D 1 = D.kernel := by
    ext a
    exact (normal_quotient_fiber_membership D 1 a).trans (D.mem_kernel a).symm
  simp only [normalAveragingElement, normalAverage, normalFiberSum, hone]

theorem normal_fiber_sum_left : Statements.NormalFiberSumLeft (R := R) (L := L) (Q := Q) := by
  classical
  intro D a t
  unfold normalFiberSum
  rw [← normal_quotient_fiber_left D a t]
  rw [Finset.sum_image (fun b _ c _ h => (D.source_division a).1.injective h)]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]

theorem normal_fiber_sum_right : Statements.NormalFiberSumRight (R := R) (L := L) (Q := Q) := by
  classical
  intro D a t
  unfold normalFiberSum
  rw [← normal_quotient_fiber_right D a t]
  rw [Finset.sum_image (fun b _ c _ h => (D.source_division a).2.injective h)]
  simp only [Finset.sum_mul, MonoidAlgebra.single_mul_single, one_mul]

theorem normal_quotient_algebra_map_single : Statements.NormalQuotientAlgebraMapSingle (R := R) (L := L) (Q := Q) := by
  intro D a r
  exact MonoidAlgebra.mapDomainLinearMap_single D.quotient r a

theorem normal_quotient_algebra_map_multiply : Statements.NormalQuotientAlgebraMapMultiply (R := R) (L := L) (Q := Q) := by
  intro D x y
  exact MonoidAlgebra.mapDomain_mul D.quotient x y

theorem normal_average_quotient : Statements.NormalAverageQuotient (R := R) (L := L) (Q := Q) := by
  classical
  intro c D t
  have hsum : normalQuotientAlgebraMap R D (normalFiberSum R D t) =
      (D.kernel.card : R) • MonoidAlgebra.single t (1 : R) := by
    unfold normalFiberSum
    rw [map_sum]
    have hterm : ∀ a ∈ normalQuotientFiber D t,
        normalQuotientAlgebraMap R D (MonoidAlgebra.single a (1 : R)) = MonoidAlgebra.single t (1 : R) := by
      intro a ha
      rw [normal_quotient_algebra_map_single, (normal_quotient_fiber_membership D t a).mp ha]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, normal_quotient_fiber_card]
    exact (Nat.cast_smul_eq_nsmul R _ _).symm
  rw [normalAverage, map_smul, hsum, smul_smul]

theorem normal_quotient_section_single : Statements.NormalQuotientSectionSingle (R := R) (L := L) (Q := Q) := by
  intro c D t r
  change Finsupp.linearCombination R (normalAverage R c D) (Finsupp.single t r) = _
  simp

theorem normal_quotient_section_right_inverse : Statements.NormalQuotientSectionRightInverse (R := R) (L := L) (Q := Q) := by
  intro c D hcard x
  have hmaps : (normalQuotientAlgebraMap R D).comp (normalQuotientSection R c D) = LinearMap.id := by
    apply LinearMap.ext
    intro z
    change normalQuotientAlgebraMap R D (normalQuotientSection R c D z) = z
    obtain ⟨f, rfl⟩ := MonoidAlgebra.coeffEquiv.symm.surjective z
    change normalQuotientAlgebraMap R D (normalQuotientSection R c D (MonoidAlgebra.ofCoeff f)) = MonoidAlgebra.ofCoeff f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [MonoidAlgebra.ofCoeff_add, map_add, hf, hg]
    | single t r =>
      change normalQuotientAlgebraMap R D (normalQuotientSection R c D (MonoidAlgebra.single t r)) = _
      rw [normal_quotient_section_single, map_smul, normal_average_quotient, hcard, one_smul]
      simp
  exact DFunLike.congr_fun hmaps x

theorem normal_quotient_kernel_ideal : Statements.NormalQuotientKernelIdeal (R := R) (L := L) (Q := Q) := by
  intro D x y hx
  change normalQuotientAlgebraMap R D x = 0 at hx
  constructor
  · change normalQuotientAlgebraMap R D (x * y) = 0
    rw [normal_quotient_algebra_map_multiply, hx, zero_mul]
  · change normalQuotientAlgebraMap R D (y * x) = 0
    rw [normal_quotient_algebra_map_multiply, hx, mul_zero]

end MachineProofs.LoopAlgebras.Proofs

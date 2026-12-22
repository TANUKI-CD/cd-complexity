module

public import specs.LoopAlgebras.Coefficients
public import Mathlib.Tactic.Ring

/-! Proofs of the fixed quadratic coefficient-algebra facts specified
in `specs/LoopAlgebras/Coefficients.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem loop_coefficient_properties : Statements.LoopCoefficientProperties (R := R) := by
  refine ⟨?_, rfl, ?_⟩
  · ext <;> simp [loopCoefficientRoot, QuadraticAlgebra.omega]
  · intro r s
    constructor <;> simp [loopCoefficientReal, loopCoefficientImaginary, loopCoefficientRoot,
      QuadraticAlgebra.omega]

theorem loop_coefficient_quotient_relation : Statements.LoopCoefficientQuotientRelation (R := R) := by
  have h := AdjoinRoot.eval₂_root (loopCoefficientPolynomial R)
  change (Polynomial.X ^ 2 + 1 : Polynomial R).eval₂
    (algebraMap R (LoopCoefficientQuotient R)) loopCoefficientQuotientRoot = 0 at h
  have hzero : loopCoefficientQuotientRoot (R := R) * loopCoefficientQuotientRoot + 1 = 0 := by
    simpa only [pow_two, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using h
  exact eq_neg_of_add_eq_zero_left hzero

theorem loop_coefficient_quotient_equivalence : Statements.LoopCoefficientQuotientEquivalence (R := R) := by
  have hω : (loopCoefficientPolynomial R).eval₂ (algebraMap R (LoopCoefficientAlgebra R))
      loopCoefficientRoot = 0 := by
    simp only [loopCoefficientPolynomial, pow_two, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_one]
    rw [loop_coefficient_properties.1, map_neg, map_one, neg_add_cancel]
  let f : LoopCoefficientQuotient R →ₐ[R] LoopCoefficientAlgebra R :=
    AdjoinRoot.liftAlgHom (loopCoefficientPolynomial R) (Algebra.ofId R (LoopCoefficientAlgebra R))
      loopCoefficientRoot hω
  let g : LoopCoefficientAlgebra R →ₐ[R] LoopCoefficientQuotient R :=
    QuadraticAlgebra.lift ⟨loopCoefficientQuotientRoot, by
      simpa using (loop_coefficient_quotient_relation (R := R))⟩
  have hf : f loopCoefficientQuotientRoot = loopCoefficientRoot := by
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hg : g loopCoefficientRoot = loopCoefficientQuotientRoot := by
    change (0 : R) • (1 : LoopCoefficientQuotient R) + (1 : R) • loopCoefficientQuotientRoot = _
    simp
  have hfg : f.comp g = AlgHom.id R (LoopCoefficientAlgebra R) := by
    apply QuadraticAlgebra.algHom_ext
    change f (g loopCoefficientRoot) = loopCoefficientRoot
    rw [hg, hf]
  have hgf : g.comp f = AlgHom.id R (LoopCoefficientQuotient R) := by
    apply AdjoinRoot.algHom_ext
    change g (f loopCoefficientQuotientRoot) = loopCoefficientQuotientRoot
    rw [hf, hg]
  have hleft : Function.LeftInverse g f := fun z => congrArg (fun h => h z) hgf
  have hright : Function.RightInverse g f := fun z => congrArg (fun h => h z) hfg
  let E := AlgEquiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  refine ⟨E, hf, ?_⟩
  intro r s
  rw [map_add, map_mul, E.commutes, E.commutes]
  exact congrArg (fun z => algebraMap R (LoopCoefficientAlgebra R) r +
    algebraMap R (LoopCoefficientAlgebra R) s * z) hf

theorem loop_coefficient_quotient_basis : Statements.LoopCoefficientQuotientBasis (R := R) := by
  obtain ⟨E, hE, _⟩ := loop_coefficient_quotient_equivalence (R := R)
  let b := (QuadraticAlgebra.basis (-1 : R) 0).map E.symm.toLinearEquiv
  refine ⟨b, ?_, ?_⟩
  · simp [b, QuadraticAlgebra.basis_apply_zero]
  · change E.symm (QuadraticAlgebra.basis (-1 : R) 0 1) = loopCoefficientQuotientRoot
    rw [QuadraticAlgebra.basis_apply_one]
    change E.symm loopCoefficientRoot = loopCoefficientQuotientRoot
    rw [← hE, E.symm_apply_apply]

theorem loop_coefficient_three_products : Statements.LoopCoefficientThreeProducts (R := R) := by
  intro a₁ a₂ b₁ b₂
  ext <;> simp [loopCoefficientRoot, QuadraticAlgebra.omega, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one]
  ring

theorem standard_cd_from_general : Statements.StandardCDFromGeneral (R := R) := by
  intro h htwo
  apply h (fun _ => (-1 : R)) htwo
  · intros; exact isUnit_neg_one
  · refine ⟨(fun _ => loopCoefficientRoot), loopCoefficientReal, ?_,
      loop_coefficient_properties.2.1⟩
    intros
    exact loop_coefficient_properties.1

end MachineProofs.LoopAlgebras.Proofs

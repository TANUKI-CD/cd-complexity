-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CrossingCellBoxRecords
import OAI.Computability.BorderVNP.CubeLabelISAPassImage
import OAI.Computability.BorderVNP.CrossingSplitRate
import Mathlib.Algebra.MvPolynomial.PDeriv
import OAI.Computability.BorderVNP.CubeFirstMinimum
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.BranchChart
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

-- OAI/Computability/BorderVNP/BranchCurvePoleBound.lean
section

/-!
# The uniform pole bound for residue tests

In §10.2 the function `w` is the ratio of a box monomial by the Jacobian.
A bounded bivariate eliminant for each such ratio and the coordinate
eliminants give the required pole bound in the actual completion of the
arithmetic branch. Multiplication by the finite-field basis coefficient
and by the differential of the deformation parameter preserves the bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries

/-- The derivative of a positive-order Laurent series is regular. -/
theorem derivative_regular {κ : Type*} [Field κ] (τ : LaurentSeries κ) (hτ : 0 < τ.order) :
    0 ≤ (LaurentSeries.derivative κ τ).order := by
  obtain h | h := eq_or_ne (LaurentSeries.derivative κ τ) 0
  · simp [h]
  · apply (le_order_iff_forall h).mpr
    intro i hi
    rw [Residue.laurentDerivative_coeff, coeff_eq_zero_of_lt_order (by omega : i + 1 < τ.order),
      mul_zero]

/-- If the function part of a residue test has order at least `-B`, the full
differential has the same lower bound after multiplying by the basis
coefficient and by `dt/ds`. -/
theorem order_bound_of_test_differential {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (b : E) (τ w : LaurentSeries κ) (hτ : 0 < τ.order)
    (B : ℕ) (hw : -(B : ℤ) ≤ w.order) :
    -(B : ℤ) ≤ (φ b * w * LaurentSeries.derivative κ τ).order := by
  by_cases hb : b = 0
  · simp [hb]
  by_cases hz : w = 0
  · simp [hz]
  by_cases hd : LaurentSeries.derivative κ τ = 0
  · simp [hd]
  have hφ := (map_ne_zero_iff _ φ.injective).mpr hb
  rw [order_mul (mul_ne_zero hφ hz) hd, order_mul hφ hz, order_finite_scalar φ b hb, zero_add]
  exact hw.trans (le_add_of_nonneg_right (derivative_regular τ hτ))

/-- A bounded bivariate relation for a test ratio and the coordinate
eliminants give the pole budget `D * C ^ h` on the completed branch. -/
theorem completed_eliminant_pole_bound {E L σ : Type*} [Field E] [Finite E] [Field L]
    [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L] [Fintype σ]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (s : V) (hs : Irreducible s) (ht : algebraMap (Polynomial E) L Polynomial.X ∈ V.nonunits)
    (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      Polynomial.aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (C : ℕ) (hC : ∀ i, (R i).natDegree ≤ C)
    (Q : Polynomial (Polynomial E)) (hQ : Q ≠ 0) (D : ℕ)
    (hD : ∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D)
    (w : L) (hw : Q.eval₂ (algebraMap (Polynomial E) L) w = 0) :
    -((D * C ^ Fintype.card σ : ℕ) : ℤ) ≤
      (Residue.branchLaurentExpansion p s hs L w).order := by
  obtain ⟨fin, hdeg⟩ := finrank_le_of_bivariate_eliminants x R hgen hne hroot C hC
  let f := Residue.branchLaurentExpansion p s hs L
  let τ := f (algebraMap (Polynomial E) L Polynomial.X)
  let φ := (f.comp (algebraMap (Polynomial E) L)).comp Polynomial.C
  have ev : f.comp (algebraMap (Polynomial E) L) = Polynomial.eval₂RingHom φ τ :=
    Polynomial.ringHom_ext (fun a => (Polynomial.eval₂_C φ τ).symm) (Polynomial.eval₂_X φ τ).symm
  obtain ⟨hpos, hram⟩ := completed_order_le_degree V p s hs ht
  have hz : Q.eval₂ (Polynomial.eval₂RingHom φ τ) (f w) = 0 := by
    rw [← ev, ← Polynomial.hom_eval₂, hw, map_zero]
  have hp := order_bound_of_eliminant φ τ (f w) hpos Q hQ D hD hz
  apply le_trans _ hp
  have ht' : τ.order ≤ (C ^ Fintype.card σ : ℕ) := hram.trans (by exact_mod_cast hdeg)
  push_cast
  simpa only [neg_mul, Nat.cast_pow] using neg_le_neg (mul_le_mul_of_nonneg_left ht' (Int.natCast_nonneg D))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueJetJacobian.lean
section

/-! # The Jacobian of the chart equations in the parameter jet

The time variable is evaluated in the coefficient ring, while each parameter
coordinate is its branch value plus an independent nilpotent increment. The
linear row of each translated equation is its evaluated Jacobian row. Their
product to the top power has just the expected determinant coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial Matrix
open scoped Classical

variable {ι E B F : Type*} [CommRing E] [CommRing B]

/-- The coefficient algebra embeds in every truncated box, including the empty box. -/
theorem algebraMap_injective (d : ℕ) : Function.Injective (algebraMap B (Carrier ι B d)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  change mk d (C b : MvPolynomial ι B) = 0 at hb
  by_contra h
  obtain ⟨i, hi⟩ := (mem_truncIdeal d (C b : MvPolynomial ι B)).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hb) 0 (mem_support_iff.mpr (by simpa using h))
  simp at hi

private noncomputable def shiftedValue (a : Option ι → B) : Option ι → MvPolynomial ι B
  | none => C (a none)
  | some i => C (a (some i)) + X i

/-- Evaluate the time variable and translate all parameter variables by their branch values. -/
noncomputable def shiftChart (φ : E →+* B) (a : Option ι → B) :
    MvPolynomial (Option ι) E →+* MvPolynomial ι B :=
  eval₂Hom (C.comp φ) (shiftedValue a)

/-- Evaluating at zero increments recovers the original evaluation. -/
theorem shiftChart_constant (φ : E →+* B) (a : Option ι → B) (f : MvPolynomial (Option ι) E) :
    constantCoeff (shiftChart φ a f) = eval₂Hom φ a f := by
  have h : (constantCoeff : MvPolynomial ι B →+* B).comp (shiftChart φ a) = eval₂Hom φ a := by
    apply ringHom_ext
    · intro c
      simp [shiftChart]
    · rintro (_ | i) <;> simp [shiftChart, shiftedValue]
  exact DFunLike.congr_fun h f

private theorem shiftChart_pderiv (φ : E →+* B) (a : Option ι → B) (i : ι)
    (f : MvPolynomial (Option ι) E) :
    pderiv i (shiftChart φ a f) = shiftChart φ a (pderiv (some i) f) := by
  have hx (j : Option ι) :
      pderiv i (shiftChart φ a (X j)) = shiftChart φ a (pderiv (some i) (X j)) := by
    rcases j with _ | j
    · simp [shiftChart, shiftedValue]
    · by_cases h : j = i
      · subst j
        simp [shiftChart, shiftedValue]
      · simp [shiftChart, shiftedValue, h]
  induction f using MvPolynomial.induction_on with
  | C c => simp [shiftChart]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf => simp only [map_mul, pderiv_mul, hf, hx, map_add]

/-- The coefficient of an individual parameter increment is the evaluated partial derivative. -/
theorem shiftChart_linear_coeff (φ : E →+* B) (a : Option ι → B)
    (f : MvPolynomial (Option ι) E) (i : ι) :
    (shiftChart φ a f).coeff (Finsupp.single i 1) = eval₂Hom φ a (pderiv (some i) f) := by
  rw [← shiftChart_constant, ← shiftChart_pderiv, constantCoeff_eq, coeff_pderiv]
  simp

variable [Fintype ι] [DecidableEq ι] [Field F]

/-- The matrix of the parameter derivatives, evaluated at a branch point. -/
noncomputable def chartJacobian (φ : E →+* F) (a : Option ι → F)
    (g : ι → MvPolynomial (Option ι) E) : Matrix ι ι F :=
  fun i j => eval₂Hom φ a (pderiv (some j) (g i))

/-- The top-power product of the chart equations in the parameter jet is their
Jacobian determinant to that power times the socle monomial. The coefficient
map ψ may itself be a Taylor homomorphism into a ring with nilpotents. -/
theorem shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0) :
    ∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^ (p ^ u - 1) =
      algebraMap B _ (ψ ((chartJacobian φ a g).det ^ (p ^ u - 1))) *
        socle (ι := ι) (B := B) (p ^ u - 1) := by
  let d := p ^ u - 1
  let G (i : ι) := shiftChart (ψ.comp φ) (ψ ∘ a) (g i)
  have hG (i : ι) : constantCoeff (G i) = 0 := by
    dsimp only [G]
    rw [shiftChart_constant]
    exact (map_eval₂Hom φ a ψ (g i)).symm.trans ((congrArg ψ (hg i)).trans ψ.map_zero)
  have hcoeff (i j : ι) : (G i).coeff (Finsupp.single j 1) = ψ (chartJacobian φ a g i j) := by
    dsimp only [G]
    rw [shiftChart_linear_coeff]
    exact (map_eval₂Hom φ a ψ (pderiv (some j) (g i))).symm
  let Q := Carrier ι B d
  let ρ : F →+* Q := (algebraMap B Q).comp ψ
  let : Algebra F Q := ρ.toAlgebra
  have : ExpChar Q p := expChar_of_injective_ringHom (algebraMap_injective d) p
  have hx (i : ι) : (coord d i : Q) ^ p ^ u = 0 := by
    simpa only [d, Nat.sub_add_cancel (expChar_pow_pos B p u)] using coord_pow (B := B) d i
  change ∏ i, mk d (G i) ^ d = _
  rw [prod_pow_eq_linear d G hG]
  simp only [mk_linearPart, hcoeff]
  exact socle_determinant p u (chartJacobian φ a g) (fun i => (coord d i : Q)) hx

/-- A further test polynomial contributes its constant term to the Jacobian coefficient. -/
theorem top_shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0)
    (f : MvPolynomial ι B) :
    top (p ^ u - 1) ((∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^
      (p ^ u - 1)) * mk (p ^ u - 1) f) =
      ψ ((chartJacobian φ a g).det ^ (p ^ u - 1)) * constantCoeff f := by
  rw [shiftChart_product p u φ ψ a g hg, mul_assoc, mul_comm (socle _), mul_socle,
    ← Algebra.smul_def, map_smul, ← Algebra.smul_def, map_smul]
  simp [socle, top_monomial]

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveBoxRatio.lean
section

/-!
# Polynomial presentation of a box differential

For a signed time exponent `j`, put `t^max(j,0)` in the numerator and
`t^max(-j,0)` in the denominator. The other denominator factor is the
polynomial Jacobian of the given equations. Its total degree and the bound
on all box exponents bound both polynomial degrees before elimination.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E σ : Type*} [Field E] [Fintype σ] [DecidableEq σ]

/-- The polynomial Jacobian in all the coordinates, with partial derivatives
only in the `some` coordinates. -/
noncomputable def boxJacobian (g : σ → MvPolynomial (Option σ) E) : MvPolynomial (Option σ) E :=
  (Matrix.of fun i j => pderiv (some j) (g i)).det

/-- Numerator obtained by clearing the negative time exponent. -/
noncomputable def boxNumerator (e : Exponent σ) : MvPolynomial (Option σ) E :=
  X none ^ (e none).toNat * ∏ i, X (some i) ^ (e (some i)).toNat

/-- Denominator obtained by clearing the negative time exponent. -/
noncomputable def boxDenominator (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ) :
    MvPolynomial (Option σ) E := X none ^ (-e none).toNat * boxJacobian g

/-- The polynomial determinant specializes to the Jacobian evaluated on the chart. -/
theorem eval_boxJacobian {L : Type*} [Field L] (φ : E →+* L) (z : Option σ → L)
    (g : σ → MvPolynomial (Option σ) E) : eval₂Hom φ z (boxJacobian g) = (chartJacobian φ z g).det := by
  rw [boxJacobian, RingHom.map_det]
  rfl

/-- The Jacobian determinant's total degree is bounded by the sum of the equation degrees. -/
theorem boxJacobian_degree (g : σ → MvPolynomial (Option σ) E) :
    (boxJacobian g).totalDegree ≤ ∑ i, (g i).totalDegree := by
  rw [boxJacobian, Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_smul_le ..).trans
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ i, (g (π i)).totalDegree := Finset.sum_le_sum fun i _ => pderiv_degree _ _
    _ = _ := Equiv.sum_comp π (fun i => (g i).totalDegree)

omit [DecidableEq σ] in
/-- The cleared numerator has at most `H` degrees in each coordinate including time. -/
theorem boxNumerator_degree {H : ℕ} (e : Exponent σ) (he : InBox H e) :
    (boxNumerator (E := E) e).totalDegree ≤ H + Fintype.card σ * H := by
  apply (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
  · rw [totalDegree_X_pow]
    exact Int.toNat_le.mpr he.1.2
  · apply (totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ _ : σ, H := Finset.sum_le_sum fun i _ =>
        (totalDegree_X_pow (some i) ((e (some i)).toNat)).le.trans (Int.toNat_le.mpr (he.2 i).2)
      _ = _ := by simp

/-- The time factor adds at most the radius to the Jacobian degree. -/
theorem boxDenominator_degree {H : ℕ} (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ)
    (he : InBox H e) : (boxDenominator g e).totalDegree ≤ H + ∑ i, (g i).totalDegree := by
  apply (totalDegree_mul ..).trans (Nat.add_le_add ?_ (boxJacobian_degree g))
  rw [totalDegree_X_pow]
  exact Int.toNat_le.mpr (neg_le.mp he.1.1)

/-- The cleared quotient has exactly the box monomial divided by the Jacobian as its value. -/
theorem eval_boxRatio {L : Type*} [Field L] (φ : E →+* L) (t : L) (x : σ → L)
    (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ) :
    let v := eval₂Hom φ (fun o => o.elim t x)
    v (boxNumerator e) / v (boxDenominator g e) =
      t ^ (e none) * (∏ i, x i ^ (e (some i)).toNat) / (chartJacobian φ (fun o => o.elim t x) g).det := by
  dsimp only
  simp only [boxNumerator, boxDenominator, map_mul, map_pow, map_prod, eval₂Hom_X',
    Option.elim_none, Option.elim_some, eval_boxJacobian]
  cases e none with
  | ofNat j => simp
  | negSucc j => simp [div_eq_mul_inv]; ac_rfl

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueChartMap.lean
section

/-! # Polynomial and mixed Laurent evaluation in a shifted chart

Chart equations are ordinary polynomials in all coordinates. Test expressions
may also use negative powers of the time parameter. These embeddings and
substitutions identify the same evaluations in both representations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox MvPolynomial
open scoped Classical

variable {σ E B : Type*} [CommRing E] [CommRing B]

private def polynomialMixedIndex : ((Option σ) →₀ ℕ) →+ ((σ → ℕ) × ℤ) where
  toFun m := (fun i => m (some i), m none)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Embed chart polynomials in the algebra with signed exponents at time. -/
noncomputable def polynomialMixed : MvPolynomial (Option σ) E →+* Mixed σ E :=
  AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex

/-- Embedding again in the full Laurent algebra agrees with the direct polynomial embedding. -/
theorem mixedToLaurent_polynomialMixed (g : MvPolynomial (Option σ) E) :
    mixedToLaurent (polynomialMixed g) = toLaurent g := by
  have h : mixedIndex.comp (polynomialMixedIndex (σ := σ)) = polynomialExponents (Option σ) := by
    ext m i
    cases i <;> rfl
  change (AddMonoidAlgebra.mapDomainRingHom E mixedIndex).comp
    (AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex) g = _
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp, h]
  rfl

variable [Fintype σ]

/-- Evaluation of embedded chart equations at their parameter and unit time values. -/
theorem mixedEval_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    mixedEval φ x t (polynomialMixed g) = eval₂Hom φ (fun i => i.elim (t : B) x) g := by
  have h : (mixedEval φ x t).comp polynomialMixed = eval₂Hom φ (fun i => i.elim (t : B) x) := by
    apply ringHom_ext
    · intro c
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex (.single 0 c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      simp [polynomialMixedIndex]
    · intro j
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex
        (.single (Finsupp.single j 1) 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      cases j with
      | none => simp [polynomialMixedIndex]
      | some j =>
        simp only [polynomialMixedIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, one_mul,
          Finsupp.single_apply, eval₂Hom_X', Option.elim_some]
        simp [apply_ite]
  exact DFunLike.congr_fun h g

/-- Shift ordinary chart coordinates by nilpotent variables while keeping signed time powers
in the coefficient ring, via the unit C(t). -/
noncomputable def shiftMixed (φ : E →+* B) (x : σ → B) (t : Bˣ) :
    Mixed σ E →+* MvPolynomial σ B :=
  mixedEval (C.comp φ) (fun i => C (x i) + X i) (Units.map C.toMonoidHom t)

/-- Its image in the truncated ring is the mixed evaluation at the nilpotent coordinates. -/
theorem mk_shiftMixed (d : ℕ) (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    JetRing.mk d (shiftMixed φ x t f) =
      mixedEval ((algebraMap B (JetRing.Carrier σ B d)).comp φ)
        (fun i => algebraMap B _ (x i) + JetRing.coord d i)
        (Units.map (algebraMap B _).toMonoidHom t) f := by
  rw [shiftMixed, mixedEval_map]
  congr 2

/-- The constant term of a shifted Laurent test is its branch evaluation. -/
theorem shiftMixed_constant (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    constantCoeff (shiftMixed φ x t f) = mixedEval φ x t f := by
  rw [shiftMixed, mixedEval_map]
  congr 2
  · ext c
    simp
  · funext i
    simp
  · apply Units.ext
    simp

/-- On the chart equations the mixed shift is the polynomial shift used for the Jacobian. -/
theorem shiftMixed_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    shiftMixed φ x t (polynomialMixed g) = JetRing.shiftChart φ (fun i => i.elim (t : B) x) g := by
  rw [shiftMixed, mixedEval_polynomialMixed]
  unfold JetRing.shiftChart
  congr 2
  funext i
  cases i <;> rfl

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveBoxPole.lean
section

/-! # Pole and bit bounds for the box tests of §10.2

Expand each ratio of a box monomial by the chart Jacobian at the actual DVR.
Its bounded eliminant controls the order even when a coordinate has a pole.
The finite-field basis scalar and the derivative of the regular deformation
parameter then give the same bound for the differential used in the pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- Expansion of the evaluated chart Jacobian determinant agrees with evaluating
that same determinant in the completion. -/
theorem map_chartJacobian_det {E K L σ : Type*} [Field E] [Field K] [Field L]
    [Fintype σ] [DecidableEq σ] (φ : E →+* K) (ρ : K →+* L) (t : K) (x : σ → K)
    (g : σ → MvPolynomial (Option σ) E) :
    ρ (chartJacobian φ (fun i => i.elim t x) g).det =
      (chartJacobian (ρ.comp φ) (fun i => i.elim (ρ t) (ρ ∘ x)) g).det := by
  rw [ρ.map_det]
  congr 1
  ext i j
  change ρ (MvPolynomial.eval₂Hom φ _ _) = MvPolynomial.eval₂Hom _ _ _
  rw [MvPolynomial.map_eval₂Hom]
  congr 2
  funext k
  cases k <;> rfl

set_option maxHeartbeats 1000000 in
/-- The pole bound for every concrete differential `b x^α t^j dt/J`
in the finite residue-pin basis, including negative time powers. -/
theorem box_test_pole_bound {E L σ β : Type*} [Field E] [Finite E] [Field L]
    [Algebra E L] [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L] [Fintype σ] [DecidableEq σ]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    [Algebra (ZMod p) E] (s : V) (hs : Irreducible s) (t : Lˣ)
    (ht : (t : L) = algebraMap (Polynomial E) L Polynomial.X) (h0 : (t : L) ∈ V.nonunits)
    (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      Polynomial.aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (C : ℕ) (hC : ∀ i, (R i).natDegree ≤ C) (g : σ → MvPolynomial (Option σ) E)
    (H D : ℕ) (B : Basis β (ZMod p) E)
    (hQ : ∀ e : {a : Exponent σ // InBox H a}, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      (∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D) ∧
      Q.eval₂ (algebraMap (Polynomial E) L)
        ((t : L) ^ (e.val none) * (∏ i, x i ^ (e.val (some i)).toNat) /
          (chartJacobian (algebraMap E L) (fun i => i.elim (t : L) x) g).det) = 0) :
    let ρ := branchLaurentExpansion p s hs L
    let φ := ρ.comp (algebraMap E L)
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun i => i.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det
    ∀ i : Index β σ H, -((D * C ^ Fintype.card σ : ℕ) : ℤ) ≤
      (evaluate φ (ρ ∘ x) τ (test B i) * (LaurentSeries.derivative (IsLocalRing.ResidueField V) (τ : LaurentSeries _) / J)).order := by
  let ρ := branchLaurentExpansion p s hs L
  let τ := Units.map ρ.toMonoidHom t
  let φ := ρ.comp (algebraMap E L)
  let J := (chartJacobian (algebraMap E L) (fun i => i.elim (t : L) x) g).det
  have fin := (finrank_le_of_bivariate_eliminants x R hgen hne hroot C hC).1
  have ht₀ := ht ▸ h0
  have hτ : 0 < (ρ (t : L)).order := by
    rw [ht]
    exact (completed_order_le_degree V p s hs ht₀).1
  dsimp only
  intro i
  obtain ⟨Q, hneQ, hD, hw⟩ := hQ i.2
  let w := (t : L) ^ (i.2.val none) * (∏ k, x k ^ (i.2.val (some k)).toNat) / J
  have hp := completed_eliminant_pole_bound V p s hs ht₀ x R hgen hne hroot C hC Q hneQ D hD w hw
  have h := order_bound_of_test_differential φ (B i.1) (ρ (t : L)) (ρ w) hτ _ hp
  rw [evaluate_test]
  change _ ≤ (φ (B i.1) * (↑(τ ^ i.2.val none) * ∏ k, ρ (x k) ^ (i.2.val (some k)).toNat) *
    (LaurentSeries.derivative (IsLocalRing.ResidueField V) (ρ (t : L)) / (chartJacobian φ _ g).det)).order
  have hJ : ρ J = (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det :=
    map_chartJacobian_det (algebraMap E L) ρ (t : L) x g
  rw [← hJ]
  have he : ρ w = (↑(τ ^ i.2.val none) * ∏ k, ρ (x k) ^ (i.2.val (some k)).toNat) / ρ J := by
    simp only [w, map_div₀, map_mul, map_zpow₀, map_prod, map_pow, Units.val_zpow_eq_zpow_val]
    rfl
  rw [he] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, J] using h

/-- The first extraction power used by the residue matrices takes at most the
sum of the bit bounds for the field, the parameter degree and all coordinate degrees. -/
theorem pin_power_bit_bound {q k D C h a b c : ℕ} (hk : k ≤ 2 ^ a) (hD : D ≤ 2 ^ b)
    (hC : C ≤ 2 ^ c) (hq : q ≤ k * max (D * C ^ h) 1) :
    Nat.clog 2 q ≤ a + b + c * h := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc, pow_add, pow_add, pow_mul]
  refine hq.trans (Nat.mul_le_mul hk (max_le ?_ ?_))
  · exact Nat.mul_le_mul hD (Nat.pow_le_pow_left hC _)
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueChartFormula.lean
section

/-!
# The complete-intersection Cartier formula

Lemma 10.2 computes the Cartier extraction at a branch from the chart equations
and the parameter Jacobian. The equations vanish on the branch, but the
individual chart parameters may have poles. The calculation uses finite jets
over the Laurent completion, so only the time coordinate is required to be a
unit and its derivative nonzero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open BranchJet CoordinateJets JetRing ResidueBox
open scoped BranchJet Classical

variable {E κ σ : Type*} [Field E] [Field κ] [Fintype σ] [DecidableEq σ]
  (p : ℕ) [Fact p.Prime] [CharP E p] [PerfectRing E p] [CharP κ p] [PerfectRing κ p]

/-- Lemma 10.2 for one Frobenius extraction in the full chart. -/
theorem branch_formula_prime (g : σ → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries κ)
    (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (hg : ∀ i, MvPolynomial.eval₂Hom φ (fun j => j.elim (t : LaurentSeries κ) x) (g i) = 0)
    (hJ : (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det ≠ 0)
    (ht : LaurentSeries.derivative κ (t : LaurentSeries κ) ≠ 0) (f : Mixed σ E) :
    let η₀ := LaurentSeries.derivative κ (t : LaurentSeries κ) /
      (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det
    ∃ z : Mixed σ E, mixedToLaurent z =
      ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ := by
  let F := LaurentSeries κ
  let B := BranchJet.Ring κ p
  let Q := Combined σ κ p
  let d := p-1
  let a (i : Option σ) : F := i.elim (t : F) x
  let J : F := (chartJacobian φ a g).det
  let dt : F := LaurentSeries.derivative κ (t : LaurentSeries κ)
  let ρ := algebraMap B Q
  let ψ : F →+* B := jet p
  let τ := Units.map ψ.toMonoidHom t
  let ε := delta p x (t : F)
  let H := (∏ i, polynomialMixed (g i) ^ d) * f
  have : ExpChar Q p := expChar_of_injective_ringHom (JetRing.algebraMap_injective d) p
  have htime : (↑(Units.map ρ.toMonoidHom τ) : Q) = algebraMap F Q (t : F) + ε none := by
    change ρ (ψ (t : F)) = algebraMap F Q (t : F) + ρ (ψ (t : F) - algebraMap F B (t : F))
    rw [map_sub, IsScalarTower.algebraMap_eq F B Q]
    change _ = ρ _ + (_ - ρ _)
    abel
  obtain ⟨z, hz, htval⟩ := ambient_top_jet p 1 φ x t (Units.map ρ.toMonoidHom τ) ε htime
    (fun i => by simpa using delta_pow p x (t : F) i) (chartTop p (t : F))
    (fun b hb => by simpa using chartTop_monomial p x (t : F) ht b (by simpa using hb)) H
  refine ⟨z, ?_, ?_⟩
  · simpa only [H, equationProduct, map_mul, map_prod, map_pow, mixedToLaurent_polynomialMixed,
      pow_one, mul_comm] using hz
  have hφ : (algebraMap F Q).comp φ = ρ.comp (ψ.comp φ) := by
    rw [IsScalarTower.algebraMap_eq F B Q, jet_comp_of_perfect p φ]
    rfl
  have hx (i : σ) : algebraMap F Q (x i) + ε (some i) = ρ (ψ (x i)) + coord d i := by
    change algebraMap F Q (x i) + (ρ (ψ (x i) - algebraMap F B (x i)) + coord d i) = _
    rw [IsScalarTower.algebraMap_eq F B Q, map_sub]
    change ρ _ + (ρ _ - ρ _ + _) = _
    abel
  rw [hφ, show (fun i => algebraMap F Q (x i) + ε (some i)) =
      (fun i => ρ (ψ (x i)) + coord d i) from funext hx, ← mk_shiftMixed] at htval
  let f' := shiftMixed (ψ.comp φ) (ψ ∘ x) τ f
  have ha : (fun j : Option σ => j.elim (τ : B) (ψ ∘ x)) = ψ ∘ a := by
    funext j
    cases j <;> rfl
  have hrows : JetRing.top d (mk d (shiftMixed (ψ.comp φ) (ψ ∘ x) τ H)) =
      ψ (J ^ d) * ψ (mixedEval φ x t f) := by
    simp only [H, map_mul, map_prod, map_pow, shiftMixed_polynomialMixed, ha]
    have h := top_shiftChart_product p 1 φ ψ a g hg f'
    rw [pow_one] at h
    rw [h, shiftMixed_constant]
    exact congrArg₂ (· * ·) (map_pow ψ J d) (mixedEval_map φ ψ x t f).symm
  change (dt ^ p)⁻¹ * BranchJet.top p
    (JetRing.top d (mk d (shiftMixed (ψ.comp φ) (ψ ∘ x) τ H)) * ψ dt) =
    (mixedEval φ x t z) ^ p ^ 1 at htval
  rw [hrows, jacobian_weight p J _ dt hJ, pow_one] at htval
  have he := (frobenius F p).injective htval
  change J / dt * cartier p 1 (mixedEval φ x t f * (dt / J)) = mixedEval φ x t z at he
  change cartier p 1 (mixedEval φ x t f * (dt / J)) = mixedEval φ x t z * (dt / J)
  rw [← he]
  field_simp [show J ≠ 0 from hJ, show dt ≠ 0 from ht]

/-- Lemma 10.2 for every Frobenius power, with the chart Jacobian and actual
Laurent-series Cartier operator. -/
theorem branch_cartier_formula (g : σ → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries κ)
    (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (hg : ∀ i, MvPolynomial.eval₂Hom φ (fun j => j.elim (t : LaurentSeries κ) x) (g i) = 0)
    (hJ : (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det ≠ 0)
    (ht : LaurentSeries.derivative κ (t : LaurentSeries κ) ≠ 0) (u : ℕ) (f : Mixed σ E) :
    let η₀ := LaurentSeries.derivative κ (t : LaurentSeries κ) /
      (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det
    ∃ z : Mixed σ E, mixedToLaurent z =
      ambientCartier p u (mixedToLaurent f * equationProduct (p ^ u) g) ∧
      cartier p u (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ :=
  branch_formula_iterate p g φ x t _ (branch_formula_prime p g φ x t hg hJ ht) u f

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueSeparableParameter.lean
section

/-!
# Nonvanishing of the branch parameter differential

The chart equations express all parameter derivatives in terms of the time
derivative. If the latter vanished, every element of the function field
generated by the chart would have zero derivative. The uniformizer has
derivative one in its own Laurent expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open BranchJet MvPolynomial JetRing
open scoped BranchJet Matrix

variable {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

omit [Fact p.Prime] [CharP κ p] [PerfectRing κ p] in
private theorem jet_eq_coeff {f h : Polynomial (LaurentSeries κ)} (i : ℕ) (hi : i < p)
    (he : AdjoinRoot.mk (Polynomial.X ^ p) f = AdjoinRoot.mk (Polynomial.X ^ p) h) :
    f.coeff i = h.coeff i := by
  obtain ⟨k, hk⟩ := AdjoinRoot.mk_eq_mk.mp he
  have hd := congrArg (fun a : Polynomial (LaurentSeries κ) => a.coeff i) hk
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right hi.not_ge, sub_eq_zero]
    using hd

private theorem jet_constant (A : LaurentSeries κ) : (jetPolynomial p 1 A).coeff 0 = A := by
  have h := eval_jetPolynomial p 1 (RingHom.id (LaurentSeries κ)) 0
    (by simp [zero_pow (Fact.out : p.Prime).ne_zero]) A
  rw [taylorJet_zero] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact h

include p in
/-- The ordinary product rule on Laurent series follows from the first coefficient
of their multiplicative Taylor jets, including in characteristic two. -/
theorem branch_derivative_mul (A B : LaurentSeries κ) :
    LaurentSeries.derivative κ (A*B) =
      A * LaurentSeries.derivative κ B + LaurentSeries.derivative κ A * B := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := jet_eq_coeff p 1 hp (show AdjoinRoot.mk (Polynomial.X ^ p) (jetPolynomial p 1 (A*B)) =
      AdjoinRoot.mk _ (jetPolynomial p 1 A * jetPolynomial p 1 B) by
    rw [← jet_eq_mk, map_mul, map_mul, ← jet_eq_mk, ← jet_eq_mk])
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map] at h
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change (jetPolynomial p 1 (A*B)).coeff 1 = (jetPolynomial p 1 A).coeff 0 *
    (jetPolynomial p 1 B).coeff 1 + (jetPolynomial p 1 A).coeff 1 *
    (jetPolynomial p 1 B).coeff 0 at h
  simpa only [jet_constant, jetPolynomial_coeff_one p 1 (by decide)] using h

omit [PerfectRing κ p] in
/-- The Laurent derivative annihilates scalars from every perfect coefficient field. -/
theorem branch_derivative_scalar {E : Type*} [Field E] [ExpChar E p] [PerfectRing E p]
    (φ : E →+* LaurentSeries κ) (c : E) : LaurentSeries.derivative κ (φ c) = 0 := by
  obtain ⟨b, hb⟩ := surjective_frobenius E p c
  change b ^ p = c at hb
  rw [← hb, map_pow]
  simpa using laurentDerivative_term (K := κ) p 1 (by decide) 0 (φ b)

variable {E σ : Type*} [Field E] [CharP E p] [PerfectRing E p] [Fintype σ]

include p in
private theorem chart_chain_rule (φ : E →+* LaurentSeries κ) (a : σ → LaurentSeries κ)
    (g : MvPolynomial σ E) :
    LaurentSeries.derivative κ (eval₂Hom φ a g) =
      ∑ i, eval₂Hom φ a (pderiv i g) * LaurentSeries.derivative κ (a i) := by
  classical
  have hX (j : σ) : (∑ i, eval₂Hom φ a (pderiv i (X j)) * LaurentSeries.derivative κ (a i)) =
      LaurentSeries.derivative κ (a j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [pderiv_X_of_ne hi.symm]
    · simp
  induction g using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C, branch_derivative_scalar p, pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
  | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    simp only [pderiv_mul, map_add, map_mul, eval₂Hom_X', branch_derivative_mul p, hf,
      add_mul, Finset.sum_add_distrib]
    have hleft : (∑ i, (eval₂Hom φ a (pderiv i f) * a j) * LaurentSeries.derivative κ (a i)) =
        (∑ i, eval₂Hom φ a (pderiv i f) * LaurentSeries.derivative κ (a i)) * a j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hleft, show (∑ i, ((eval₂Hom φ a) f * (eval₂Hom φ a) ((pderiv i) (X j))) *
        LaurentSeries.derivative κ (a i)) = (eval₂Hom φ a) f *
        (∑ i, (eval₂Hom φ a) ((pderiv i) (X j)) * LaurentSeries.derivative κ (a i)) by
      simp only [mul_assoc, Finset.mul_sum], hX, add_comm]

include p in
/-- In a function field generated by the chart coordinates, a nonsingular parameter
Jacobian forces the time derivative to be nonzero in the completion. -/
theorem branch_parameter_derivative_ne_zero {K : Type*} [Field K] [Algebra E K]
    [DecidableEq σ] (ρ : K →+* LaurentSeries κ) (x : σ → K) (t : K)
    (hgen : IntermediateField.adjoin E (insert t (Set.range x)) = ⊤)
    (hπ : parameter κ ∈ Set.range ρ) (g : σ → MvPolynomial (Option σ) E)
    (hg : ∀ i, eval₂Hom (ρ.comp (algebraMap E K)) (fun j => j.elim (ρ t) (ρ ∘ x)) (g i) = 0)
    (hJ : (chartJacobian (ρ.comp (algebraMap E K)) (fun j => j.elim (ρ t) (ρ ∘ x)) g).det ≠ 0) :
    LaurentSeries.derivative κ (ρ t) ≠ 0 := by
  intro hzero
  let D := LaurentSeries.derivative κ (V := κ)
  let φ := ρ.comp (algebraMap E K)
  let a (j : Option σ) := j.elim (ρ t) (ρ ∘ x)
  let M := chartJacobian φ a g
  have hM : M *ᵥ (fun i => D (ρ (x i))) = 0 := by
    funext i
    have h := chart_chain_rule p φ a (g i)
    rw [hg, map_zero, Fintype.sum_option] at h
    simpa [M, a, chartJacobian, Matrix.mulVec, dotProduct, D, hzero] using h.symm
  have hdx : ∀ i, D (ρ (x i)) = 0 := by
    have h := Matrix.mulVec_injective_of_det_ne_zero hJ (hM.trans (Matrix.mulVec_zero M).symm)
    exact fun i => congrFun h i
  have hall (w : K) : D (ρ w) = 0 := by
    have hw : w ∈ IntermediateField.adjoin E (insert t (Set.range x)) := by simp [hgen]
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw => rcases hw with rfl | ⟨i, rfl⟩ <;> first | exact hzero | exact hdx _
    | algebraMap c => exact branch_derivative_scalar p φ c
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, zero_add]
    | inv w _ hw =>
      by_cases hw0 : w = 0
      · simp [hw0]
      have h := branch_derivative_mul p (ρ w) (ρ w⁻¹)
      rw [← map_mul, mul_inv_cancel₀ hw0, map_one,
        show D 1 = 0 from by simpa [D] using branch_derivative_scalar p φ 1, hw, zero_mul, add_zero]
        at h
      exact (mul_eq_zero.mp h.symm).resolve_left ((map_ne_zero ρ).mpr hw0)
    | mul v w _ _ hv hw => rw [map_mul, branch_derivative_mul p, hv, hw, zero_mul, mul_zero, add_zero]
  obtain ⟨π, hπ⟩ := hπ
  have h := hall π
  rw [hπ] at h
  simp [D, parameter, LaurentSeries.derivative_apply] at h

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResiduePinsBranch.lean
section

/-! # Residue pins on the nonsingular parameter branch

The complete-intersection Cartier calculation and the trace-one approximation now
supply the analytic inputs to Lemma 10.1 on the actual completed discrete valuation ring.
The size of the Frobenius power is controlled by the pole budget of the finite tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {σ β O E K : Type*} [Fintype σ] [DecidableEq σ] [Fintype β]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field E] [Fintype E] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  [CharP E p] [Algebra (ZMod p) E]

/-- The residue field of the completed branch carries the prime-field scalar action. -/
noncomputable local instance branchPrimeAlgebra : Algebra (ZMod p) (ResidueField O) :=
  ZMod.algebra _ _

/-- Lemma 10.1's nonzero pin and matrix action on the branch of §9. The branch generates
the function field, the parameter has positive order, the chart equations vanish, and the
Jacobian is nonsingular. The uniformizer proves that the parameter differential is nonzero. A single choice of power works for all
degree-bounded regular input polynomials with prime-field special value. -/
theorem branch_residue_pins (π : O) (hπ : Irreducible π) (x : σ → K) (t : Kˣ)
    (hgen : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤)
    (B : Basis β (ZMod p) E) (L D : ℕ) (g : σ → MvPolynomial (Option σ) E) :
    let ρ := branchLaurentExpansion p π hπ K
    let φ := ρ.comp (algebraMap E K)
    let v := ρ ∘ x
    let τ := Units.map ρ.toMonoidHom t
    let y := fun i : Option σ => i.elim (τ : LaurentSeries (ResidueField O)) v
    let J := (chartJacobian φ y g).det
    let dt := LaurentSeries.derivative (ResidueField O) (τ : LaurentSeries (ResidueField O))
    let η₀ := dt / J
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ v τ η₀)
    0 < (ρ (t : K)).order →
    (∀ i, MvPolynomial.eval₂Hom φ y (g i) = 0) →
    J ≠ 0 →
    (∀ i : Index β σ H, -(D : ℤ) ≤ (evaluate φ v τ (test B i) * η₀).order) →
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ A : MvPolynomial σ E, A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ v A).order →
        (MvPolynomial.eval₂ φ v A).coeff 0 = algebraMap (ZMod p) (ResidueField O) z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  intro ρ φ v τ y J dt η₀ H Ω ht hg hJ hpole
  have hparam : parameter (ResidueField O) ∈ Set.range ρ :=
    ⟨algebraMap O K π, branchLaurentExpansion_uniformizer p π hπ K⟩
  have hdt : dt ≠ 0 := branch_parameter_derivative_ne_zero p ρ x (t : K) hgen hparam g hg hJ
  apply residue_pins_of_branch p φ v τ η₀ B L D g _ _ hpole
  · intro u _
    exact pin_compatibility_iterate p g φ v τ η₀ (branch_formula_prime p g φ v τ hg hJ hdt) u
  · exact exists_trace_one_mixed p π hπ x t hgen ht η₀ (div_ne_zero hdt hJ)

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Complex.Circle
import OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic
import OAI.Computability.BorderVNP.BranchIncidenceCount
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Size
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nullstellensatz
import OAI.Computability.VPVNP.QueryProgram
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.VPVNP.LinearNormalizationDirection
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.BigOperators.Fin

-- OAI/Computability/BorderVNP/CoverFrameCoordinates.lean
section

/-! # Position and fiber coordinates for real special-linear frames

The standard section of the action at `I` has positive diagonal. The remaining matrix
fixes `I` and is precisely a unit complex rotation. This circle is the double cover of the
physical unit tangent circle; a fiber parameter `w` rotates a tangent vector by `w²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix UpperHalfPlane

/-- Standard orthogonal matrices fixing `I` in the upper half plane. -/
noncomputable def spin (w : Circle) : SL :=
  ⟨!![(w : ℂ).re, (w : ℂ).im; -(w : ℂ).im, (w : ℂ).re], by
    simpa [Matrix.det_fin_two, Complex.normSq_apply] using w.normSq_coe⟩

/-- Multiplication on the rotation circle agrees with multiplication of its frame matrices. -/
theorem spin_mul (a b : Circle) : spin (a*b) = spin a * spin b := by
  apply Subtype.ext
  change (spin (a*b) : Mat) = (spin a : Mat) * (spin b : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- A point in the rotation fiber fixes `I`. -/
theorem spin_fixes_I (w : Circle) : spin w • I = I := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero (spin w) I)]
  simp [spin]
  ring_nf
  simp

/-- The stabilizer equation over the complex numbers determines both diagonal and
both off-diagonal entries of the matrix. -/
private theorem stabilizer_entries (g : SL) (h : g • I = I) :
    g 1 1 = g 0 0 ∧ g 1 0 = -g 0 1 := by
  have he := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero g I)] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  constructor <;> linarith

/-- Recover the unit complex number from a matrix in the stabilizer. -/
noncomputable def spinOf (g : SL) (hg : g • I = I) : Circle :=
  ⟨⟨g 0 0, g 0 1⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    have h := g.property
    rw [Matrix.det_fin_two] at h
    obtain ⟨hd,hc⟩ := stabilizer_entries g hg
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at h
    rw [hd,hc] at h
    have hs : Complex.normSq (⟨g 0 0, g 0 1⟩ : ℂ) = 1 := by simpa [Complex.normSq_apply] using h
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith [norm_nonneg (⟨g 0 0, g 0 1⟩ : ℂ)]⟩

/-- Extracting the circle coordinate and forming its matrix recovers the stabilizer element. -/
theorem spin_spinOf (g : SL) (hg : g • I = I) : spin (spinOf g hg) = g := by
  obtain ⟨hd,hc⟩ := stabilizer_entries g hg
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, spinOf, hc, hd]

/-- Removing the section from a frame leaves an element of the rotation stabilizer. -/
theorem section_residual_fixes (g : SL) : ((g • I).toSL2R⁻¹ * g) • I = I := by
  rw [mul_smul, inv_smul_eq_iff, toSL2R_smul_I]

/-- Fiber parameter of a real frame, relative to the canonical positive-diagonal section. -/
noncomputable def spinCoordinate (g : SL) : Circle :=
  spinOf ((g • I).toSL2R⁻¹ * g) (section_residual_fixes g)

/-- Reconstruction of a frame from its position and fiber parameter. -/
theorem section_mul_spinCoordinate (g : SL) : (g • I).toSL2R * spin (spinCoordinate g) = g := by
  rw [spinCoordinate, spin_spinOf, mul_inv_cancel_left]

/-- Recovering the fiber parameter is continuous. -/
theorem continuous_spinCoordinate : Continuous spinCoordinate := by
  have h : Continuous fun g : SL => (g • I).toSL2R⁻¹ * g :=
    (continuous_toSL2R.comp (continuous_id.smul continuous_const)).inv.mul continuous_id
  apply Continuous.subtype_mk
  have hm : Continuous fun g : SL => (⟨g 0 0, g 0 1⟩ : ℂ) := by
    have he (g : SL) : (⟨g 0 0, g 0 1⟩ : ℂ) = ↑(g 0 0) + ↑(g 0 1) * Complex.I := by
      apply Complex.ext <;> simp
    simp_rw [he]
    fun_prop
  exact hm.comp h

/-- Continuity of the frame matrix of a unit complex rotation. -/
theorem continuous_spin : Continuous spin := by
  apply Continuous.subtype_mk
  change Continuous fun z : Circle => !![(z : ℂ).re,(z : ℂ).im;-(z : ℂ).im,(z : ℂ).re]
  fun_prop

/-- The real frame group splits as position and a circular fiber. -/
noncomputable def frameCoordinates : SL ≃ₜ ℍ × Circle where
  toFun g := (g • I, spinCoordinate g)
  invFun p := p.1.toSL2R * spin p.2
  left_inv := section_mul_spinCoordinate
  right_inv p := by
    have h : (p.1.toSL2R * spin p.2) • I = p.1 := by rw [mul_smul, spin_fixes_I, toSL2R_smul_I]
    apply Prod.ext h
    apply Circle.coe_injective
    change (spinCoordinate (p.1.toSL2R * spin p.2) : ℂ) = _
    change (⟨(((_ • I).toSL2R)⁻¹ * (p.1.toSL2R * spin p.2)) 0 0,
      (((_ • I).toSL2R)⁻¹ * (p.1.toSL2R * spin p.2)) 0 1⟩ : ℂ) = _
    rw [h, inv_mul_cancel_left]
    rfl
  continuous_toFun := (continuous_id.smul continuous_const).prodMk continuous_spinCoordinate
  continuous_invFun := (continuous_toSL2R.comp continuous_fst).mul (continuous_spin.comp continuous_snd)

/-- Left translation in frame coordinates changes the base point by the Möbius action
and rotates its circle fiber by a factor depending only on the old base point. -/
theorem translate_frameCoordinates (g : SL) (p : ℍ × Circle) :
    frameCoordinates (g * frameCoordinates.symm p) =
      (g • p.1, spinCoordinate (g * p.1.toSL2R) * p.2) := by
  apply frameCoordinates.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change g * (p.1.toSL2R * spin p.2) = (g • p.1).toSL2R * spin (_ * _)
  rw [spin_mul, ← mul_assoc, ← mul_assoc]
  have h := section_mul_spinCoordinate (g*p.1.toSL2R)
  rw [mul_smul, toSL2R_smul_I] at h
  rw [h]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochFrameTransport.lean
section

/-!
# Transport of both endpoints by an actual arithmetic frame motion

The Cayley coordinate turns the rotation subgroup fixing `I` into ordinary
multiplication by the square of its circle parameter. In the spatial
hyperboloid chart this rotates the entire unit-speed geodesic, including
both endpoints. Thus finite frame mixing applies to the directions of
the actual oriented segments in the product host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane
open scoped ComplexConjugate

private noncomputable def diskCoord (z : UpperHalfPlane) : ℂ :=
  ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)

private theorem disk_den_ne (z : UpperHalfPlane) : (z : ℂ) + Complex.I ≠ 0 := by
  intro hz
  have h := congrArg Complex.im hz
  simp at h
  linarith only [h,z.im_pos]

private theorem disk_injective : Function.Injective diskCoord := by
  intro x y he
  unfold diskCoord at he
  have h := (div_eq_div_iff (disk_den_ne x) (disk_den_ne y)).mp he
  apply UpperHalfPlane.ext
  have h' : ((x : ℂ) - y) * (2 * Complex.I) = 0 := by linear_combination h
  exact sub_eq_zero.mp (mul_eq_zero.mp h' |>.resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero))

private theorem disk_tangentChart (v : ℂ) :
    diskCoord (tangentChart v) = -Complex.I * v / ((timeCoord v : ℂ) + 1) := by
  let t := timeCoord v
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : (t : ℂ)+1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have htsq : t^2 = 1+v.re^2+v.im^2 := Real.sq_sqrt (by positivity)
  have hd : t-v.im ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at htsq
    nlinarith only [htsq,sq_nonneg v.re]
  unfold diskCoord
  apply (div_eq_div_iff (disk_den_ne _) ht1).mpr
  change ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ) - Complex.I) * (t+1) =
    -Complex.I * v * ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ)+Complex.I)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> field_simp <;>
    nlinarith only [htsq]

private theorem disk_spin (w : Circle) (z : UpperHalfPlane) :
    diskCoord (spin w • z) = (w : ℂ)^2 * diskCoord z := by
  let a : ℂ := ((w : ℂ).re : ℝ)
  let b : ℂ := ((w : ℂ).im : ℝ)
  let n := a*(z : ℂ)+b
  let d := -b*(z : ℂ)+a
  have hden : d ≠ 0 := by
    have h := denom_ne_zero (spin w) z
    change ((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ) ≠ 0 at h
    simpa only [Complex.ofReal_neg] using h
  have hsm : ((spin w • z : UpperHalfPlane) : ℂ) = n/d := by
    rw [coe_specialLinearGroup_apply]
    change (((w : ℂ).re : ℂ) * (z : ℂ) + ((w : ℂ).im : ℂ)) /
      (((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ)) = _
    rw [Complex.ofReal_neg]
  have hplus : n+Complex.I*d = conj (w : ℂ) * ((z:ℂ)+Complex.I) := by
    have hw : conj (w : ℂ) = a-Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hminus : n-Complex.I*d = (w:ℂ)*((z:ℂ)-Complex.I) := by
    have hw : (w : ℂ) = a+Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hunit : (w:ℂ) * conj (w:ℂ) = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; norm_num
  unfold diskCoord
  rw [hsm, div_sub' hden, mul_comm d Complex.I, div_add' n Complex.I d hden, div_div_div_cancel_right₀ hden, hplus,hminus]
  have hn : conj (w:ℂ) ≠ 0 := by intro he; simp [he] at hunit
  rw [mul_div_mul_comm]
  congr 1
  apply (div_eq_iff hn).mpr
  linear_combination -(w:ℂ) * hunit

private theorem timeCoord_eq_norm (v : ℂ) : timeCoord v = Real.sqrt (1+‖v‖^2) := by
  simp only [timeCoord,Complex.sq_norm,Complex.normSq_apply]
  congr 1
  ring

/-- The spin coordinate acts by its square on the whole unit-speed geodesic. -/
theorem spin_tangentLine (w : Circle) (u : ℂ) (t : ℝ) :
    spin w • tangentLine u t = tangentLine ((w:ℂ)^2 * u) t := by
  apply disk_injective
  rw [disk_spin, tangentLine, tangentLine,disk_tangentChart,disk_tangentChart]
  have hv : Real.sinh t • ((w:ℂ)^2 * u) = (w:ℂ)^2 * (Real.sinh t • u) := by
    rw [Complex.real_smul,Complex.real_smul]; ring
  rw [hv,timeCoord_eq_norm,timeCoord_eq_norm,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
  ring

/-- The standard frame section gives exactly the affine center shift of the
hyperboloid chart. -/
theorem section_smul_eq_shiftFactor (c z : UpperHalfPlane) : c.toSL2R • z = shiftFactor c z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have hn : (Real.sqrt c.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr c.im_pos).ne'
  rw [shiftFactor, coe_vadd, coe_pos_real_smul, Complex.real_smul]
  change (((Real.sqrt c.im : ℝ) : ℂ)*(z : ℂ) + ((c.re / Real.sqrt c.im : ℝ) : ℂ)) /
    (((0:ℝ) : ℂ)*(z : ℂ) + ((1 / Real.sqrt c.im : ℝ) : ℂ)) = _
  rw [Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_one]
  field_simp
  have hsq : (Real.sqrt c.im : ℂ)^2 = (c.im : ℂ) := by exact_mod_cast Real.sq_sqrt c.im_pos.le
  linear_combination (z : ℂ) * hsq

/-- Applying a whole-network motion to a framed geodesic translates its
center and rotates its tangent direction by the same physical fiber action
that appears in the Haar angle law. -/
theorem frame_smul_tangentLine (g : SL) (u : ℂ) (t : ℝ) :
    g • tangentLine u t = shiftFactor (g • I) (tangentLine (((spinCoordinate g : Circle) : ℂ)^2*u) t) := by
  calc
    _ = ((g • I).toSL2R * spin (spinCoordinate g)) • tangentLine u t := by rw [section_mul_spinCoordinate]
    _ = _ := by rw [mul_smul, spin_tangentLine, section_smul_eq_shiftFactor]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchGrid.lean
section

/-! # Grids for the choices in Proposition 9.2

The coefficients of the excluded hypersurface can lie in a larger field than the grid.
In particular, the last hypersurface in the slicing construction has rational-function
coefficients while the grid consists of constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset MvPolynomial

/-- A nonzero polynomial has a nonzero value on a grid of side greater than its degree. -/
theorem exists_grid_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R] {h : ℕ}
    {P : MvPolynomial (Fin h) R} (hP : P ≠ 0) (S : Finset R) (hS : P.totalDegree < S.card) :
    ∃ x : Fin h → R, (∀ i, x i ∈ S) ∧ eval x P ≠ 0 := by
  classical
  by_contra! hvan
  have hfilter : (Fintype.piFinset fun _ : Fin h ↦ S).filter (fun x ↦ eval x P = 0) =
      Fintype.piFinset fun _ : Fin h ↦ S := by
    apply filter_true_of_mem
    intro x hx
    exact hvan x (Fintype.mem_piFinset.mp hx)
  have hz := schwartz_zippel_totalDegree hP S
  rw [hfilter, Fintype.card_piFinset] at hz
  have hc : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.zero_lt_of_lt hS
  have hn : (S.card : ℚ≥0) ^ h ≠ 0 := pow_ne_zero _ hc.ne'
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    div_self hn] at hz
  have := (le_div_iff₀ hc).mp hz
  norm_cast at this
  omega

/-- One constant tuple avoids all the specified hypersurfaces simultaneously, including
hypersurfaces with coefficients in an extension of the finite field of constants. -/
theorem exists_constants_avoiding {E R : Type*} [Field E] [Fintype E] [Field R]
    (ι : E →+* R) {h k : ℕ} (P : Fin k → MvPolynomial (Fin h) R) (hne : ∀ j, P j ≠ 0)
    (hsize : (∑ j, (P j).totalDegree) < Fintype.card E) :
    ∃ x : Fin h → E, ∀ j, eval (ι ∘ x) (P j) ≠ 0 := by
  classical
  let S := Finset.univ.map ⟨ι, ι.injective⟩
  let Q := ∏ j, P j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j
  have hdeg : Q.totalDegree < S.card := by
    apply lt_of_le_of_lt (MvPolynomial.totalDegree_finsetProd ..)
    simpa [S] using hsize
  obtain ⟨y, hy, hyQ⟩ := exists_grid_eval_ne_zero hQ S hdeg
  have hy' : ∀ i, ∃ a : E, ι a = y i := by
    intro i
    simpa [S] using hy i
  choose x hx using hy'
  refine ⟨x, fun j ↦ ?_⟩
  have he : ι ∘ x = y := funext hx
  rw [he]
  rw [show Q = ∏ j, P j from rfl, map_prod, Finset.prod_ne_zero_iff] at hyQ
  exact hyQ j (mem_univ j)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchMixtureSelection.lean
section

/-!
# Choosing all weighted slices at once

For each possible highest nonzero coefficient of the weighted equations and each
graph coordinate, an incidence relation gives a nonzero equation in that coordinate
and the slice scalars. One nonzero coefficient of each such equation suffices: away
from its zeros every coordinate has only finitely many choices. This produces a finite
intersection with precisely as many slices as there are parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {E K I S : Type*} [Field E] [Fintype E] [Field K] [Fintype I] [Fintype S] {h : ℕ}

/-- Choose a grid point at which all the relations retain a nonzero univariate
coefficient. The resulting coordinate-root conditions allow only finitely many
graph points in each stratum. -/
theorem finite_coordinate_strata (embed : E →+* K) (W : S → I → MvPolynomial (Fin (h+1)) K)
    (D : ℕ) (hne : ∀ r i, W r i ≠ 0) (hdeg : ∀ r i, (W r i).totalDegree ≤ D)
    (hsize : Fintype.card S * Fintype.card I * D < Fintype.card E) :
    ∃ a : Fin h → E, (⋃ r : S, {v : I → K |
      ∀ i, eval (Fin.cons (v i) (embed ∘ a)) (W r i) = 0}).Finite := by
  classical
  let U (j : S × I) := finSuccEquiv K h (W j.1 j.2)
  have hU (j) : U j ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv K h).injective).mpr (hne j.1 j.2)
  let c (j : S × I) := (U j).leadingCoeff
  have hc (j) : c j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hU j)
  have hd (j) : (c j).totalDegree ≤ D := by
    have hj := totalDegree_coeff_finSuccEquiv_add_le (W j.1 j.2) (U j).natDegree (hc j)
    exact (Nat.le_add_right _ _).trans (hj.trans (hdeg ..))
  let en := (Fintype.equivFin (S × I)).symm
  have hs : (∑ j, (c (en j)).totalDegree) < Fintype.card E := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => hd (en j)))
    simpa [Fintype.card_prod] using hsize
  obtain ⟨a, ha⟩ := exists_constants_avoiding embed (fun j => c (en j)) (fun j => hc _) hs
  refine ⟨a, Set.finite_iUnion fun r => ?_⟩
  let Q (i : I) := Polynomial.map (eval (embed ∘ a)) (U (r,i))
  have hQ (i) : Q i ≠ 0 := by
    intro hz
    have he := congrArg (fun P : Polynomial K => P.coeff (U (r,i)).natDegree) hz
    apply ha (en.symm (r,i))
    rw [en.apply_symm_apply]
    change eval (embed ∘ a) ((U (r,i)).coeff (U (r,i)).natDegree) = 0
    simpa only [Q, Polynomial.coeff_map, Polynomial.coeff_zero] using he
  let roots (i : I) := {x : K | (Q i).IsRoot x}
  have (i : I) : Finite (roots i) := Set.finite_coe_iff.mpr <| Polynomial.finite_setOfPred_isRoot (hQ i)
  let V := {v : I → K | ∀ i, eval (Fin.cons (v i) (embed ∘ a)) (W r i) = 0}
  let f (v : V) (i : I) : roots i :=
    ⟨v.val i, by change (Q i).eval (v.val i) = 0; simpa only [eval_eq_eval_mv_eval'] using v.prop i⟩
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective f (fun v w e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))

omit [Fintype I] in
/-- At a point outside the base fiber, the weighted polynomial has a unique
positive top degree whenever the selected scalar tuple consists of roots.
Truncating there gives exactly the equations used by the incidence algebra. -/
theorem top_stratum_of_roots {B : ℕ} (F : Polynomial (MvPolynomial I K)) (v : I → K)
    (a : Fin h → K) (hh : 0 < h) (hF : F.natDegree ≤ B)
    (hv : F.map (eval v) ≠ 0) (hroot : ∀ j, (F.map (eval v)).eval (a j) = 0) :
    ∃ r : Fin B, eval v (F.coeff (r.val+1)) ≠ 0 ∧
      ∀ j, eval v (F.coeff (r.val+1)) * (a j)^(r.val+1) +
        ∑ i : Fin (r.val+1), eval v (F.coeff i.val) * (a j)^i.val = 0 := by
  let P := F.map (eval v)
  have hpos : P.natDegree ≠ 0 := by
    intro hz
    have h := hroot ⟨0, hh⟩
    change P.eval _ = 0 at h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.eval_C] at h
    exact hv ((Polynomial.eq_C_of_natDegree_eq_zero hz).trans (by simp [h]))
  have hle : P.natDegree ≤ B := (Polynomial.natDegree_map_le ..).trans hF
  let r : Fin B := ⟨P.natDegree-1, by omega⟩
  have he : r.val+1 = P.natDegree := by dsimp [r]; omega
  refine ⟨r, ?_, fun j => ?_⟩
  · rw [he, ← Polynomial.coeff_map]
    exact Polynomial.leadingCoeff_ne_zero.mpr hv
  · have hz := hroot j
    change P.eval (a j) = 0 at hz
    rw [Polynomial.eval_eq_sum_range, ← he, Finset.sum_range_succ] at hz
    rw [← Fin.sum_univ_eq_sum_range] at hz
    simpa only [P, Polynomial.coeff_map, add_comm] using hz

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchSlice.lean
section

/-! # The weighted slices of Proposition 9.2

The coefficient of the digit exponent records an original output equation, and the
higher powers record the affine hyperplanes. The dense output coordinates need not be
supplied to the evaluator: one evaluation of the table and one stored offset suffice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset

/-- Exponent of the output coordinate with multiindex `ν` in base `b`. -/
def digitExponent {k : ℕ} (b : ℕ) (ν : Fin k → ℕ) : ℕ := Nat.ofDigits b (List.ofFn ν)

/-- The digit encoding is the exponent produced by Kronecker substitution. -/
theorem digitExponent_eq_sum {k b : ℕ} (ν : Fin k → ℕ) :
    digitExponent b ν = ∑ i, b ^ i.val * ν i := by
  induction k with
  | zero => simp [digitExponent]
  | succ k ih =>
    rw [digitExponent, List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
    rw [← digitExponent, ih, Finset.mul_sum]
    simp [pow_succ', mul_assoc]

/-- Each digit string of length `k` gives an exponent below `b^k`. -/
theorem digitExponent_lt {k b : ℕ} (hb : 1 < b) {ν : Fin k → ℕ} (hν : ∀ i, ν i < b) :
    digitExponent b ν < b ^ k := by
  have hd : ∀ v ∈ List.ofFn ν, v < b := by simpa using hν
  simpa [digitExponent] using Nat.ofDigits_lt_base_pow_length hb hd

/-- Distinct bounded multiindices have distinct slice exponents, also with leading zero digits. -/
theorem digitExponent_inj {k b : ℕ} (hb : 1 < b) {ν μ : Fin k → ℕ}
    (hν : ∀ i, ν i < b) (hμ : ∀ i, μ i < b) (he : digitExponent b ν = digitExponent b μ) :
    ν = μ :=
  List.ofFn_inj.mp <| Nat.ofDigits_inj_of_len_eq hb (by simp)
    (by simpa using hν) (by simpa using hμ) he

/-- One-variable slice through the output residuals `p` and affine constraints `ℓ`. -/
noncomputable def slicePolynomial {R : Type*} [CommRing R] {k s : ℕ} (b : ℕ)
    (p : MvPolynomial (Fin k) R) (ℓ : Fin s → R) : Polynomial R :=
  (∑ ν ∈ p.support, Polynomial.monomial (digitExponent b ν) (p.coeff ν)) +
    ∑ j, Polynomial.monomial (b ^ k + (j.val + 1)) (ℓ j)

private theorem support_lt {R : Type*} [CommRing R] {k b : ℕ}
    {p : MvPolynomial (Fin k) R} (hd : p.totalDegree < b) {ν : Fin k →₀ ℕ}
    (hν : ν ∈ p.support) (i : Fin k) : ν i < b :=
  ((MvPolynomial.monomial_le_degreeOf i hν).trans (MvPolynomial.degreeOf_le_totalDegree p i)).trans_lt hd

/-- Reading the coefficient at a bounded output exponent recovers the output equation. -/
theorem coeff_slice_output {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R)
    {ν : Fin k →₀ ℕ} (hν : ν ∈ p.support) :
    (slicePolynomial b p ℓ).coeff (digitExponent b ν) = p.coeff ν := by
  classical
  simp only [slicePolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  have h₁ : ∀ j : Fin s, b ^ k + (j.val + 1) ≠ digitExponent b ν := by
    have := digitExponent_lt hb (support_lt hd hν)
    omega
  simp only [ite_eq_right (h₁ _), sum_const_zero, add_zero]
  rw [Finset.sum_eq_single_of_mem ν hν]
  · simp
  · intro μ hμ hne
    exact ite_eq_right (fun he ↦ hne (DFunLike.coe_injective
      (digitExponent_inj hb (support_lt hd hμ) (support_lt hd hν) he)))

/-- The disjoint high exponents recover each original affine constraint. -/
theorem coeff_slice_hyperplane {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R) (j : Fin s) :
    (slicePolynomial b p ℓ).coeff (b ^ k + (j.val + 1)) = ℓ j := by
  classical
  simp only [slicePolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  have hzero : ∀ ν ∈ p.support, digitExponent b ν ≠ b ^ k + (j.val + 1) := by
    intro ν hν
    have := digitExponent_lt hb (support_lt hd hν)
    omega
  rw [Finset.sum_eq_zero (fun ν hν ↦ ite_eq_right (hzero ν hν)), zero_add]
  simp [← Fin.ext_iff]

/-- Nonzero original equations at a point give a nonzero exclusion polynomial in the slice scalar. -/
theorem slicePolynomial_ne_zero {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R)
    (hne : p ≠ 0 ∨ ∃ j, ℓ j ≠ 0) : slicePolynomial b p ℓ ≠ 0 := by
  intro he
  rcases hne with hp | ⟨j, hj⟩
  · obtain ⟨ν, hν⟩ := MvPolynomial.support_nonempty.mpr hp
    have h := coeff_slice_output hb p hd ℓ hν
    rw [he, Polynomial.coeff_zero] at h
    exact (MvPolynomial.mem_support_iff.mp hν) h.symm
  · have h := coeff_slice_hyperplane hb p hd ℓ j
    rw [he, Polynomial.coeff_zero] at h
    exact hj h.symm

/-- The univariate bad-locus polynomial has degree at most `b^k+s`. -/
theorem natDegree_slicePolynomial_le {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R) :
    (slicePolynomial b p ℓ).natDegree ≤ b ^ k + s := by
  apply (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro ν hν
    exact (Polynomial.natDegree_monomial_le _).trans <|
      (digitExponent_lt hb (support_lt hd hν)).le.trans (Nat.le_add_right ..)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.add_le_add_left j.isLt _)

/-- The weighted coordinate sum is one evaluation of the multivariate polynomial. -/
theorem eval_at_digit_powers {R : Type*} [CommRing R] {k : ℕ} (b : ℕ)
    (a : R) (p : MvPolynomial (Fin k) R) :
    MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) p =
      ∑ ν ∈ p.support, p.coeff ν * a ^ digitExponent b ν := by
  rw [MvPolynomial.eval_eq']
  simp only [digitExponent_eq_sum, ← pow_mul, prod_pow_eq_pow_sum]

/-- Using one offset in the advice, the weighted output residuals are evaluated by a single
homogeneous-table evaluation, plus the affine corrections. -/
theorem eval_slice_with_offset {R : Type*} [CommRing R] {k s : ℕ} (b : ℕ) (a : R)
    (table prescribed : MvPolynomial (Fin k) R) (ℓ : Fin s → R) :
    (slicePolynomial b (table - prescribed) ℓ).eval a =
      MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) table -
      MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) prescribed +
      ∑ j, ℓ j * a ^ (b ^ k + (j.val + 1)) := by
  rw [slicePolynomial, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [← eval_at_digit_powers, map_sub]

/-- For the manuscript's `2n` variables, every exponent below `B` fits in `2n²` bits. -/
theorem size_exponent_le {n e : ℕ} (he : e < (n + 1) ^ (2 * n)) :
    e.size ≤ 2 * n * n := by
  rw [Nat.size_le]
  apply he.trans_le
  calc
    _ ≤ (2 ^ n) ^ (2 * n) := Nat.pow_le_pow_left n.lt_two_pow_self _
    _ = _ := by rw [← pow_mul, mul_comm n (2 * n)]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchFiberSlices.lean
section

/-! # Dimension descent by weighted slices

For a positive-dimensional component, the weighted polynomial in the scalar is nonzero
modulo its prime ideal if one of the original coefficients survives. This gives a
cardinality estimate on the scalars that fail to cut that component. Each cut raises
the minimum height of the remaining nonmaximal components by one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset Polynomial

variable {E R : Type*} [Field E] [Fintype E] [CommRing R] [Algebra E R]

/-- At most `deg p` scalars from the advice field land in a given prime component when
some coefficient of `p` is outside that prime. -/
theorem card_bad_slice_scalars (p : Polynomial R) (P : Ideal R) [P.IsPrime]
    (hne : ∃ n, p.coeff n ∉ P) :
    ({a : E | p.eval (algebraMap E R a) ∈ P} : Set E).ncard ≤ p.natDegree := by
  classical
  let S := univ.filter fun a : E ↦ p.eval (algebraMap E R a) ∈ P
  let φ := (Ideal.Quotient.mk P).comp (algebraMap E R)
  let T := S.map ⟨φ, φ.injective⟩
  let q := p.map (Ideal.Quotient.mk P)
  have hq : q ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro eq
    apply hi
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [q] using (congrArg (fun z : Polynomial (R ⧸ P) ↦ z.coeff i) eq)
  have hsub : T.val ⊆ q.roots := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp (show x ∈ T from hx)
    have hp := (mem_filter.mp ha).2
    apply (Polynomial.mem_roots hq).mpr
    change (p.map (Ideal.Quotient.mk P)).eval ((Ideal.Quotient.mk P) (algebraMap E R a)) = 0
    rw [Polynomial.eval_map_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have hcard : S.card ≤ q.natDegree := by
    simpa [T] using Polynomial.card_le_degree_of_subset_roots hsub
  have hset : {a : E | p.eval (algebraMap E R a) ∈ P} = ↑S := by ext; simp [S]
  rw [hset, Set.ncard_coe_finset]
  exact hcard.trans Polynomial.natDegree_map_le

/-- The equations retained after choosing a list of slice scalars. -/
noncomputable def sliceIdeal (p : Polynomial R) : List E → Ideal R
  | [] => ⊥
  | a :: l => sliceIdeal p l ⊔ Ideal.span {p.eval (algebraMap E R a)}

omit [Fintype E] in
/-- Every original fiber point is retained at every stage. -/
theorem sliceIdeal_le_of_coeff_mem (p : Polynomial R) (P : Ideal R)
    (hp : ∀ n, p.coeff n ∈ P) (l : List E) : sliceIdeal p l ≤ P := by
  induction l with
  | nil => exact bot_le
  | cons a l ih =>
    refine sup_le ih (P.span_singleton_le_iff_mem.mpr ?_)
    have hz : p.map (Ideal.Quotient.mk P) = 0 := by
      ext n
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (hp n)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← Polynomial.eval_map_apply, hz, Polynomial.eval_zero]

private theorem exists_good_cut [IsNoetherianRing R] (p : Polynomial R) (I : Ideal R)
    (hbase : ∀ P : Ideal R, P.IsPrime → (∀ n, p.coeff n ∈ P) → P.IsMaximal)
    (hsize : I.minimalPrimes.ncard * p.natDegree < Fintype.card E) :
    ∃ a : E, ∀ P ∈ I.minimalPrimes, ¬ P.IsMaximal → p.eval (algebraMap E R a) ∉ P := by
  classical
  let comps := (I.finite_minimalPrimes_of_isNoetherianRing R).toFinset.filter fun P ↦ ¬P.IsMaximal
  let bad (P : Ideal R) := univ.filter fun a : E ↦ p.eval (algebraMap E R a) ∈ P
  have hcomp : comps.card ≤ I.minimalPrimes.ncard := by
    change (Finset.filter _ _).card ≤ _
    exact (Finset.card_filter_le ..).trans (Set.ncard_eq_toFinset_card _ _).symm.le
  have hone (P : Ideal R) (hP : P ∈ comps) : (bad P).card ≤ p.natDegree := by
    have hs : P ∈ I.minimalPrimes ∧ ¬P.IsMaximal := by simpa [comps] using hP
    let := hs.1.isPrime
    have hne : ∃ n, p.coeff n ∉ P := by
      by_contra! hall
      exact hs.2 (hbase P hs.1.isPrime hall)
    have heq : {a : E | p.eval (algebraMap E R a) ∈ P} = ↑(bad P) := by ext; simp [bad]
    simpa only [heq, Set.ncard_coe_finset] using card_bad_slice_scalars (E := E) p P hne
  have hcard : (comps.biUnion bad).card < Fintype.card E := by
    apply lt_of_le_of_lt (card_biUnion_le ..) _
    apply lt_of_le_of_lt (sum_le_sum hone) _
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_right p.natDegree hcomp).trans_lt hsize
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (by simpa using hcard)
  refine ⟨a, fun P hP hnm hin ↦ ha (mem_biUnion.mpr ⟨P, ?_, ?_⟩)⟩ <;>
    simp [comps, bad, hP, hnm, hin]

/-- Choose `h` slice scalars over the fixed grid. Once the graph chart has dimension `h`,
every prime through the final cut is maximal. The explicit grid test applies only to
partial choices of fewer than `h` scalars. -/
theorem exists_dimension_cut_slices [IsNoetherianRing R] (p : Polynomial R) (h : ℕ)
    (hdim : ringKrullDim R ≤ h)
    (hbase : ∀ P : Ideal R, P.IsPrime → (∀ n, p.coeff n ∈ P) → P.IsMaximal)
    (hgrid : ∀ l : List E, l.length < h →
      (sliceIdeal p l).minimalPrimes.ncard * p.natDegree < Fintype.card E) :
    ∃ l : List E, l.length = h ∧ ∀ P : Ideal R, P.IsPrime → sliceIdeal p l ≤ P → P.IsMaximal := by
  have build (k : ℕ) (hk : k ≤ h) : ∃ l : List E, l.length = k ∧
      ∀ P ∈ (sliceIdeal p l).minimalPrimes, ¬P.IsMaximal → (k : ℕ∞) ≤ P.height := by
    induction k with
    | zero => exact ⟨[], rfl, fun _ _ _ ↦ zero_le⟩
    | succ k ih =>
      obtain ⟨l, hlen, hold⟩ := ih (by omega)
      obtain ⟨a, ha⟩ := exists_good_cut p (sliceIdeal p l) hbase (hgrid l (by omega))
      refine ⟨a :: l, by simp [hlen], fun P hP hnm ↦ ?_⟩
      let := hP.isPrime
      obtain ⟨Q, hQ, hle⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hP.le)
      let := hQ.isPrime
      have hQnm : ¬Q.IsMaximal := fun hmax ↦ hnm ((hmax.eq_of_le hP.isPrime.ne_top hle) ▸ hmax)
      have hlt : Q < P := lt_of_le_of_ne hle (fun heq ↦ ha Q hQ hQnm (heq ▸
        hP.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))))
      exact (add_le_add_left (hold Q hQ hQnm) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  obtain ⟨l, hl, hs⟩ := build h le_rfl
  refine ⟨l, hl, fun P hP hle ↦ ?_⟩
  let := hP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hle
  by_contra hnm
  let := hQ.isPrime
  have hQnm : ¬Q.IsMaximal := fun hmax ↦ hnm ((hmax.eq_of_le hP.ne_top hQP) ▸ hmax)
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
  let := hM
  have hlt : P < M := lt_of_le_of_ne hPM (fun e ↦ hnm (e ▸ hM))
  have hlo : (h : ℕ∞) + 1 ≤ M.height :=
    (add_le_add_left ((hs Q hQ hQnm).trans (Ideal.height_mono hQP)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  have hhi : M.height ≤ (h : ℕ∞) := WithBot.coe_le_coe.mp (M.height_le_ringKrullDim_of_isPrime.trans hdim)
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self h)).not_ge (hlo.trans hhi)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchFiberLocus.lean
section

/-! # Prime components of an isolated fiber

In the coordinate ring of an affine chart, the full list of output residuals and
hyperplanes has finite common zero locus. Consequently every prime containing
these residuals is maximal, which is the base-locus condition for the weighted cuts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K σ A : Type*} [Field K] [IsAlgClosed K] [Finite σ] [CommRing A]

/-- A prime ideal of a polynomial ring over an algebraically closed field with finite
geometric zero set is a closed point. -/
theorem prime_isMaximal_of_finite_locus (P : Ideal (MvPolynomial σ K)) [hP : P.IsPrime]
    (hf : (zeroLocus K P).Finite) : P.IsMaximal := by
  classical
  let points := hf.toFinset
  let m (x : σ → K) := vanishingIdeal K {x}
  have hle : points.inf m ≤ P := by
    intro g hg
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
    intro x hx
    have hx' : x ∈ points := hf.mem_toFinset.mpr hx
    exact (Finset.inf_le (f := m) hx' hg) x rfl
  obtain ⟨x, _, hx⟩ := hP.inf_le'.mp hle
  have hm : (m x).IsMaximal := inferInstanceAs (vanishingIdeal K {x}).IsMaximal
  exact (hm.eq_of_le hP.ne_top hx) ▸ hm

/-- A finite full-coefficient locus in an affine presentation gives precisely the prime
condition needed for slice descent. The ring presentation need only be surjective. -/
theorem prime_isMaximal_of_finite_coeff_locus (π : MvPolynomial σ K →+* A)
    (hπ : Function.Surjective π) (p : Polynomial A)
    (hf : (zeroLocus K ((Ideal.span (Set.range p.coeff)).comap π)).Finite)
    (P : Ideal A) (hP : P.IsPrime) (hp : ∀ n, p.coeff n ∈ P) : P.IsMaximal := by
  let := hP
  have hinc : Ideal.span (Set.range p.coeff) ≤ P := Ideal.span_le.mpr (Set.range_subset_iff.mpr hp)
  let := prime_isMaximal_of_finite_locus (P.comap π) (hf.subset
    (zeroLocus_anti_mono (Ideal.comap_mono hinc)))
  have hm : ((P.comap π).map π).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hπ
    (fun _ hx ↦ show _ ∈ P from hx ▸ P.zero_mem)
  simpa [Ideal.map_comap_of_surjective π hπ] using hm

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchSliceTable.lean
section

/-! # Evaluating a weighted branch slice by a shared parse table

Each layer of the arithmetic grammar is materialized as a vector. Products in later
layers refer back to these values, so no parse tree or individual output coefficient
needs to be enumerated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R : Type*} [CommRing R] {k h n : ℕ}

/-- Evaluate one degree layer from the previously stored layers. -/
noncomputable def tableRow (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R)
    (d : Fin n) (previous : Vector (Vector R h) d.val) : Vector R h :=
  Vector.ofFn fun state =>
    if d.val = 0 then ∑ i, G.terminal state i * z i
    else ∑ idx : Fin d.val × Fin h × Fin h,
      G.binary d state idx.1 idx.2.1 idx.2.2 *
        previous[idx.1.val][idx.2.1.val] *
        (previous[d.val - 1 - idx.1.val]'(rightDegree_lt d idx.1))[idx.2.2.val]

/-- Materialize the first `m` degree layers in increasing order. -/
noncomputable def tableRows (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R) :
    (m : ℕ) → m ≤ n → Vector (Vector R h) m
  | 0, _ => #v[]
  | m + 1, hm =>
    let previous := tableRows G z m (by omega)
    previous.push (tableRow G z ⟨m, hm⟩ previous)

/-- Every stored scalar is exactly the formal-polynomial evaluation of the indicated state. -/
theorem tableRows_correct (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R)
    (m : ℕ) (hm : m ≤ n) (l : Fin m) (i : Fin h) :
    (tableRows G z m hm)[l.val][i.val] =
      eval z (G.eval ⟨l.val, l.isLt.trans_le hm⟩ i) := by
  induction m generalizing i with
  | zero => exact l.elim0
  | succ m ih =>
    by_cases hl : l.val < m
    · rw [tableRows, Vector.getElem_push_lt hl]
      exact ih (by omega) ⟨l.val, hl⟩ i
    · obtain ⟨l, hlt⟩ := l
      have hval : l = m := Nat.eq_of_lt_succ_of_not_lt hlt hl
      subst l
      simp only [tableRows, Vector.getElem_push_eq, tableRow, Vector.getElem_ofFn]
      split
      next hz =>
        rw [G.eval_terminal hz]
        simp
      next hz =>
        rw [G.eval_binary hz]
        simp only [Fintype.sum_prod_type, map_sum, map_mul, eval_C]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr rfl fun v _ ↦ ?_
        exact congrArg₂ (· * ·) (congrArg (G.binary ⟨m, hm⟩ i j u v * ·)
          (ih (by omega) j u)) (ih (by omega) ⟨m - 1 - j.val, by omega⟩ v)

/-- Computing the weighted output through stored layers agrees with the coefficient sum
of the universal table specialized to the supplied grammar entries. -/
theorem tableRows_weighted (G : ParseGrammar R (Fin k) (Fin h) n)
    (b : ℕ) (a : R) (d : Fin n) (i : Fin h) :
    (tableRows G (fun j ↦ a ^ (b ^ j.val)) n le_rfl)[d.val][i.val] =
      ∑ ν ∈ ((universalGrammar (Fin k) (Fin h) n).eval d i).support,
        G.specializeLabels (((universalGrammar (Fin k) (Fin h) n).eval d i).coeff ν) *
        a ^ digitExponent b ν := by
  rw [tableRows_correct, ← G.specialize_universalGrammar, ← eval₂_eq_eval_map, eval₂_eq']
  simp only [digitExponent_eq_sum, ← pow_mul, Finset.prod_pow_eq_pow_sum]

/-- Per-layer field operations: one multiplication and one addition per terminal, or two
multiplications and one addition per binary term. Each state is evaluated once. -/
def tableRowOps (k h d : ℕ) : ℕ :=
  h * (if d = 0 then 2 * k else 3 * (d * h * h))

/-- The number of field operations for the full stored table is polynomial in its dimensions. -/
theorem tableRows_ops_le (k h n : ℕ) :
    ∑ d : Fin n, tableRowOps k h d.val ≤ n * h * (2 * k + 3 * (n * h * h)) := by
  have per (d : Fin n) : tableRowOps k h d.val ≤ h * (2 * k + 3 * (n * h * h)) := by
    unfold tableRowOps
    gcongr
    split
    · omega
    · apply le_trans _ (Nat.le_add_left _ _)
      gcongr
      exact d.isLt.le
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun d _ ↦ per d)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryCircuitTable.lean
section

/-! # Circuits for a weighted homogeneous parse table

The query in §9 evaluates the universal table on a fixed vector of field
scalars. Its production weights are the original parameter variables.
The circuit keeps every degree/state entry for subsequent layers, so
fan-out never duplicates a lower-degree computation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP Homogenize MvPolynomial
open scoped Classical

variable {K τ : Type*} [CommRing K] {k h n : ℕ}

private theorem append_triples {m : ℕ} {ι : Type*} (p : Program K τ m) (s : Finset ι)
    (a b c : ι → MvPolynomial τ K) (ha : ∀ i ∈ s, HasWire p (a i))
    (hb : ∀ i ∈ s, HasWire p (b i)) (hc : ∀ i ∈ s, HasWire p (c i)) :
    ∃ l ≤ m+3*s.card, ∃ r : Program K τ l, Preserves p r ∧
      HasWire r (∑ i ∈ s, a i*b i*c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨m, by simp, p, fun _ x => x, by simpa using hasWire_const p (0 : K)⟩
  | insert i s hi ih =>
    obtain ⟨l, hl, r, hr, hs⟩ := ih (fun j hj => ha j (by simp [hj]))
      (fun j hj => hb j (by simp [hj])) (fun j hj => hc j (by simp [hj]))
    obtain ⟨u, hu, hab⟩ := append_binary r .mul (hr _ (ha i (by simp))) (hr _ (hb i (by simp)))
    obtain ⟨v, hv, habc⟩ := append_binary u .mul hab (hu _ (hr _ (hc i (by simp))))
    obtain ⟨z, hz, hsum⟩ := append_binary v .add habc (hv _ (hu _ hs))
    refine ⟨l+1+1+1, ?_, z, fun f hf => hz f (hv f (hu f (hr f hf))), ?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.mul_succ]
      omega
    · simpa [Finset.sum_insert hi, BinOp.apply] using hsum

/-- Scalar cost of building the shared table, uniformly in the grammar weights and
in the field elements substituted for the original polynomial's variables. -/
def tableGateBudget (k h n : ℕ) := n*h*(2*k+3*(n*h*h))

/-- A joint circuit produces every weighted state at every degree, starting with
already available terminals, production weights and variable substitutions. -/
theorem weightedTable_wires {m : ℕ} (p : Program K τ m)
    (G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n) (z : Fin k → MvPolynomial τ K)
    (hter : ∀ s i, HasWire p (G.terminal s i))
    (hbin : ∀ d s j u v, HasWire p (G.binary d s j u v)) (hz : ∀ i, HasWire p (z i)) :
    ∃ l ≤ m+tableGateBudget k h n, ∃ r : Program K τ l, Preserves p r ∧
      ∀ d s, HasWire r (eval z (G.eval d s)) := by
  let B := 2*k+3*(n*h*h)
  let value := fun d s => eval z (G.eval d s)
  have layers (v : ℕ) (hv : v ≤ n) : ∃ l ≤ m+v*h*B, ∃ r : Program K τ l, Preserves p r ∧
      ∀ (d : Fin n), d.val < v → ∀ s, HasWire r (value d s) := by
    induction v with
    | zero => exact ⟨m, by simp, p, fun _ hf => hf, fun _ hlt => (Nat.not_lt_zero _ hlt).elim⟩
    | succ v ih =>
      obtain ⟨l,hl,r,hr,hprev⟩ := ih (by omega)
      let d : Fin n := ⟨v,hv⟩
      let states (j : ℕ) : MvPolynomial τ K := if hj : j < h then value d ⟨j,hj⟩ else 0
      have one {t : ℕ} (u : Program K τ t) (hu : Preserves r u) (i : Fin h) :
          ∃ l' ≤ t+B, ∃ u' : Program K τ l', Preserves u u' ∧ HasWire u' (value d i) := by
        by_cases hd : d.val = 0
        · obtain ⟨l',hh,u',hu',hs⟩ := append_sum_products u Finset.univ (G.terminal i) z
            (fun j _ => hu _ (hr _ (hter i j))) (fun j _ => hu _ (hr _ (hz j)))
          refine ⟨l', ?_, u', hu', ?_⟩
          · simp only [Finset.card_univ, Fintype.card_fin] at hh
            dsimp [B]
            omega
          · simpa only [value, G.eval_terminal hd, map_sum, map_mul, eval_C, eval_X] using hs
        · let I := Fin d.val × Fin h × Fin h
          obtain ⟨l',hh,u',hu',hs⟩ := append_triples u (Finset.univ : Finset I)
            (fun (j,a,b) => G.binary d i j a b)
            (fun (j,a,_) => value (ParseGrammar.leftDegree d j) a)
            (fun (j,_,b) => value (ParseGrammar.rightDegree d j) b)
            (fun (j,a,b) _ => hu _ (hr _ (hbin d i j a b)))
            (fun (j,a,_) _ => hu _ (hprev _ (ParseGrammar.leftDegree_lt d j) a))
            (fun (j,_,b) _ => hu _ (hprev _ (ParseGrammar.rightDegree_lt d j) b))
          refine ⟨l', ?_, u', hu', ?_⟩
          · simp only [I, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hh
            dsimp [B]
            have hle : d.val*(h*h) ≤ n*h*h := by rw [Nat.mul_assoc]; gcongr; exact d.isLt.le
            omega
          · simpa only [I, value, G.eval_binary hd, map_sum, map_mul, eval_C,
              Fintype.sum_prod_type] using hs
      obtain ⟨t, ht, u, hu, hs⟩ := extend_fin r h B states (by
        intro t u hu j hj
        simpa [states, hj] using one u hu ⟨j,hj⟩)
      refine ⟨t, ?_, u, fun f hf => hu f (hr f hf), ?_⟩
      · rw [Nat.succ_mul, Nat.add_mul]
        omega
      · intro d' hd' s
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd') with hx | hx
        · exact hu _ (hprev d' hx s)
        · have heq : d' = d := Fin.ext hx
          subst d'
          simpa [states, s.isLt] using hs s.val s.isLt
  obtain ⟨l,hl,r,hr,hs⟩ := layers n le_rfl
  exact ⟨l,hl,r,hr,fun d => hs d d.isLt⟩

/-- Weighted output of the universal grammar in the ring of the chart's parameter
polynomials. `label` permits any numbering of the terminal and binary parameters. -/
noncomputable def weightedTable {K τ : Type*} [CommRing K] (k h n : ℕ)
    (label : GrammarLabel (Fin k) (Fin h) n → τ) (z : Fin k → K) (d : Fin n) (s : Fin h) :
    MvPolynomial τ K :=
  let G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n :=
    ⟨fun a i => X (label (.inl (a,i))), fun j a b u v => X (label (.inr ⟨j,a,b,u,v⟩))⟩
  eval (C ∘ z) (G.eval d s)

/-- Scalar input weights can be precomputed in the chart advice; an ordinary
straight-line circuit evaluates the whole table at polynomial gate cost. -/
theorem circuitSize_weightedTable (label : GrammarLabel (Fin k) (Fin h) n → τ)
    (z : Fin k → K) (d : Fin n) (s : Fin h) :
    circuitSize (weightedTable k h n label z d s) ≤ tableGateBudget k h n := by
  let p := (Program.nil : Program K τ 0)
  let G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n :=
    ⟨fun a i => X (label (.inl (a,i))), fun j a b u v => X (label (.inr ⟨j,a,b,u,v⟩))⟩
  obtain ⟨l, hl, r, _, hs⟩ := weightedTable_wires p G (C ∘ z)
    (fun _ _ => hasWire_var p _) (fun _ _ _ _ _ => hasWire_var p _) (fun _ => hasWire_const p _)
  obtain ⟨v, hv⟩ := hs d s
  exact circuitSize_le_iff.mpr ⟨l, by simpa using hl, ⟨r,v⟩, hv⟩

/-- The same shared table is the weighted sum of the original integral coordinate
polynomials, after renumbering the parameter variables and changing scalars. -/
theorem weightedTable_eq_coordinateSum (label : GrammarLabel (Fin k) (Fin h) n → τ)
    (base : ℕ) (a : K) (d : Fin n) (s : Fin h) :
    let P := (universalGrammar (Fin k) (Fin h) n).eval d s
    weightedTable k h n label (fun i => a^(base^i.val)) d s =
      ∑ ν ∈ P.support, rename label (map (Int.castRingHom K) (P.coeff ν)) *
        C (a^(digitExponent base ν)) := by
  let G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n :=
    ⟨fun i j => X (label (.inl (i,j))), fun j i b u v => X (label (.inr ⟨j,i,b,u,v⟩))⟩
  have hs : G.specializeLabels =
      (rename label).toRingHom.comp (map (Int.castRingHom K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ParseGrammar.specializeLabels]
    · intro i
      rcases i with ⟨i,j⟩ | ⟨d,i,j,u,v⟩ <;> simp [ParseGrammar.specializeLabels,
        ParseGrammar.labelValue, G]
  have htable := tableRows_weighted G base (C a) d s
  rw [tableRows_correct] at htable
  simpa only [weightedTable, Function.comp_def, map_pow,
    hs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using htable

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueLaurent.lean
section

/-! # Cartier extraction at a branch

Section 10 of *An explicit VNP family requires superpolynomial border circuit size
over every field* works in a completion κ((s)). We represent a differential
η = f(s) ds by its Laurent coefficient series f(s).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

private theorem frobenius_shift (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) :
    D ^ p ^ u =
      single ((p ^ u : ℕ) * D.order : ℤ) 1 *
      ofPowerSeries ℤ K (PowerSeries.map (iterateFrobenius K p u)
        (PowerSeries.expand (p ^ u) (expChar_pow_pos K p u).ne' D.powerSeriesPart)) := by
  rw [PowerSeries.map_iterateFrobenius_expand p (expChar_pos K p).ne', map_pow,
    ← one_pow (p ^ u) (M := K), ← nsmul_eq_mul, ← single_pow, ← mul_pow]
  congr 1
  exact D.single_order_mul_powerSeriesPart.symm

/-- Frobenius raises the coefficient to the same power and multiplies its index by that power. -/
theorem coeff_pow_frobenius_mul (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ) :
    (D ^ p ^ u).coeff ((p ^ u : ℕ) * i) = D.coeff i ^ p ^ u := by
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  by_cases h : i < D.order
  · rw [coeff_eq_zero_of_lt_order h, zero_pow hq.ne', coeff_eq_zero_of_lt_order]
    rw [order_pow, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left h hq'
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = D.order + k := ⟨(i - D.order).toNat, by omega⟩
    rw [hk, frobenius_shift p u D, coeff_single_mul, one_mul,
      show ((p ^ u : ℕ) : ℤ) * (D.order + k) - (p ^ u : ℕ) * D.order =
        (↑((p ^ u) * k) : ℤ) by push_cast; ring, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, LaurentSeries.powerSeriesPart_coeff]
    rfl

/-- All other Laurent coefficients of a Frobenius power vanish. -/
theorem coeff_pow_frobenius_of_not_dvd (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ)
    (hi : ¬ ((p ^ u : ℕ) : ℤ) ∣ i) : (D ^ p ^ u).coeff i = 0 := by
  by_cases h : i < ((p ^ u : ℕ) : ℤ) * D.order
  · apply coeff_eq_zero_of_lt_order
    simpa [order_pow, nsmul_eq_mul] using h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i - ((p ^ u : ℕ) : ℤ) * D.order = k :=
      ⟨(i - ((p ^ u : ℕ) : ℤ) * D.order).toNat, by omega⟩
    have hd : ¬ p ^ u ∣ k := by
      intro hd
      apply hi
      rw [← sub_add_cancel i (((p ^ u : ℕ) : ℤ) * D.order), hk]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hd) (dvd_mul_right _ _)
    rw [frobenius_shift p u D, coeff_single_mul, one_mul, hk, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd _ _ _ hd, map_zero]



variable (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Cartier operator on the coefficients of differentials in κ((s)) ds, for q = pᵘ. -/
noncomputable def cartier (η : LaurentSeries K) : LaurentSeries K :=
  ofSuppBddBelow (fun i : ℤ => (iterateFrobeniusEquiv K p u).symm
    (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1))) <| by
    refine ⟨min 0 η.order - 1, fun i hi => ?_⟩
    contrapose! hi
    rw [Function.notMem_support, coeff_eq_zero_of_lt_order, map_zero]
    have hq : (1 : ℤ) ≤ ((p ^ u : ℕ) : ℤ) := by exact_mod_cast expChar_pow_pos K p u
    have hi' : i + 1 ≤ 0 := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) hi', min_le_right 0 η.order]

/-- The coefficient of sⁱ in the extracted differential. -/
theorem cartier_coeff (η : LaurentSeries K) (i : ℤ) :
    (cartier p u η).coeff i = (iterateFrobeniusEquiv K p u).symm
      (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1)) := rfl

/-- Residue of the differential η(s) ds at the chosen uniformizer. -/
def res (η : LaurentSeries K) : K := η.coeff (-1)

/-- Cartier extracts the inverse Frobenius of the residue. -/
theorem res_cartier (η : LaurentSeries K) :
    res (cartier p u η) = (iterateFrobeniusEquiv K p u).symm (res η) := by
  simp [res, cartier_coeff]

/-- Multiplication by a q-th power before Cartier becomes ordinary multiplication after it. -/
theorem cartier_pow_mul (D η : LaurentSeries K) :
    cartier p u (D ^ p ^ u * η) = D * cartier p u η := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  let j : ℤ := q * k + q - 1
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast (expChar_pow_pos K p u).ne'
  let e := iterateFrobeniusEquiv K p u
  apply e.injective
  change e (e.symm ((D ^ p ^ u * η).coeff j)) = e ((D * cartier p u η).coeff k)
  rw [e.apply_symm_apply, coeff_mul, coeff_mul, map_sum]
  symm
  have indexEq {a b : ℤ} (hab : a + b = k) :
      j - q * a = q * b + q - 1 := by dsimp [j]; rw [← hab]; ring
  have leftDiv {a : ℤ} (h : (D ^ p ^ u).coeff a ≠ 0) : q ∣ a :=
    by_contra fun hn => h (coeff_pow_frobenius_of_not_dvd p u D a hn)
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (q * ab.1, j - q * ab.1))
    (fun ab : ℤ × ℤ => (ab.1 / q, k - ab.1 / q))
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, hk⟩ := hab
    rw [coeff_pow_frobenius_mul, indexEq hk]
    exact ⟨pow_ne_zero _ ha, fun hz => hb (by rw [cartier_coeff, hz, map_zero]), by
      dsimp [j]; rw [← hk]; ring⟩
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, h⟩ := hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ha)
    have hkb : q * (k - a / q) + q - 1 = b := by
      dsimp [j] at h
      rw [mul_sub, hqa]
      omega
    refine ⟨?_, ?_, by omega⟩
    · rw [← hqa, coeff_pow_frobenius_mul] at ha
      exact fun hz => ha (by rw [hz, zero_pow (expChar_pow_pos K p u).ne'])
    · rw [cartier_coeff, hkb]
      simpa only [map_zero] using e.symm.injective.ne hb
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    simp only [Int.mul_ediv_cancel_left _ hq, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, _, h⟩ := Finset.mem_antidiagonal.mp hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ((mem_support _ _).mp ha))
    simp only [hqa, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    rw [map_mul, coeff_pow_frobenius_mul, indexEq hk, cartier_coeff]
    change D.coeff a ^ p ^ u * e (e.symm _) = _
    rw [e.apply_symm_apply]

omit [PerfectRing K p] in
/-- If A is regular, its nonconstant part vanishes to positive order. Raising it to
q cancels every pole of the test of order at most q, even when the monomials
which sum to A individually have poles. -/
theorem res_pow_mul_of_regular (A η : LaurentSeries K) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    res (A ^ p ^ u * η) = A.coeff 0 ^ p ^ u * res η := by
  have : ExpChar (LaurentSeries K) p :=
    expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
  let z := A.coeff 0
  let d := A - C z
  have hq := expChar_pow_pos K p u
  have cancel : res (d ^ p ^ u * η) = 0 := by
    by_cases hd : d = 0
    · simp [hd, res, zero_pow hq.ne']
    by_cases he : η = 0
    · simp [he, res]
    have hpos : 1 ≤ d.order := by
      apply (le_order_iff_forall hd).mpr
      intro j hj
      change (A - C z).coeff j = 0
      rw [coeff_sub, C_apply]
      rcases eq_or_lt_of_le (show j ≤ 0 by omega) with rfl | hj'
      · simp [z]
      · rw [coeff_eq_zero_of_lt_order (hj'.trans_le hA), coeff_single_of_ne hj'.ne, sub_zero]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul (pow_ne_zero _ hd) he, order_pow, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hpos
      (show 0 ≤ ((p ^ u : ℕ) : ℤ) from Int.natCast_nonneg _)
    linarith
  have hr := sub_pow_expChar_pow (p := p) A (C z) u
  change (d ^ p ^ u * η).coeff (-1) = 0 at cancel
  rw [show d ^ p ^ u = A ^ p ^ u - C (z ^ p ^ u) by simpa [d] using hr,
    sub_mul, coeff_sub, C_apply, coeff_single_mul] at cancel
  simpa only [res, sub_zero, z] using sub_eq_zero.mp cancel

/-- Absolute trace of the Laurent residue, the functional used for the pins. -/
noncomputable def tracedRes [Algebra (ZMod p) K] (η : LaurentSeries K) : ZMod p :=
  Algebra.trace (ZMod p) K (res η)

/-- Absolute trace is invariant under the inverse coefficient Frobenius. -/
theorem tracedRes_cartier [Algebra (ZMod p) K] (η : LaurentSeries K) :
    tracedRes p (cartier p u η) = tracedRes p η := by
  rw [tracedRes, res_cartier, tracedRes]
  let e := (iterateFrobeniusEquiv K p u).symm
  have he : ∀ x : ZMod p, e (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x :=
    DFunLike.congr_fun (RingHom.ext_zmod (e.toRingHom.comp (algebraMap _ _)) (algebraMap _ _))
  exact Algebra.trace_eq_of_algEquiv (AlgEquiv.ofRingEquiv he) (res η)

/-- In the prime field the complete regular sum acts on every traced residue test
by its special value. This is the scalar equality behind (10.1). -/
theorem tracedRes_mul_cartier_of_regular [Algebra (ZMod p) K] (A η : LaurentSeries K)
    (z : ZMod p) (hz : A.coeff 0 = algebraMap (ZMod p) K z) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    tracedRes p (A * cartier p u η) = z * tracedRes p η := by
  rw [← cartier_pow_mul, tracedRes_cartier, tracedRes, res_pow_mul_of_regular p u A η hA hη, hz]
  have hpow : (algebraMap (ZMod p) K z) ^ p ^ u = algebraMap (ZMod p) K z :=
    DFunLike.congr_fun (RingHom.ext_zmod
      ((iterateFrobenius K p u).comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) K)) z
  rw [hpow, ← Algebra.smul_def, map_smul, smul_eq_mul, tracedRes]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueOutputSpecialization.lean
section

/-!
# Specializing entire contractions at the branch

Equation (11.1) substitutes one regular output for each coefficient query.
Any polynomial in those outputs has nonnegative order and its constant
coefficient is the value of that same polynomial on the boundary. The
parameter coordinates used to produce the outputs may have arbitrary poles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries MvPolynomial
open scoped PowerSeries

variable {κ k σ ι : Type*} [Field κ] [CommRing k]

/-- A regular Laurent series is the image of the power series formed from its
nonnegative coefficients. -/
theorem of_nonnegative_coeffs {D : LaurentSeries κ} (h : 0 ≤ D.order) :
    ofPowerSeries ℤ κ (PowerSeries.mk fun i => D.coeff i) = D := by
  ext i
  change ((PowerSeries.mk fun n : ℕ => D.coeff n : PowerSeries κ) : LaurentSeries κ).coeff i = _
  rw [PowerSeries.coeff_coe]
  by_cases hi : i < 0
  · rw [ite_eq_left hi, coeff_eq_zero_of_lt_order (hi.trans_le h)]
  · rw [ite_eq_right hi, PowerSeries.coeff_mk]
    congr 1
    omega

/-- Laurent series coming from power series have nonnegative order, including zero. -/
theorem ofPowerSeries_nonnegative (f : PowerSeries κ) : 0 ≤ (ofPowerSeries ℤ κ f).order := by
  by_cases hf : ofPowerSeries ℤ κ f = 0
  · simp [hf]
  · apply (le_order_iff_forall hf).mpr
    intro i hi
    exact (PowerSeries.coeff_coe f i).trans (ite_eq_left hi)

/-- Simultaneous specialization for any formal polynomial in the regular table
outputs, including every pin-indexed contraction in Section 11. -/
theorem output_specializes (ψ : k →+* κ) (Y : ι → LaurentSeries κ) (c : ι → k)
    (hy : ∀ i, 0 ≤ (Y i).order) (hc : ∀ i, (Y i).coeff 0 = ψ (c i))
    (P : MvPolynomial ι k) :
    let A := eval₂Hom (HahnSeries.C.comp ψ) Y P
    0 ≤ A.order ∧ A.coeff 0 = ψ (eval c P) := by
  let v (i : ι) : PowerSeries κ := PowerSeries.mk fun n => (Y i).coeff n
  let F := eval₂Hom (PowerSeries.C.comp ψ) v P
  have hF : ofPowerSeries ℤ κ F = eval₂Hom (HahnSeries.C.comp ψ) Y P := by
    dsimp only [F]
    rw [map_eval₂Hom]
    congr 2
    · exact RingHom.ext fun a => ofPowerSeries_C (Γ := ℤ) (ψ a)
    · exact funext fun i => of_nonnegative_coeffs (hy i)
  rw [← hF]
  refine ⟨ofPowerSeries_nonnegative F, ?_⟩
  rw [show ((ofPowerSeries ℤ κ) F).coeff 0 = PowerSeries.constantCoeff F from
    (ofPowerSeries_apply_coeff F 0).trans (PowerSeries.coeff_zero_eq_constantCoeff_apply F)]
  dsimp only [F]
  rw [map_eval₂Hom]
  have hmap : (PowerSeries.constantCoeff : PowerSeries κ →+* κ).comp (PowerSeries.C.comp ψ) = ψ := by
    ext a
    simp
  have hval : (fun i => PowerSeries.constantCoeff (v i)) = ψ ∘ c := by
    funext i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact hc i
  rw [hmap, hval]
  exact (map_eval₂Hom (RingHom.id k) c ψ P).symm

/-- Specialization after formal substitution over an extension of the prime field.
This form takes the parameter polynomial whose degree enters the pin bound. -/
theorem substituted_output_specializes {E : Type*} [CommRing E] (p : ℕ)
    (ψ : ZMod p →+* κ) (φ : E →+* LaurentSeries κ) (base : ZMod p →+* E)
    (x : σ → LaurentSeries κ) (Y : ι → MvPolynomial σ E) (c : ι → ZMod p)
    (hy : ∀ i, 0 ≤ (eval₂Hom φ x (Y i)).order)
    (hc : ∀ i, (eval₂Hom φ x (Y i)).coeff 0 = ψ (c i)) (P : MvPolynomial ι (ZMod p)) :
    let A := eval₂Hom (MvPolynomial.C.comp base) Y P
    0 ≤ (eval₂Hom φ x A).order ∧ (eval₂Hom φ x A).coeff 0 = ψ (eval c P) := by
  have hb : (eval₂Hom φ x).comp (MvPolynomial.C.comp base) = HahnSeries.C.comp ψ :=
    RingHom.ext_zmod _ _
  have h := map_eval₂Hom (MvPolynomial.C.comp base) Y (eval₂Hom φ x) P
  rw [hb] at h
  dsimp only
  rw [h]
  exact output_specializes ψ _ c hy hc P

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCuts.lean
section

/-! # Splitting public cable intervals into pools

At a fixed bin in Lemma 6.1, the ordered cable records cover consecutive bit intervals. Two cuts
isolate the portion belonging to the matched prefix of a direction pool. Each cut uses a constant
number of words, independently of the cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Position of a bin cut within one cable's interval. -/
def cutOffset (start width cut : ℕ) : ℕ := min width (cut - start)

/-- Width selected from an interval for one matched direction pool. -/
def overlapWidth (start width lo hi : ℕ) : ℕ := cutOffset start width hi - cutOffset start width lo

/-- The old cable is the concatenation of the retained prefix, matched segment and retained suffix. -/
theorem cut_partition (start width lo hi : ℕ) (ordered : lo ≤ hi) :
    cutOffset start width lo + overlapWidth start width lo hi +
        (width - cutOffset start width hi) = width := by
  simp only [cutOffset, overlapWidth]
  omega

/-- Reindexing a bit of the selected piece gives exactly the old interval positions between the cuts. -/
theorem in_overlap_iff (start width lo hi i : ℕ) (hiw : i < width) :
    (cutOffset start width lo ≤ i ∧ i < cutOffset start width hi) ↔
      lo ≤ start + i ∧ start + i < hi := by
  unfold cutOffset
  omega

/-- The scalar scan over record widths, keeping the cumulative offset in the bin. -/
def matchedWidths (lo hi : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | start, w :: ws => overlapWidth start w lo hi :: matchedWidths lo hi (start + w) ws

/-- The scan preserves one output width per input descriptor, including zero overlaps. -/
theorem matchedWidths_length (lo hi start : ℕ) (ws : List ℕ) :
    (matchedWidths lo hi start ws).length = ws.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih => simp [matchedWidths, ih]

/-- The entire scan assigns exactly the matched width; a cut never loses a bit at a cable boundary. -/
theorem matchedWidths_sum (lo hi start : ℕ) (ws : List ℕ) (ordered : lo ≤ hi) :
    (matchedWidths lo hi start ws).sum = overlapWidth start ws.sum lo hi := by
  induction ws generalizing start with
  | nil => simp [matchedWidths, overlapWidth, cutOffset]
  | cons w ws ih =>
    simp only [matchedWidths, List.sum_cons, ih, overlapWidth, cutOffset]
    omega

/-- A matched prefix lying within the bin has exactly the selected common width in this direction. -/
theorem matchedWidths_full (ws : List ℕ) (lo width : ℕ) (fits : lo + width ≤ ws.sum) :
    (matchedWidths lo (lo + width) 0 ws).sum = width := by
  rw [matchedWidths_sum lo _ 0 ws (by omega)]
  simp only [overlapWidth, cutOffset]
  omega

end Packing

end BorderVNP
end Computability
end OAI

end

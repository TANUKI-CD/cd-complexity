import CDComplexity.Walsh.Roots
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Full-rate binary repair

Use check rows from a Vandermonde matrix. On any specified s columns
they permit an arbitrary diagonal correction. A double zero at each
sign ensures that the correction has no effect on the other columns.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix
open scoped Kronecker

variable {R : Type*} [CommRing R] {I J W U : Type} {s : ℕ}

def checks (u : I → R) (s : ℕ) : Matrix (Fin s) I R :=
  Matrix.of fun j i => (u i)^j.val

theorem supported (u : I → R) (hu : ∀ i j, i ≠ j → IsUnit (u i - u j))
    (e : Fin s ↪ I) (r : I → R) :
    ∃ T : Matrix (Fin s) (Fin s) R, ∀ i j,
      ((checks u s)ᵀ * T * checks u s) (e i) (e j) = if i=j then r (e i) else 0 := by
  let V := vandermonde (u ∘ e)
  have hv : IsUnit V.det := by
    rw [show V = _ from rfl,det_vandermonde]
    refine IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj => hu _ _ ?_
    exact e.injective.ne (Finset.mem_Ioi.mp hj).ne'
  let T := V⁻¹ * diagonal (r ∘ e) * (Vᵀ)⁻¹
  have he : V * T * Vᵀ = diagonal (r ∘ e) := by
    have ht : IsUnit Vᵀ.det := by rwa [Matrix.det_transpose]
    rw [show T = _ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hv,one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ht,mul_one]
  refine ⟨T,fun i j => ?_⟩
  have h : (V * T * Vᵀ) i j = if i=j then r (e i) else 0 := by
    rw [he,Matrix.diagonal_apply];rfl
  convert h using 1
  simp [Matrix.mul_apply,V,checks,vandermonde_apply]

theorem supported_rows [DecidableEq J] [Fintype J]
    (u : I → R) (hu : ∀ i j, i ≠ j → IsUnit (u i - u j)) (e : Fin s ↪ I) (r : I → R) :
    ∃ T : Matrix (J × Fin s) (J × Fin s) R, ∀ (i j : J × Fin s),
      (((1 : Matrix J J R) ⊗ₖ (checks u s)ᵀ) * T * ((1 : Matrix J J R) ⊗ₖ checks u s))
        (i.1,e i.2) (j.1,e j.2) = if i=j then r (e i.2) else 0 := by
  obtain ⟨T,hT⟩ := supported u hu e r
  refine ⟨(1 : Matrix J J R) ⊗ₖ T,?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩
  rw [←mul_kronecker_mul,←mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul]
  by_cases hi : i=j <;> by_cases hx : x=y <;> simp [hT,hi,hx]

def residue (h z p : R) : R := -h * (p+2*z)

theorem cubic {h z : R} (hh : h*2=1) (hz : z*z=1) (p : R) :
    p + h*(p-p^3) = z + (p-z)*residue h z p*(p-z) := by
  unfold residue
  linear_combination (z-p) * hh + (2*z-3*p)*h * hz

variable [DecidableEq W] [Fintype W] [Fintype U]

def Corrects (h z : R) (P : Matrix W W R) (H : Matrix U W R)
    (G : Matrix W U R) (T : Matrix U U R) : Prop :=
  P + h • (P - P^3) =
    z • (1 : Matrix W W R) + (P - z • 1) * (G * T * H) * (P - z • 1)

theorem corrects {h z : R} (hh : h*2=1) (hz : z*z=1)
    (p : W → R) (H : Matrix U W R) (G : Matrix W U R) (T : Matrix U U R)
    (hc : ∀ i j, p i ≠ z → p j ≠ z →
      (G * T * H) i j = if i=j then residue h z (p i) else 0) :
    Corrects h z (diagonal p) H G T := by
  have hdiag : diagonal p - z • (1 : Matrix W W R) = diagonal (fun i => p i-z) := by
    ext i j
    by_cases he : i=j <;> simp [he]
  unfold Corrects
  rw [hdiag,diagonal_pow]
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he : i=j
  · subst j
    by_cases hp : p i = z
    · have hx := cubic hh hz (p i)
      simpa [hp] using hx
    · rw [hc i i hp hp]
      simpa using cubic hh hz (p i)
  · by_cases hi : p i = z
    · simp [hi,he]
    by_cases hj : p j = z
    · simp [hj,he]
    simp [hc i j hi hj,he]

end CDComplexity.Walsh

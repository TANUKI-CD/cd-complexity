import CDComplexity.Cube.Geometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Midpoint and distance matrices at a nilpotent parameter

Instead of choosing midpoint coefficients separately over residue
fields, we keep a common power of t. After diagonal scaling, each of
the two interpolation matrices is the identity modulo t, and is thus
invertible over the original ring whenever t is nilpotent.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Matrix

variable {R : Type*} [CommRing R] {t : R} {I : Type} [Fintype I] {k u : ℕ}

theorem unit_of_diagonal_mod [DecidableEq I] (ht : IsNilpotent t) (M : Matrix I I R)
    (hd : ∀ i, M i i = 1) (ho : ∀ i j, i ≠ j → t ∣ M i j) : IsUnit M.det := by
  let p := Ideal.span {t}
  let φ := Ideal.Quotient.mk p
  have hm : φ.mapMatrix M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change φ (M i j) = _
    split
    · next h => rw [h, hd, map_one]
    · next h =>
        change Ideal.Quotient.mk p (M i j) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (ho i j h))
  have h : φ (M.det - 1) = 0 := by rw [map_sub,φ.map_det,hm,Matrix.det_one,map_one,sub_self]
  change Ideal.Quotient.mk p (M.det - 1) = 0 at h
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have he : IsNilpotent (M.det-1) := by
    obtain ⟨n,hn⟩ := ht
    exact ⟨n,by rw [ha,mul_pow,hn,zero_mul]⟩
  simpa using he.isUnit_add_one

theorem twice_injective {x y : Point k} (he : x+x = y+y) : x = y := by
  funext i
  have h := congrFun he i
  simp only [Pi.add_apply] at h
  omega

theorem midpoint_energy {x y z : Point k} (h : x+y = z+z) :
    energy (x-z) + energy (y-z) = energy x + energy y - 2*energy z := by
  have he : inner x z + inner y z = energy z + energy z := by
    rw [inner_symm x,inner_symm y,← inner_add,h,inner_add,inner_self]
  rw [energy_sub,energy_sub]
  omega

def distanceKernel (s : Finset (Point k)) (t : R) : Matrix s s R :=
  Matrix.of fun x y => t^(energy (x.val-y.val)).toNat

theorem distance_unit (s : Finset (Point k)) (ht : IsNilpotent t) :
    IsUnit (distanceKernel s t).det := by
  apply unit_of_diagonal_mod ht
  · intro i; simp [distanceKernel]
  intro i j hij
  have h := energy_pos (sub_ne_zero.mpr (show i.val ≠ j.val from fun e => hij (Subtype.ext e)))
  exact dvd_pow_self _ (show (energy (i.val-j.val)).toNat ≠ 0 by omega)

namespace Cloud
variable (G : Cloud I u)

def diagonalWeight (t : R) : Matrix G.A G.A R :=
  Matrix.diagonal fun x => t^(energy x.val).toNat

def midpoint (t : R) : Matrix G.A G.A R :=
  Matrix.of fun x y => ∑ z : G.A,
    if x.val+y.val = z.val+z.val then t^(2*(u:ℤ)-2*energy z.val).toNat else 0

def midpointKernel (t : R) : Matrix G.A G.A R :=
  Matrix.of fun x y => ∑ z : G.A,
    if x.val+y.val = z.val+z.val then
      t^(energy (x.val-z.val) + energy (y.val-z.val)).toNat else 0

theorem midpoint_unit (ht : IsNilpotent t) : IsUnit (G.midpointKernel t).det := by
  apply unit_of_diagonal_mod ht
  · intro x
    simp only [midpointKernel, of_apply]
    rw [Fintype.sum_eq_single x]
    · simp
    · intro y hy
      exact ite_eq_right (fun h => hy (Subtype.ext (twice_injective h).symm))
  intro x y hxy
  apply Finset.dvd_sum
  intro z _
  split
  · apply dvd_pow_self
    have h₁ := energy_nonneg (x.val-z.val)
    have h₂ := energy_nonneg (y.val-z.val)
    intro he
    have hx := energy_eq_zero (x := x.val-z.val) (by omega)
    have hy := energy_eq_zero (x := y.val-z.val) (by omega)
    exact hxy (Subtype.ext ((sub_eq_zero.mp hx).trans (sub_eq_zero.mp hy).symm))
  · exact dvd_zero _

theorem midpoint_scaled (t : R) :
    G.diagonalWeight t * G.midpoint t * G.diagonalWeight t =
      t^(2*u) • G.midpointKernel t := by
  ext x y
  simp only [diagonalWeight,midpoint,midpointKernel,mul_diagonal,diagonal_mul,
    Matrix.smul_apply,smul_eq_mul,of_apply,Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  split
  · next h =>
    rw [← pow_add,← pow_add,← pow_add]
    congr 1
    have := midpoint_energy h
    have := G.boundA _ z.property
    have := energy_nonneg x.val
    have := energy_nonneg y.val
    have := energy_nonneg (x.val-z.val)
    have := energy_nonneg (y.val-z.val)
    omega
  · simp

def pre (t : R) := G.diagonalWeight t
def post (t : R) := G.diagonalWeight t * (G.midpointKernel t)⁻¹

theorem normalized (ht : IsNilpotent t) :
    G.pre t * G.midpoint t * G.post t = t^(2*u) • (1 : Matrix G.A G.A R) := by
  rw [pre,post,← Matrix.mul_assoc,G.midpoint_scaled,Matrix.smul_mul,Matrix.mul_nonsing_inv _
    (G.midpoint_unit ht)]

end Cloud
end CDComplexity.Cube

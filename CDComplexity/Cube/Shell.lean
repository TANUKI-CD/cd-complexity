import CDComplexity.Cube.Geometry

/-!
# Energy bins and midpoint displacements
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Finset

variable {k : ℕ} {w j : ℤ}

def bin (w : ℤ) (x : Point k) := energy x / w

theorem bin_bounds (hw : 0 < w) (x : Point k) :
    bin w x * w ≤ energy x ∧ energy x < bin w x * w + w := by
  unfold bin
  have := Int.emod_add_ediv_mul (energy x) w
  have := Int.emod_nonneg (energy x) hw.ne'
  have := Int.emod_lt_of_pos (energy x) hw
  omega

theorem bin_shift {x v : Point k} (hw : 0 < w) (hv : energy v ≤ w)
    (hx : |inner x v| ≤ w) : |bin w (x+v) - bin w x| ≤ 3 := by
  obtain ⟨hx₀,hx₁⟩ := bin_bounds hw x
  obtain ⟨hy₀,hy₁⟩ := bin_bounds hw (x+v)
  rw [energy_add] at hy₀ hy₁
  have := energy_nonneg v
  obtain ⟨h₀,h₁⟩ := abs_le.mp hx
  rw [abs_le]
  constructor
  · by_contra! h
    have h' : bin w (x+v) + 4 ≤ bin w x := by omega
    linarith [mul_le_mul_of_nonneg_right h' hw.le]
  · by_contra! h
    have h' : bin w x + 4 ≤ bin w (x+v) := by omega
    linarith [mul_le_mul_of_nonneg_right h' hw.le]

theorem bin_displacement {x y z v u : Point k} (hw : 0 < w)
    (hx : bin w x = j) (hy : bin w y = j) (hz : bin w z = j)
    (hv : |inner z v| ≤ w) (hu : |inner z u| ≤ w)
    (h : x+y+v = z+z+u) :
    energy (x-z) + energy (y-z) ≤ 6*w := by
  have h₁ := (bin_bounds hw x).2
  have h₂ := (bin_bounds hw y).2
  have h₃ := (bin_bounds hw z).1
  rw [hx] at h₁
  rw [hy] at h₂
  rw [hz] at h₃
  have he := congrArg (inner z) h
  simp only [inner_add,inner_self] at he
  rw [energy_sub,energy_sub,inner_symm x z,inner_symm y z]
  linarith [(abs_le.mp hv).2,(abs_le.mp hu).1]

end CDComplexity.Cube

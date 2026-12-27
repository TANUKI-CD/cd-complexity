import CDComplexity.Cube.Directions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Interval

/-!
# Finite boxes of integer points
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Finset

variable {k r : ℕ}

def axis (r : ℕ) : Finset ℤ := Icc (-(r:ℤ)) r

@[simp] theorem axis_card (r : ℕ) : (axis r).card = 2*r+1 := by
  rw [axis,Int.card_Icc]
  omega

theorem axis_mem {x : ℤ} : x ∈ axis r ↔ |x| ≤ r := by rw [axis,mem_Icc,abs_le]

abbrev Box (k r : ℕ) := Fin k → axis r

def position : Box k r ↪ Point k where
  toFun x i := (x i).val
  inj' _ _ h := funext fun i => Subtype.ext (congrFun h i)

def box (k r : ℕ) : Finset (Point k) := univ.map (position (r := r))

@[simp] theorem box_card (k r : ℕ) : (box k r).card = (2*r+1)^k := by
  simp [box,Box]

theorem box_mem {x : Point k} : x ∈ box k r ↔ ∀ i, |x i| ≤ r := by
  constructor
  · intro hx i
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact axis_mem.mp (y i).property
  · intro h
    exact mem_map.mpr ⟨fun i => ⟨x i,axis_mem.mpr (h i)⟩,mem_univ _,rfl⟩

theorem box_energy {x : Point k} (hx : x ∈ box k r) : energy x ≤ k * (r:ℤ)^2 := by
  calc
    _ ≤ ∑ _i : Fin k, (r:ℤ)^2 := by
      apply sum_le_sum
      intro i _
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (Int.natCast_nonneg r)];exact box_mem.mp hx i)
    _ = _ := by simp

theorem box_shift {x v : Point k} (hx : x ∈ box k r) (hv : ∀ i, |v i| = 1) :
    x+v ∈ box k (r+1) := by
  refine box_mem.mpr fun i => (abs_add_le (x i) (v i)).trans ?_
  rw [hv,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (box_mem.mp hx i) _

end CDComplexity.Cube

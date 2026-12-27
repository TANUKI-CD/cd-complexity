import CDComplexity.Cube.Preimage
import CDComplexity.Cube.Midpoints

/-!
# Two-product selection over a ring with a nilpotent element

The scaled version of Lemma 7.3 holds simultaneously for every label.
The common scalar will act as a shift of coefficients in a truncated
polynomial ring. We never cancel this scalar.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Matrix
open scoped Matrix

variable {R : Type*} [CommRing R] {I J K : Type} [Fintype I] {u : ℕ}

structure Selection (I J K : Type) [DecidableEq I] [DecidableEq J] [Fintype K] (a : R) where
  P : I → Matrix J K R
  Q : I → Matrix K J R
  D : I → Matrix J K R
  T : I → Matrix K J R
  select : ∀ i j, P i * Q j + D j * T i = if i=j then a • (1 : Matrix J J R) else 0

namespace Cloud
variable (G : Cloud I u)

def M (R : Type*) [CommRing R] (i : I) : Matrix G.A G.B R :=
  Matrix.of fun x s => if s = G.shift i x then 1 else 0

theorem M_mul (i : I) (Q : Matrix G.B J R) (x : G.A) (y : J) :
    (G.M R i * Q) x y = Q (G.shift i x) y := by
  simp [M, Matrix.mul_apply, ite_mul]

theorem mul_Mt (i : I) (D : Matrix J G.B R) (x : J) (y : G.A) :
    (D * (G.M R i)ᵀ) x y = D x (G.shift i y) := by
  simp [M, Matrix.mul_apply, mul_ite]

def weightedQ (b : G.A → R) (j : I) : Matrix G.B G.A R :=
  Matrix.of fun s y => ∑ z : G.A,
    if s.val+y.val = z.val+z.val+G.v j then
      b z * (G.rightPotential j z y : R) else 0

def weightedD (b : G.A → R) (j : I) : Matrix G.A G.B R :=
  Matrix.of fun x s => ∑ z : G.A,
    if x.val+s.val = z.val+z.val+G.v j then
      b z * (G.leftPotential j z x : R) else 0

variable [DecidableEq I] {t : R}

theorem two_weighted (b : G.A → R) (i j : I) :
    G.M R i * G.weightedQ b j + G.weightedD b j * (G.M R i)ᵀ =
      if i=j then middle b else 0 := by
  ext x y
  rw [Matrix.add_apply, G.M_mul, G.mul_Mt, weightedQ, weightedD]
  simp only [of_apply,shift_val,add_right_comm x.val (G.v i) y.val,← add_assoc,
    ← Finset.sum_add_distrib]
  by_cases hij : i=j
  · subst j
    simp only [ite_true, eq_self, middle, of_apply,add_left_inj]
    apply Finset.sum_congr rfl
    intro z _
    split
    · next h =>
        have hp := G.potentials (x := x) (y := y) (z := z) (i := i) (j := i)
          (congrArg (· + G.v i) h)
        rw [← mul_add, ← Int.cast_add, hp]
        simp
    · simp
  · rw [ite_eq_right hij,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro z _
    split
    · next h =>
        have hp := G.potentials (x := x) (y := y) (z := z) (i := i) (j := j) h
        rw [← mul_add, ← Int.cast_add,hp]
        simp [hij]
    · simp

def weights (t : R) (z : G.A) := t^(2*(u:ℤ)-2*energy z.val).toNat

def Q (t : R) := G.weightedQ (G.weights t)

def D (t : R) := G.weightedD (G.weights t)

theorem two (t : R) (i j : I) :
    G.M R i * G.Q t j + G.D t j * (G.M R i)ᵀ =
      if i=j then G.midpoint t else 0 :=
  G.two_weighted (G.weights t) i j

def selection (ht : IsNilpotent t) : Selection I G.A G.B (t^(2*u)) where
  P i := G.pre t * G.M R i
  Q j := G.Q t j * G.post t
  D j := G.pre t * G.D t j
  T i := (G.M R i)ᵀ * G.post t
  select i j := by
    have h := congrArg (fun b => G.pre t * b * G.post t) (G.two t i j)
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] at h ⊢
    rw [h]
    split
    · rw [← Matrix.mul_assoc,G.normalized ht]
    · simp

/-- The sum over labels, used to remove the extra middle matrix in
the two versions of the edge identity. -/
theorem all_labels (ht : IsNilpotent t) (i : I) :
    G.pre t * (G.M R i * (∑ j, G.Q t j) + (∑ j, G.D t j) * (G.M R i)ᵀ) * G.post t =
      t^(2*u) • (1 : Matrix G.A G.A R) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  simp only [G.two]
  simpa using G.normalized ht

end Cloud
end CDComplexity.Cube

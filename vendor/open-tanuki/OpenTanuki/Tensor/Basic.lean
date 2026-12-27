import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Coordinate tensors of format `m × n × k` over a commutative ring and the
bilinear maps they define. The coefficient `T i j o` is the coefficient of the
`o`-th output basis vector in the image of the `i`-th and `j`-th input basis
vectors. -/

namespace OpenTanuki

open Finset

abbrev Vec (n : ℕ) (R : Type*) := Fin n → R
abbrev Tensor (m n k : ℕ) (R : Type*) := Fin m → Fin n → Fin k → R

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- The standard pairing of coordinate vectors. -/
def dot (a x : Vec m R) : R := ∑ i, a i * x i

theorem dot_comm (a x : Vec m R) : dot a x = dot x a := by
  simp [dot, mul_comm]

@[simp] theorem dot_zero_left (x : Vec m R) : dot 0 x = 0 := by simp [dot]
@[simp] theorem dot_zero_right (a : Vec m R) : dot a 0 = 0 := by simp [dot]

theorem dot_add_right (a x y : Vec m R) : dot a (x + y) = dot a x + dot a y := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_add_left (a b x : Vec m R) : dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_smul_right (c : R) (a x : Vec m R) : dot a (c • x) = c * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem dot_smul_left (c : R) (a x : Vec m R) : dot (c • a) x = c * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

@[simp] theorem dot_single (a : Vec m R) (i : Fin m) : dot a (Pi.single i 1) = a i := by
  simp [dot, Pi.single_apply]

@[simp] theorem single_dot (a : Vec m R) (i : Fin m) : dot (Pi.single i 1) a = a i := by
  simp [dot, Pi.single_apply]

namespace Tensor

/-- The bilinear map of a tensor: `(T.eval x y) o = ∑ i j, T i j o * x i * y j`. -/
def eval (T : Tensor m n k R) (x : Vec m R) (y : Vec n R) : Vec k R :=
  fun o => ∑ i, ∑ j, T i j o * x i * y j

/-- The pure tensor `a ⊗ b ⊗ c`, whose bilinear map is `(x, y) ↦ (a·x)(b·y) c`. -/
def pure (a : Vec m R) (b : Vec n R) (c : Vec k R) : Tensor m n k R :=
  fun i j o => a i * b j * c o

/-- Evaluation on basis vectors recovers the coefficients. -/
@[simp] theorem eval_single (T : Tensor m n k R) (i : Fin m) (j : Fin n) (o : Fin k) :
    T.eval (Pi.single i 1) (Pi.single j 1) o = T i j o := by
  simp [eval, Pi.single_apply, mul_ite]

/-- Two tensors with the same bilinear map are equal. -/
theorem ext_eval {T T' : Tensor m n k R} (h : ∀ x y, T.eval x y = T'.eval x y) : T = T' := by
  funext i j o
  have e := congrFun (h (Pi.single i 1) (Pi.single j 1)) o
  simpa using e

theorem eval_pure (a : Vec m R) (b : Vec n R) (c : Vec k R) (x : Vec m R) (y : Vec n R) :
    (pure a b c).eval x y = fun o => dot a x * dot b y * c o := by
  funext o
  simp only [eval, pure, dot, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem eval_add (T T' : Tensor m n k R) (x : Vec m R) (y : Vec n R) :
    (T + T').eval x y = T.eval x y + T'.eval x y := by
  funext o
  simp [eval, add_mul, sum_add_distrib]

@[simp] theorem eval_zero (x : Vec m R) (y : Vec n R) : (0 : Tensor m n k R).eval x y = 0 := by
  funext o
  simp [eval]

theorem eval_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (T : ι → Tensor m n k R)
    (x : Vec m R) (y : Vec n R) : (∑ t ∈ s, T t).eval x y = ∑ t ∈ s, (T t).eval x y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, eval_add, ih]

/-! Mode permutations. A permutation of the three modes changes neither the rank
nor the border rank, and the two below generate all of them. -/

/-- Exchange the two inputs. -/
def swap (T : Tensor m n k R) : Tensor n m k R := fun j i o => T i j o

/-- Rotate the modes, so that the second input becomes the first and the output the second. -/
def cycle (T : Tensor m n k R) : Tensor n k m R := fun j o i => T i j o

omit [CommRing R] in
@[simp] theorem swap_swap (T : Tensor m n k R) : T.swap.swap = T := rfl
omit [CommRing R] in
@[simp] theorem cycle_cycle_cycle (T : Tensor m n k R) : T.cycle.cycle.cycle = T := rfl

@[simp] theorem swap_pure (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    (pure a b c).swap = pure b a c := by
  funext j i o
  simp [swap, pure, mul_comm, mul_left_comm]

@[simp] theorem cycle_pure (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    (pure a b c).cycle = pure b c a := by
  funext j o i
  simp [cycle, pure, mul_comm, mul_left_comm]

theorem swap_add (T T' : Tensor m n k R) : (T + T').swap = T.swap + T'.swap := rfl
theorem cycle_add (T T' : Tensor m n k R) : (T + T').cycle = T.cycle + T'.cycle := rfl

theorem swap_sum {ι : Type*} (s : Finset ι) (T : ι → Tensor m n k R) :
    (∑ t ∈ s, T t).swap = ∑ t ∈ s, (T t).swap := by
  funext j i o
  simp [swap, Finset.sum_apply]

theorem cycle_sum {ι : Type*} (s : Finset ι) (T : ι → Tensor m n k R) :
    (∑ t ∈ s, T t).cycle = ∑ t ∈ s, (T t).cycle := by
  funext j o i
  simp [cycle, Finset.sum_apply]

/-- The tensor of a bilinear map on coordinate vectors. -/
def ofBilinear (f : Vec m R → Vec n R → Vec k R) : Tensor m n k R :=
  fun i j o => f (Pi.single i 1) (Pi.single j 1) o

end Tensor

end OpenTanuki

import OpenTanuki.Tensor.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Matrix.Mul

/-! Polynomial multiplication, convolutions, the Walsh-Hadamard transform, and twisted group
algebras. A twisted group algebra of a finite group `G` with cocycle `σ` has basis `G` and
product `g * h := σ g h (g h)`. Group algebras have `σ := 1`. Cyclic convolution is the
group algebra of a cyclic group, and dyadic convolution is the group algebra of an
elementary abelian `2`-group, with `g ⊕ h` as bitwise exclusive or. The Walsh-Hadamard
matrix diagonalizes dyadic convolution. -/

namespace OpenTanuki

variable {R : Type*} [CommRing R]

namespace Tensor

/-- The product of a polynomial of degree less than `m` and one of degree less than `n`, in the
monomial bases. -/
def polyMul (m n : ℕ) : Tensor m n (m + n - 1) R :=
  fun i j o => if i.val + j.val = o.val then 1 else 0

/-- Cyclic convolution of length `N`: the group algebra of the cyclic group of order `N`. -/
def cyclicConvolution (N : ℕ) : Tensor N N N R :=
  fun i j o => if (i.val + j.val) % N = o.val then 1 else 0

/-- Dyadic convolution of length `2 ^ n`: the group algebra of `(ℤ/2)^n`. -/
def dyadicConvolution (n : ℕ) : Tensor (2 ^ n) (2 ^ n) (2 ^ n) R :=
  fun i j o => if i.val ^^^ j.val = o.val then 1 else 0

/-- The twisted group algebra of `G` with cocycle `σ`, in the basis `G` labeled by `e`. -/
def twistedGroup {G : Type*} [Mul G] [DecidableEq G] {N : ℕ} (e : G ≃ Fin N) (σ : G → G → R) :
    Tensor N N N R :=
  fun i j o => if e.symm i * e.symm j = e.symm o then σ (e.symm i) (e.symm j) else 0

/-- The group algebra of `G`, in the basis `G` labeled by `e`. -/
def groupAlgebra {G : Type*} [Mul G] [DecidableEq G] {N : ℕ} (e : G ≃ Fin N) : Tensor N N N R :=
  twistedGroup e fun _ _ => 1

end Tensor

/-- The Walsh-Hadamard matrix of size `2 ^ n`: its `(i, j)` entry is `(-1) ^ |i ∧ j|`, where
`|i ∧ j|` counts the binary digits set in both `i` and `j`. -/
def walshHadamard (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  fun i j => (-1) ^ (∑ b : Fin n, if i.val.testBit b && j.val.testBit b then 1 else 0)

end OpenTanuki

import OpenTanuki.Tensor.Basic
import Mathlib.Data.Nat.Bitwise

/-! The Cayley-Dickson algebras. The algebra `A₀` is the ground ring with the identity
conjugation. Let `ā` denote conjugation in `A_n`. The algebra `A_{n+1}` consists of
pairs of elements of `A_n` with the product
`(a, b) (c, d) := (a c - d̄ b, d a + b c̄)` and the conjugation `(a, b)‾ := (ā, -b)`.
The basis element `e_i` of `A_{n+1}` is `(e_i, 0)` for `i < 2 ^ n` and `(0, e_{i - 2 ^ n})`
otherwise. Then `e_i e_j = s_n(i, j) e_{i ⊕ j}` with a sign `s_n(i, j) = ±1`, where `⊕` is
bitwise exclusive or. So `A_1` is the complex numbers, `A_2` the quaternions, `A_3` the
octonions, and `A_4` the sedenions over the ground ring. -/

namespace OpenTanuki

/-- The Cayley-Dickson sign `s_n(i, j)`, from the doubling formula. -/
def cdSign : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | n + 1, i, j =>
    if i < 2 ^ n then
      if j < 2 ^ n then cdSign n i j else cdSign n (j - 2 ^ n) i
    else if j < 2 ^ n then
      (if j = 0 then 1 else -1) * cdSign n (i - 2 ^ n) j
    else
      -((if j - 2 ^ n = 0 then 1 else -1) * cdSign n (j - 2 ^ n) (i - 2 ^ n))

namespace Tensor

/-- The multiplication tensor of the Cayley-Dickson algebra `A_n` of dimension `2 ^ n`. -/
def cayleyDickson (R : Type*) [CommRing R] (n : ℕ) : Tensor (2 ^ n) (2 ^ n) (2 ^ n) R :=
  fun i j o => if i.val ^^^ j.val = o.val then (cdSign n i.val j.val : R) else 0

end Tensor

end OpenTanuki

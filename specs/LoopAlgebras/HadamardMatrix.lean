module

public import specs.LoopAlgebras.Main
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The Walsh-Hadamard matrix

Source: `sources/quasilinear-loop-algebras/main.tex`, Section 2.2
(`The Walsh--Hadamard transform`). The source defines `H_N` by its
entries `(-1)^(a·b)`, with `a·b` the dot product of the binary digits
of the two indices modulo `2`. The transform `hadamard` used by the
algorithms is the recursive butterfly; the statement below shows that
it is multiplication by this matrix.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

universe u
variable {R : Type u} [CommRing R]

/-- Section 2.2: the entry `(H_N)_(a,b) = (-1)^(a·b)`, the product over
the binary digits of `-1` for each digit where both indices have a one. -/
def hadamardEntry {n : ℕ} (a b : Index n) : R :=
  ∏ i : Fin n, if a i && b i then -1 else 1

namespace Statements

/-- Section 2.2: the butterfly transform is the matrix `H_N` with
entries `(-1)^(a·b)`. -/
abbrev HadamardMatrixEntries : Prop := ∀ (n : ℕ) (x : CayleyDickson.Coordinates R n) (a : Index n),
  hadamard n x a = ∑ b : Index n, hadamardEntry a b * x b

end Statements
end MachineProofs.LoopAlgebras

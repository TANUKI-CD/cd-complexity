module

public import specs.LoopAlgebras.Main
public import proofs.LoopAlgebras.Basic
public import proofs.LoopAlgebras.Decomposition
public import proofs.LoopAlgebras.Hadamard

/-! Correctness of Algorithm `alg:loop`, stated exactly in
`specs/LoopAlgebras/Main.lean`. Resource bounds are separate obligations. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem loop_algorithm_correct (half : R) : Statements.LoopAlgorithmCorrect half := by
  intro hh n M hM x y
  rcases decomposition_multiplicative n x y with ⟨hc, hd⟩
  rw [loopAlgorithm, hadamard_product_correct half hh, hM, ← hc, ← hd]
  exact (decomposition_inverse half hh n).1 (loopProduct n x y)

end MachineProofs.LoopAlgebras.Proofs

module

public import specs.LoopAlgebras.Tensor
public import specs.LoopAlgebras.ScalarSchedule
public import specs.LoopAlgebras.Schedule
public import specs.Arithmetic.RowPrograms
public import specs.Arithmetic.Ports

/-!
# The signed-component and central-product multiplication programs

Source: `sources/quasilinear-loop-algebras/main.tex`, Algorithms
`alg:signed` and `alg:central`, Lemma `lem:signed-correctness`,
Proposition `prop:central-correctness`, and Theorem B (`thm:main-b`).
Every scalar instruction and both child workspaces are included in the
program. Index concatenation is implemented by fixed, free selections.
-/

set_option autoImplicit false

@[expose] public section
namespace MachineProofs.LoopAlgebras
open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- Algorithm `alg:signed`, after flattening its input and output rows
with `h`. Each actual outer product calls the supplied inner program. -/
noncomputable def centralSignedProgram (n m : ℕ)
    (p : Program R (Bool × Index n) (Index n))
    (q : Program R (Bool × Index m) (Index m)) :
    Program R (Bool × Index (n+m)) (Index (n+m)) :=
  selectProgram (rowProgram p q) (centralIndex n m) (centralIndex n m).symm

/-- Algorithm `alg:central` as one complete scalar arithmetic program. -/
noncomputable def centralProgram (half : R) (n m : ℕ)
    (p : Program R (Bool × Index n) (Index n))
    (q : Program R (Bool × Index m) (Index m)) :
    Program R (Bool × SignedIndex (n+m)) (SignedIndex (n+m)) :=
  loopProgram half (n+m) (centralSignedProgram n m p q)

/-- Algorithm `alg:central`, the source's split, diagonalized quotient
product, signed routine, and displayed inverse decomposition. -/
def centralAlgorithm (half : R) (n m : ℕ)
    (x y : CentralLoopCoordinates R n m) : CentralLoopCoordinates R n m :=
  loopAlgorithm half (n+m) (centralSignedProduct n m) x y

namespace Statements

/-- Lemma `lem:signed-correctness`: the actual expanded row program
computes multiplication in the signed tensor component. -/
abbrev CentralSignedProgramCorrect : Prop := ∀ n m
  (p : Program R (Bool × Index n) (Index n))
  (q : Program R (Bool × Index m) (Index m)),
  p.SeparatedProducts →
  p.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
    (fun i => input (false,i)) (fun i => input (true,i))) →
  q.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) m
    (fun i => input (false,i)) (fun i => input (true,i))) →
  (centralSignedProgram n m p q).Computes (fun input => centralSignedProduct n m
    (fun i => input (false,i)) (fun i => input (true,i)))

/-- Exact cost of Algorithm `alg:signed`: `N_m ℓ_n + p_n τ_m`. -/
abbrev CentralSignedProgramCost : Prop := ∀ n m
  (p : Program R (Bool × Index n) (Index n))
  (q : Program R (Bool × Index m) (Index m)),
  (centralSignedProgram n m p q).cost =
    2^m * (p.additions+p.fixedScalarProducts) + p.variableProducts*q.cost

/-- One enlarged outer frame, one inner temporary row/workspace, both
shared fixed pools, and the explicit coordinate-selection frame. -/
abbrev CentralSignedProgramStorage : Prop := ∀ n m
  (p : Program R (Bool × Index n) (Index n))
  (q : Program R (Bool × Index m) (Index m)),
  (centralSignedProgram n m p q).auxiliaryStorage ≤
    p.auxiliaryStorage*2^m + 2*(2^n*2^m) + 2^m + q.auxiliaryStorage + 2

/-- Proposition `prop:central-correctness`, correctness of the source
formula, under exactly the inverse-of-two condition. -/
abbrev CentralAlgorithmCorrect : Prop := ∀ half : R, half*2=1 →
  ∀ n m (x y : CentralLoopCoordinates R n m), centralAlgorithm half n m x y = centralLoopProduct n m x y

/-- Proposition `prop:central-correctness`, for the full constructed
program: correctness, the displayed exact operation bound, and storage. -/
abbrev CentralProgramCorrect : Prop := ∀ half : R, half*2=1 → ∀ n m
  (p : Program R (Bool × Index n) (Index n))
  (q : Program R (Bool × Index m) (Index m)),
  p.SeparatedProducts →
  p.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
    (fun i => input (false,i)) (fun i => input (true,i))) →
  q.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) m
    (fun i => input (false,i)) (fun i => input (true,i))) →
  (centralProgram half n m p q).Computes (fun input => centralLoopProduct n m
    (fun i => input (false,i)) (fun i => input (true,i))) ∧
  (centralProgram half n m p q).cost =
    2^m*(p.additions+p.fixedScalarProducts)+p.variableProducts*q.cost +
      3*(n+m)*(2^n*2^m)+10*(2^n*2^m) ∧
  (centralProgram half n m p q).auxiliaryStorage ≤
    p.auxiliaryStorage*2^m+20*(2^n*2^m)+2^m+q.auxiliaryStorage+2

/-- Theorem B (`thm:main-b`) in full: actual scalar arithmetic programs
for `R[Q_n*Q_m]`, uniform constants independent of both positive levels,
`O(D log N_n log N_m)` arithmetic and `O(D)` auxiliary coefficients. -/
abbrev QuasilinearCentralMultiplication : Prop := IsUnit (2 : R) →
  ∃ C_time C_space : ℕ, ∀ n m, 1 ≤ n → 1 ≤ m →
    ∃ p : Program R (Bool × SignedIndex (n+m)) (SignedIndex (n+m)),
      p.Computes (fun input => centralLoopProduct n m
        (fun i => input (false,i)) (fun i => input (true,i))) ∧
      p.cost ≤ C_time*n*m*(2^n*2^m) ∧
      p.auxiliaryStorage ≤ C_space*(2^n*2^m)

end Statements
end MachineProofs.LoopAlgebras

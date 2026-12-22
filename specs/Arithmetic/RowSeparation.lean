module

public import specs.Arithmetic.RowPrograms
public import specs.Arithmetic.Separation

/-!
# Separated products of the expanded row program

Source: `sources/quasilinear-loop-algebras/main.tex`, the proof of
Proposition `prop:central-correctness`, last paragraph: the products of
Algorithm `alg:signed` are the `p_m` products inside each of the `p_n`
inner evaluations, and their factors are linear forms in the row
factors `L̃_i(d)` and `M̃_i(d')`, hence linear in `x` and in `y`.

When the outer scalar program has separated products and the inner
program has separated products and computes a bilinear map, every
multiplication of the expanded row program multiplies a linear form in
the first operand array by a linear form in the second.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w z
variable {R : Type u} [CommRing R] {I : Type v} {O : Type w} {J : Type z}
variable [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq O] [DecidableEq J]

/-- The row expansion of a separated outer program with a separated
inner program computing a bilinear map has separated products, for
finite index sets `I`, `O` and `J`. -/
abbrev RowProgramSeparated [Fintype I] [Fintype O] : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J) (β : (J → R) →ₗ[R] (J → R) →ₗ[R] (J → R)),
  p.SeparatedProducts → q.SeparatedProducts →
  q.Computes (fun input => β (fun j => input (false, j)) (fun j => input (true, j))) →
  (rowProgram p q).SeparatedProducts

/-- Each expanded row instruction performs exactly the inner program's
products for a variable product of rows, and none otherwise. -/
abbrev RowInstructionProducts : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J) op,
  Schedule.variableProducts (rowInstruction p q op) = op.variableProducts * q.variableProducts

/-- Algorithm `alg:signed` performs `p_n p_m` multiplications of two
input-dependent quantities. -/
abbrev RowProgramProducts [Fintype O] : Prop := ∀ (p : Program R (Bool × I) O)
  (q : Program R (Bool × J) J),
  (rowProgram p q).variableProducts = p.variableProducts * q.variableProducts

end MachineProofs.Arithmetic.Statements

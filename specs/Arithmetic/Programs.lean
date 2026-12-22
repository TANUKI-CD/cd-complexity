module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Prod.Basic

/-!
# Arithmetic programs with explicit coefficient storage

This is the evaluation model for the arithmetic and auxiliary-storage
claims in Section 4 of `sources/2609.11588/main.tex` and Theorem A of
`sources/quasilinear-loop-algebras/main.tex`.

A program has read-only input registers, designated output registers,
a fixed number of reusable workspace registers, and a shared pool of
fixed coefficients. Each register and each pool entry holds one base-ring
coefficient. Assignment updates one register. The abstract machine state
retains its current value. Auxiliary storage counts both the workspace
and the fixed-coefficient pool, including precomputed shared data.
Instructions refer to pool entries by index, so repeated uses share the
same stored coefficient. The program and pool are fixed before the input
is supplied, matching the papers' precomputation convention.

Addition, subtraction, variable multiplication, and multiplication by
a fixed scalar each cost one ring operation. Copying and loading a
fixed constant cost no ring arithmetic. They still use the same finite
register space. The definition of separated products below separately
checks the bilinearity requirement on variable multiplications.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z

/-- One instruction of the papers' unit-cost arithmetic model. `ι`
indexes read-only inputs and `σ` indexes writable registers. Operands
can be read from either kind of register; destinations are writable.
`χ` indexes the read-only pool of fixed coefficients. -/
inductive Instruction (ι : Type v) (σ : Type w) (χ : Type z) where
  | constant (dst : σ) (coefficient : χ)
  | copy (dst : σ) (src : ι ⊕ σ)
  | add (dst : σ) (src₁ src₂ : ι ⊕ σ)
  | subtract (dst : σ) (src₁ src₂ : ι ⊕ σ)
  | multiply (dst : σ) (src₁ src₂ : ι ⊕ σ)
  | scale (dst : σ) (coefficient : χ) (src : ι ⊕ σ)

/-- Section 4's total arithmetic count for one instruction. -/
def Instruction.cost {ι : Type v} {σ : Type w} {χ : Type z} : Instruction ι σ χ → ℕ
  | .constant _ _ | .copy _ _ => 0
  | .add _ _ _ | .subtract _ _ _ | .multiply _ _ _ | .scale _ _ _ => 1

/-- Section 4's count `M` of products of two input-dependent quantities.
The separate `scale` constructor handles fixed-scalar multiplication. -/
def Instruction.variableProducts {ι : Type v} {σ : Type w} {χ : Type z} :
    Instruction ι σ χ → ℕ
  | .multiply _ _ _ => 1
  | _ => 0

/-- One register update, with ring operations interpreted literally. -/
def Instruction.step {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ]
    (constants : χ → R) (state : (ι ⊕ σ) → R) (op : Instruction ι σ χ) : (ι ⊕ σ) → R :=
  match op with
  | .constant dst c => Function.update state (.inr dst) (constants c)
  | .copy dst src => Function.update state (.inr dst) (state src)
  | .add dst a b => Function.update state (.inr dst) (state a + state b)
  | .subtract dst a b => Function.update state (.inr dst) (state a - state b)
  | .multiply dst a b => Function.update state (.inr dst) (state a * state b)
  | .scale dst c src => Function.update state (.inr dst) (constants c * state src)

/-- A finite arithmetic schedule. Writable registers consist of the
designated outputs `ο` and `workspace` additional base-ring coefficients.
The pool stores `constantCount` further coefficients, shared by all
instructions. Both contributions enter `auxiliaryStorage`. -/
structure Program (R : Type u) (ι : Type v) (ο : Type w) where
  constantCount : ℕ
  constants : Fin constantCount → R
  workspace : ℕ
  code : List (Instruction ι (ο ⊕ Fin workspace) (Fin constantCount))

/-- Section 4.3: auxiliary coefficient storage, including shared fixed
data, in addition to the input and output registers. -/
def Program.auxiliaryStorage {R : Type u} {ι : Type v} {ο : Type w}
    (p : Program R ι ο) : ℕ := p.constantCount + p.workspace

/-- Total arithmetic operations in the finite schedule. -/
def Program.cost {R : Type u} {ι : Type v} {ο : Type w} (p : Program R ι ο) : ℕ :=
  (p.code.map Instruction.cost).sum

/-- Total variable-variable multiplications in the finite schedule. -/
def Program.variableProducts {R : Type u} {ι : Type v} {ο : Type w}
    (p : Program R ι ο) : ℕ :=
  (p.code.map Instruction.variableProducts).sum

/-- The state just before instruction `k`. All writable registers start
at zero. Input coefficients are held in the left summand throughout. -/
def Program.prefixState {R : Type u} [CommRing R]
    {ι : Type v} {ο : Type w} [DecidableEq ι] [DecidableEq ο]
    (p : Program R ι ο) (input : ι → R) (k : ℕ) :
    (ι ⊕ (ο ⊕ Fin p.workspace)) → R :=
  (p.code.take k).foldl (Instruction.step p.constants) (Sum.elim input (fun _ => 0))

/-- Evaluate the complete program and read the designated output registers. -/
def Program.run {R : Type u} [CommRing R]
    {ι : Type v} {ο : Type w} [DecidableEq ι] [DecidableEq ο]
    (p : Program R ι ο) (input : ι → R) : ο → R :=
  fun o => p.prefixState input p.code.length (.inr (.inl o))

/-- Correctness of an arithmetic schedule for a specified function. -/
def Program.Computes {R : Type u} [CommRing R]
    {ι : Type v} {ο : Type w} [DecidableEq ι] [DecidableEq ο]
    (p : Program R ι ο) (f : (ι → R) → (ο → R)) : Prop :=
  ∀ input : ι → R, p.run input = f input

/-- Theorem `thm:intro-main`'s bilinearity condition, stated at every
variable multiplication in the actual execution. The first operand
is a fixed linear form in `x` and the second a fixed linear form in
`y`; these forms are chosen before either input is quantified.
Boolean `false` indexes the first input and `true` the second. -/
def Program.SeparatedProducts {R : Type u} [CommRing R]
    {ι : Type v} {ο : Type w} [DecidableEq ι] [DecidableEq ο]
    (p : Program R (Bool × ι) ο) : Prop :=
  ∀ (k : ℕ) (dst : ο ⊕ Fin p.workspace)
    (a b : (Bool × ι) ⊕ (ο ⊕ Fin p.workspace)),
    p.code[k]? = some (.multiply dst a b) →
    ∃ L M : (ι → R) →ₗ[R] R, ∀ x y : ι → R,
      let input := fun j : Bool × ι => if j.1 then y j.2 else x j.2
      p.prefixState input k a = L x ∧ p.prefixState input k b = M y

end MachineProofs.Arithmetic

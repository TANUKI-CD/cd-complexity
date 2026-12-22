module

public import specs.LoopAlgebras.Coefficients
public import specs.Arithmetic.CoefficientExtension
public import specs.Arithmetic.Counts
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# The scalar schedule and its actual register invariant

Source: `sources/quasilinear-loop-algebras/main.tex`, Theorem
`thm:schedule`, parts (i)--(iii). The finite quadratic coefficient
model has already expanded the CD procedure into base-ring instructions.
The harmless normalization below replaces constant loads by zero loads;
separation ensures that no product operand changes, and a bilinear output
has no constant term. Counts and register storage are preserved, with
one explicitly stored zero added to the coefficient pool.
-/

set_option autoImplicit false

@[expose] public section
namespace MachineProofs.LoopAlgebras
open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- Replace a scalar constant assignment by a zero assignment and
embed fixed multipliers in the enlarged shared coefficient pool. -/
def scalarInstruction {n : ℕ} (p : Program R (Bool × Index n) (Index n)) :
    Instruction (Bool × Index n) (Index n ⊕ Fin p.workspace) (Fin p.constantCount) →
    Instruction (Bool × Index n) (Index n ⊕ Fin p.workspace) (Fin (p.constantCount+1))
  | .constant d _ => .constant d (Fin.last p.constantCount)
  | .copy d a => .copy d a
  | .add d a b => .add d a b
  | .subtract d a b => .subtract d a b
  | .multiply d a b => .multiply d a b
  | .scale d c a => .scale d c.castSucc a

/-- The source's scalar schedule `E_n`, with only zero assignments.
The original fixed multipliers remain in the same shared pool. -/
abbrev scalarProgram {n : ℕ} (p : Program R (Bool × Index n) (Index n)) :
    Program R (Bool × Index n) (Index n) where
  constantCount := p.constantCount+1
  constants := Fin.lastCases 0 p.constants
  workspace := p.workspace
  code := p.code.map (scalarInstruction p)

/-- Part (i)'s generating scalar functions: original operand coordinates
and the input-dependent products performed by this actual program. -/
def scalarRegisterSpan {n : ℕ} (p : Program R (Bool × Index n) (Index n)) :
    Submodule R (PairFunction R (Index n)) :=
  Submodule.span R
    (Set.range (fun j : Bool × Index n => fun x y : Index n → R => if j.1 then y j.2 else x j.2) ∪
     Set.range (p.productFunction))

/-- The only constant assignments in `E_n` load zero. -/
def ZeroAssignments {n : ℕ} (p : Program R (Bool × Index n) (Index n)) : Prop :=
  ∀ d c, Instruction.constant d c ∈ p.code → p.constants c = 0

/-- The three finite, checkable contracts of Theorem `thm:schedule` (i).
Product forms are indexed by actual product sites, tying them to the
execution instead of merely asserting a numerical tensor-rank bound. -/
def ScalarScheduleContract {n : ℕ} (p : Program R (Bool × Index n) (Index n)) : Prop :=
  ZeroAssignments p ∧ p.SeparatedProducts ∧
  (∀ k, k ≤ p.code.length → ∀ r, p.registerFunction k r ∈ scalarRegisterSpan p) ∧
  ∃ (L M : p.productSites → (Index n → R) →ₗ[R] R)
    (weights : p.productSites → CayleyDickson.Coordinates R n),
    (∀ k, p.productFunction k.val = fun x y => L k x * M k y) ∧
    ∀ x y, CayleyDickson.multiply (fun _ => (-1 : R)) n x y =
      ∑ k, (L k x * M k y) • weights k

namespace Statements

/-- Part (ii)'s index set contains exactly `p_n` actual product sites. -/
abbrev ScalarProductCount : Prop := ∀ n (p : Program R (Bool × Index n) (Index n)),
  Fintype.card p.productSites = p.variableProducts

/-- A normalized scalar instruction is precisely the scalar instance
of the ordered coefficient interpreter. -/
abbrev ScalarNormalizationStep : Prop := ∀ n (p : Program R (Bool × Index n) (Index n)) op state,
  Instruction.step (scalarProgram p).constants state (scalarInstruction p op) =
    Instruction.coefficientStep p.constants (LinearMap.mul R R) state op

/-- The correspondence holds at every actual instruction prefix. -/
abbrev ScalarNormalizationPrefix : Prop := ∀ n (p : Program R (Bool × Index n) (Index n)) k input,
  (scalarProgram p).prefixState input k =
    Schedule.coefficientExecute p.constants (LinearMap.mul R R) (p.code.take k)
      (Sum.elim input (fun _ => 0))

/-- Normalization preserves any separated program's bilinear output. -/
abbrev ScalarNormalizationCorrect : Prop := ∀ n (p : Program R (Bool × Index n) (Index n)),
  p.SeparatedProducts → ∀ (f : (Index n → R) →ₗ[R] (Index n → R) →ₗ[R] (Index n → R)),
  p.Computes (fun input => f (fun i => input (false,i)) (fun i => input (true,i))) →
  (scalarProgram p).Computes (fun input => f (fun i => input (false,i)) (fun i => input (true,i)))

/-- The operand-linear forms at multiplication sites are preserved in
their original order, and every normalized constant assignment is zero. -/
abbrev ScalarNormalizationSeparated : Prop := ∀ n (p : Program R (Bool × Index n) (Index n)),
  p.SeparatedProducts → (scalarProgram p).SeparatedProducts ∧ ZeroAssignments (scalarProgram p)

/-- The same arithmetic and product counts, and one stored zero. -/
abbrev ScalarNormalizationCounts : Prop := ∀ n (p : Program R (Bool × Index n) (Index n)),
  (scalarProgram p).cost = p.cost ∧ (scalarProgram p).variableProducts = p.variableProducts ∧
  (scalarProgram p).auxiliaryStorage = p.auxiliaryStorage+1

/-- The proof of Theorem `thm:schedule` (i): `L_i(a)` is computed from
the first operand alone and `M_i(a')` from the second, for every actual
register prefix. -/
abbrev ScalarRegisterInvariant : Prop := ∀ n (p : Program R (Bool × Index n) (Index n)),
  ZeroAssignments p → ∀ k, k ≤ p.code.length → ∀ r,
    p.registerFunction k r ∈ scalarRegisterSpan p

/-- Theorem `thm:schedule` (i): actual ordered product forms
and their exact output reconstruction (equation `eq:bilinear-identity`),
combined with the register invariant. -/
abbrev ScalarScheduleContractCorrect : Prop := ∀ n (p : Program R (Bool × Index n) (Index n)),
  ZeroAssignments p → p.SeparatedProducts →
  p.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
    (fun i => input (false,i)) (fun i => input (true,i))) → ScalarScheduleContract p

/-- Theorem `thm:schedule` (i)--(iii), uniformly over all positive
levels: an actual scalar program, its full contract, `τ_n≤C n2^n`
(equation `eq:scalar-schedule-cost`),
and `C'2^n` auxiliary coefficients including the shared pool. -/
abbrev StandardScalarSchedules : Prop := IsUnit (2 : R) →
  ∃ C_time C_space : ℕ, ∀ n, 1 ≤ n →
    ∃ p : Program R (Bool × Index n) (Index n),
      p.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
        (fun i => input (false,i)) (fun i => input (true,i))) ∧
      ScalarScheduleContract p ∧ p.cost ≤ C_time*n*2^n ∧
      p.auxiliaryStorage ≤ C_space*2^n

end Statements
end MachineProofs.LoopAlgebras

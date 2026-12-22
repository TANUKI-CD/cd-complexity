module

public import specs.«2609.11588».KernelStep

/-!
# The complete recursive kernel as a base-ring program

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`,
the time recurrence in Section 4, and Proposition `prop:workspace`.

The family below expands every recursive call to a finite instruction
list over the original ring `R`. At each positive step the two calls
share one child frame and one child coefficient pool. Coefficients of
the fixed finite `R`-algebra `S` use a generating set, without requiring
a free module or unique representatives. The constants in the bounds
are uniform, deliberately larger than the source's optimized counts.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The level-zero and level-one kernel branches write zero into
each output coordinate. Their single fixed zero is counted in storage. -/
noncomputable def kernelZeroProgram (model : CoefficientModel R S) (n : ℕ) :
    KernelChildProgram model n :=
  tabulateProgram 1 (fun _ => 0) (fun _ => .constant 0)

/-- Algorithm `alg:multiplication`'s kernel, fully expanded over `R`.
The level-two branch is the actual nonrecursive program; higher levels
are the complete two-call schedule. All square roots are fixed in `S`. -/
noncomputable def kernelProgram (model : CoefficientModel R S) (μ : ℕ → R)
    (half : S) (ρ ρinv : ℕ → S) : (n : ℕ) → KernelChildProgram model n
  | 0 => kernelZeroProgram model 0
  | 1 => kernelZeroProgram model 1
  | 2 => nonrecursiveExtensionProgram model μ 1
  | n + 3 => kernelStepProgram model μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2)
      (kernelProgram model μ half ρ ρinv (n + 2))

/-- A uniform time constant for the fixed generator model. It depends
on `S` and its chosen generators, and is independent of the tower level. -/
def kernelTimeConstant (model : CoefficientModel R S) : ℕ :=
  17 * model.dimension ^ 2 + 6 * model.dimension ^ 3

/-- A uniform storage constant, including all fixed coefficients,
initialization zeros, saved plus results, and preparation buffers. -/
def kernelStorageConstant (model : CoefficientModel R S) : ℕ :=
  12 * model.dimension ^ 3 + 26 * model.dimension ^ 2 + 18 * model.dimension + 10

namespace Statements

/-- Actual values and exact costs of the two zero branches. Loading
zero needs no arithmetic and introduces no variable multiplication. -/
abbrev KernelZeroProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (n : ℕ),
  (kernelZeroProgram model n).Computes (fun _ _ => 0) ∧
  (kernelZeroProgram model n).cost = 0 ∧
  (kernelZeroProgram model n).variableProducts = 0 ∧
  (kernelZeroProgram model n).auxiliaryStorage = 1

/-- Decoding the zero branch gives zero in `S`, even when coefficient
representatives in the finite-generator model are not unique. -/
abbrev KernelZeroProgramDecode : Prop := ∀ (model : CoefficientModel R S) (n : ℕ)
  (input : (Bool × CoefficientIndex model n) → R),
  decodeArray model ((kernelZeroProgram model n).run input) = 0

/-- The actual `R` program implements the source's recursively defined
kernel on every representative of its two `S`-valued inputs. This is
execution correctness; identifying this value with the alternating
product additionally uses `KernelParameters` and imaginary inputs. -/
abbrev KernelProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half : S) (ρ ρinv : ℕ → S) (n : ℕ)
  (input : (Bool × CoefficientIndex model n) → R),
  decodeArray model ((kernelProgram model μ half ρ ρinv n).run input) =
    recursiveAlternating (fun k => algebraMap R S (μ k)) half ρ ρinv n
      (decodeArray model (fun i => input (false, i)))
      (decodeArray model (fun i => input (true, i)))

/-- Every variable multiplication in the fully expanded kernel
has a fixed first-input linear form and a fixed second-input linear
form, including multiplications inside both reused recursive calls. -/
abbrev KernelProgramSeparated : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half : S) (ρ ρinv : ℕ → S) (n : ℕ),
  (kernelProgram model μ half ρ ρinv n).SeparatedProducts

/-- Exact variable-product count for this uniform implementation.
It solves the two-call recurrence with six lower-coordinate product
families, each expanded into `dimension²` base-ring products. Natural
subtraction makes the formula zero at levels zero and one. -/
abbrev KernelProgramVariableProducts : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half : S) (ρ ρinv : ℕ → S) (n : ℕ),
  (kernelProgram model μ half ρ ρinv n).variableProducts =
    3 * model.dimension ^ 2 * (n - 1) * 2 ^ n

/-- The fully expanded instruction list uses at most `C n 2^n`
base-ring operations and `C' 2^n` auxiliary base-ring coefficients.
Storage counts every shared fixed coefficient pool, not just writable
temporaries. The constants above depend only on the finite model. -/
abbrev KernelProgramResources : Prop := ∀ (model : CoefficientModel R S) (μ : ℕ → R)
  (half : S) (ρ ρinv : ℕ → S) (n : ℕ),
  (kernelProgram model μ half ρ ρinv n).cost ≤ kernelTimeConstant model * n * 2 ^ n ∧
  (kernelProgram model μ half ρ ρinv n).auxiliaryStorage ≤ kernelStorageConstant model * 2 ^ n

end Statements
end MachineProofs.CayleyDickson

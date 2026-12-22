module

public import specs.Arithmetic.NewForms
public import Mathlib.Data.Fintype.Prod

/-!
# Distinct required coordinate sums and differences

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10. The input factors require one sum for each
independent real/imaginary coordinate pair. The transposed
output blocks require both the sum and difference for each
pair. All these forms are nonzero, pairwise distinct up to
fixed scaling, and unavailable up to scaling from a single
input coordinate or the initial zero. This verifies the
independence conditions of the source's new-form argument.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe v
variable {κ : Type v}

/-- The source pair form `x_(0,i) ± x_(1,i)`: the Boolean
flag is false for a sum and true for a difference. -/
def coordinatePairForm (i : Bool × κ) : (Bool × κ → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (false, i.2) + (if i.1 then (-1 : ℝ) else 1) • LinearMap.proj (true, i.2)

/-- Original coordinate forms and a shared zero, before any
addition or subtraction in the source linear programs. -/
noncomputable def coordinateInputForms [Fintype κ] : List ((Bool × κ → ℝ) →ₗ[ℝ] ℝ) :=
  0 :: Finset.univ.toList.map (fun i : Bool × κ => LinearMap.proj i)

namespace Statements

/-- Each required coordinate sum or difference is nonzero. -/
abbrev CoordinatePairFormNonzero [DecidableEq κ] : Prop := ∀ i : Bool × κ, coordinatePairForm i ≠ 0

/-- The `2q` sum/difference forms are pairwise
nonproportional, including opposite flags at the same pair. -/
abbrev CoordinatePairFormsDistinct [DecidableEq κ] : Prop := ∀ i j : Bool × κ, i ≠ j →
  ¬formMultiple (coordinatePairForm i) (coordinatePairForm j)

/-- No required sum or difference is a scalar multiple
of a single original input coordinate. -/
abbrev CoordinatePairFormNotInput [DecidableEq κ] : Prop := ∀ (i port : Bool × κ),
  ¬formMultiple (coordinatePairForm i) (LinearMap.proj port)

/-- None of the target classes is present in the actual
initial list of coordinate forms and zero. -/
abbrev CoordinatePairFormsInitiallyAbsent [Fintype κ] [DecidableEq κ] : Prop :=
  seenFormIndices (coordinatePairForm (κ := κ)) coordinateInputForms = ∅

end Statements
end MachineProofs.Arithmetic

module

public import specs.Arithmetic.CoordinateForms

/-!
# Addition lower bounds for linear straight-line programs

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10. The linear programs in that proposition allow
copies, reuse and free fixed real scalings, with one charge per
binary addition or subtraction. The semantic instruction trace
below records every generated linear form, so earlier values
can be reused arbitrarily. Zero initialization is free.
The new-form bound applies to any such trace, independently
of its chosen temporary storage or order of intermediate values.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {κ : Type v}

/-- A source linear program as its finite semantic trace.
Every input reference must name a previously available form.
Only the binary add/subtract constructors increase the count. -/
inductive LinearFormProgram (initial : List V) : List V → ℕ → Prop where
  | start : LinearFormProgram initial initial 0
  | copy {values : List V} {count : ℕ} (previous : LinearFormProgram initial values count)
      (value : V) (available : value ∈ values) : LinearFormProgram initial (values ++ [value]) count
  | scale {values : List V} {count : ℕ} (previous : LinearFormProgram initial values count)
      (a : ℝ) (value : V) (available : value ∈ values) : LinearFormProgram initial (values ++ [a • value]) count
  | zero {values : List V} {count : ℕ} (previous : LinearFormProgram initial values count) :
      LinearFormProgram initial (values ++ [0]) count
  | add {values : List V} {count : ℕ} (previous : LinearFormProgram initial values count)
      (left right : V) (leftAvailable : left ∈ values) (rightAvailable : right ∈ values) :
      LinearFormProgram initial (values ++ [left + right]) (count + 1)
  | subtract {values : List V} {count : ℕ} (previous : LinearFormProgram initial values count)
      (left right : V) (leftAvailable : left ∈ values) (rightAvailable : right ∈ values) :
      LinearFormProgram initial (values ++ [left - right]) (count + 1)

namespace Statements

/-- A valid source linear program introduces at most one
pairwise nonproportional nonzero target class per charged step. -/
abbrev GeneratedFormCountBound [Fintype κ] : Prop := ∀ targets : κ → V,
  (∀ i, targets i ≠ 0) →
  (∀ i j, i ≠ j → ¬formMultiple (targets i) (targets j)) →
  ∀ (initial values : List V) (count : ℕ), LinearFormProgram initial values count →
    (seenFormIndices targets values).card ≤ (seenFormIndices targets initial).card + count

/-- If all required classes are initially absent and finally
represented, the actual linear-program addition count is at
least the number of required target classes. -/
abbrev GeneratedFormAdditionLowerBound [Fintype κ] : Prop := ∀ targets : κ → V,
  (∀ i, targets i ≠ 0) →
  (∀ i j, i ≠ j → ¬formMultiple (targets i) (targets j)) →
  ∀ (initial values : List V) (count : ℕ), LinearFormProgram initial values count →
  seenFormIndices targets initial = ∅ →
  (∀ i, ∃ value ∈ values, formMultiple (targets i) value) → Fintype.card κ ≤ count

/-- Each source input program producing its `q` required
coordinate sums, even up to nonzero fixed scalings, needs
at least `q` additions/subtractions. -/
abbrev CoordinateSumAdditionLowerBound [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (values : List ((Bool × κ → ℝ) →ₗ[ℝ] ℝ)) (count : ℕ),
    LinearFormProgram coordinateInputForms values count →
    (∀ i : κ, ∃ value ∈ values, formMultiple (coordinatePairForm (false, i)) value) →
      Fintype.card κ ≤ count

/-- The transposed source blocks require both the sum and
difference of each pair. Producing these `2q` target classes
needs at least `2q` additions/subtractions. -/
abbrev CoordinatePairAdditionLowerBound [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (values : List ((Bool × κ → ℝ) →ₗ[ℝ] ℝ)) (count : ℕ),
    LinearFormProgram coordinateInputForms values count →
    (∀ i : Bool × κ, ∃ value ∈ values, formMultiple (coordinatePairForm i) value) →
      2 * Fintype.card κ ≤ count

end Statements
end MachineProofs.Arithmetic

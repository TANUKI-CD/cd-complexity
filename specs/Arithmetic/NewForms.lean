module

public import specs.Arithmetic.FineCounts
public import Mathlib.Data.Finset.Card

/-!
# New linear forms up to free fixed scaling

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10, the first-appearance argument for required
input sums and for transposed output sums and differences.
The vector space below will be a space of linear forms.
Distinct nonzero target forms are compared up to multiplication
by an arbitrary real scalar. Free copying and scaling create
no new such target class, while one new value can supply at
most one previously missing target class. Allowing the new
value to be arbitrary makes this last bound applicable to
both addition and subtraction without restricting their inputs.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {κ : Type v}

/-- A target is available up to a free fixed real scaling.
The scalar may be zero; a nonzero target forces it nonzero. -/
def formMultiple (target value : V) : Prop := ∃ a : ℝ, target = a • value

/-- Required target indices already represented, up to fixed
scaling, among the finitely many values generated so far. -/
noncomputable def seenFormIndices [Fintype κ] (targets : κ → V) (values : List V) : Finset κ := by
  classical
  exact Finset.univ.filter (fun i => ∃ value ∈ values, formMultiple (targets i) value)

namespace Statements

/-- A nonzero fixed output scaling preserves exactly the
represented projective class, as for signed transpose columns. -/
abbrev FormMultipleNonzeroScale : Prop := ∀ (a : ℝ), a ≠ 0 → ∀ target value : V,
  formMultiple (a • target) value ↔ formMultiple target value

/-- Appending one generated value adds precisely the targets
represented by that value, with reuse recorded by set union. -/
abbrev SeenFormAppend [Fintype κ] : Prop := by
  classical
  exact ∀ (targets : κ → V) (values : List V) (value : V),
    seenFormIndices targets (values ++ [value]) =
      seenFormIndices targets values ∪ Finset.univ.filter (fun i => formMultiple (targets i) value)

/-- If required nonzero targets are pairwise nonproportional,
one newly generated value can first represent at most one of
them. This is the source's one-new-form bound per addition. -/
abbrev SeenFormAppendCard [Fintype κ] : Prop := ∀ targets : κ → V,
  (∀ i, targets i ≠ 0) →
  (∀ i j, i ≠ j → ¬formMultiple (targets i) (targets j)) →
  ∀ (values : List V) (value : V),
    (seenFormIndices targets (values ++ [value])).card ≤ (seenFormIndices targets values).card + 1

/-- A free fixed scaling introduces no target class beyond
the unscaled value, including multiplication by zero. -/
abbrev SeenFormScale [Fintype κ] : Prop := ∀ (targets : κ → V) (values : List V) (a : ℝ) (value : V),
  seenFormIndices targets (values ++ [a • value]) ⊆ seenFormIndices targets (values ++ [value])

/-- Zero initialization creates none of the required nonzero
target forms. This also handles zero fixed scaling. -/
abbrev SeenFormZero [Fintype κ] : Prop := ∀ targets : κ → V, (∀ i, targets i ≠ 0) →
  ∀ values : List V, seenFormIndices targets (values ++ [0]) = seenFormIndices targets values

/-- Copying an earlier value preserves exactly the set of
already represented targets, with no charge for reuse. -/
abbrev SeenFormCopy [Fintype κ] : Prop := ∀ (targets : κ → V) (values : List V) (value : V), value ∈ values →
  seenFormIndices targets (values ++ [value]) = seenFormIndices targets values

end Statements
end MachineProofs.Arithmetic

module

public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Grouping a finite-support sum by fibers

Source: `sources/2610.26737/main.tex`, Section 2.1, the
height-normalization argument grouping extension places above
each base place. Only finitely many local terms are nonzero.
This elementary finite-sum identity records the regrouping
without choosing any enumeration of the ambient place sets.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w

/-- A finite-support sum is the sum over fibers of any
index map, even when the ambient index sets are infinite. -/
abbrev FiniteSupportFiberSum {α : Type u} {β : Type v} {M : Type w} [AddCommMonoid M] : Prop :=
  ∀ (value : α → M) (restriction : α → β), value.HasFiniteSupport →
    (∑ᶠ a : α, value a) = ∑ᶠ b : β, ∑ᶠ a : {a // restriction a = b}, value a.val

end MachineProofs.Arithmetic.Statements

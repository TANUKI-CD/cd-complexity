module

public import specs.Arithmetic.ReadArrays
public import Mathlib.Data.Fintype.BigOperators

/-!
# Executed row schedules in dependency order

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1,
the ordered evaluation of its input forms, cross products and
output reconstruction. A register's integer level records the
source stage where it is assigned. Each row may read original
inputs and strictly earlier register levels. The compiler emits
each row once, in increasing level order, and the lemmas below
verify actual sequential execution and exact instruction counts.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z

/-- Every writable register read by a row was assigned at an
earlier source stage. Read-only original inputs are unrestricted. -/
def ArrayEarlierReads {ι : Type v} {σ : Type w} {χ : Type z}
    (level : σ → ℕ) (rows : σ → InputOperation (ι ⊕ σ) χ) : Prop :=
  ∀ (r s : σ), .inr s ∈ (rows r).reads → level s < level r

/-- The actual assignments of one integer level, with one row
for every register of that level and no other assignments. -/
noncomputable def levelArray {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ]
    (level : σ → ℕ) (rows : σ → InputOperation (ι ⊕ σ) χ) (k : ℕ) : Schedule ι σ χ := by
  classical
  exact readArray (Finset.univ : Finset {r : σ // level r = k}).toList Subtype.val (fun r => rows r.val)

/-- Actual executed stages with levels less than `n`, in their
dependency order. All copies, scales and arithmetic rows remain
literal instructions of the same register machine. -/
noncomputable def stagedArray {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ]
    (level : σ → ℕ) (rows : σ → InputOperation (ι ⊕ σ) χ) : ℕ → Schedule ι σ χ
  | 0 => []
  | n + 1 => stagedArray level rows n ++ levelArray level rows n

namespace Statements

/-- Strictly earlier reads imply that the rows of one level
are frozen while that level's actual assignments execute. -/
abbrev LevelArrayFrozen {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ] : Prop :=
  ∀ (level : σ → ℕ) (rows : σ → InputOperation (ι ⊕ σ) χ), ArrayEarlierReads level rows → ∀ k : ℕ,
    ArrayReadsFrozen (Finset.univ : Finset {r : σ // level r = k}).toList
      Subtype.val (fun r => rows r.val)

/-- An actual prefix computes the source model at every
register whose level has been reached, from arbitrary prior
writable contents and the specified original inputs. -/
abbrev StagedArrayPrefixCorrect {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ]
    [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (level : σ → ℕ) (rows : σ → InputOperation (ι ⊕ σ) χ),
    ArrayEarlierReads level rows → ∀ (input : ι → R) (model : σ → R),
    (∀ r, (rows r).eval constants (Sum.elim input model) = model r) →
    ∀ (state : ι ⊕ σ → R), (∀ a, state (.inl a) = input a) →
    ∀ (n : ℕ) (r : σ), level r < n →
      Schedule.execute constants (stagedArray level rows n) state (.inr r) = model r

/-- Running through all assigned levels computes every named
source register, with no assumption about its prior contents. -/
abbrev StagedArrayCorrect {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ]
    [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (level : σ → ℕ) (rows : σ → InputOperation (ι ⊕ σ) χ),
    ArrayEarlierReads level rows → ∀ (input : ι → R) (model : σ → R),
    (∀ r, (rows r).eval constants (Sum.elim input model) = model r) →
    ∀ n : ℕ, (∀ r, level r < n) → ∀ (state : ι ⊕ σ → R),
    (∀ a, state (.inl a) = input a) → ∀ r,
      Schedule.execute constants (stagedArray level rows n) state (.inr r) = model r

/-- Each instruction contributes its charge once at its row's
level. This applies to `M,A,E` and the value-aware fine costs
on the actual coefficient pool, without a detached cost oracle. -/
abbrev StagedArrayCounter {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ] : Prop :=
  ∀ (level : σ → ℕ) (rows : σ → InputOperation (ι ⊕ σ) χ)
    (charge : Instruction ι σ χ → ℕ) (n : ℕ),
    ((stagedArray level rows n).map charge).sum =
      ∑ r : σ, if level r < n then charge ((rows r).emitAt r) else 0

end Statements
end MachineProofs.Arithmetic

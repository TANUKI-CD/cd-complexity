module

public import specs.Arithmetic.LinearGraphSink

/-!
# Unary and binary instruction edges

Source: the linear programs of `sources/literature/FastCD2026/paper.pdf`,
Proposition 4.1, pp. 9–10, represented using Definitions 1–2
and 6 of `sources/literature/KKB1986/paper.pdf`, pp. 3–6.
A fixed scaling contributes one incoming edge; a sum or
difference contributes two, combining coefficients when both
operands name the same earlier vertex. These identities show
that the graph instruction has the exact requested value and
uses no more than the trace's charged number of additions.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe v w
variable {V : Type v}

/-- One incoming edge for the free fixed-scalar instruction. -/
noncomputable def linearGraphUnaryIncoming (source : V) (scalar : ℝ) : V → ℝ := by
  classical
  exact fun vertex => if vertex = source then scalar else 0

/-- The two coefficients of a binary instruction. If its
parents coincide, their labels are added on the single edge. -/
noncomputable def linearGraphBinaryIncoming (left right : V) (a b : ℝ) : V → ℝ := by
  classical
  exact fun vertex => (if vertex = left then a else 0) + (if vertex = right then b else 0)

namespace Statements

/-- A nonzero unary scalar gives exactly one incoming edge. -/
abbrev LinearGraphUnarySupport [Fintype V] : Prop := by
  classical
  exact ∀ (source : V) (scalar : ℝ), scalar ≠ 0 →
    linearGraphIncomingSupport (linearGraphUnaryIncoming source scalar) = {source}

/-- The unary vertex computes exactly the scaled old value. -/
abbrev LinearGraphUnarySum [Fintype V] {W : Type w} [AddCommGroup W] [Module ℝ W] : Prop :=
  ∀ (source : V) (scalar : ℝ) (form : V → W),
    (∑ vertex : V, linearGraphUnaryIncoming source scalar vertex • form vertex) = scalar • form source

/-- Only the two named parents can have nonzero binary
coefficients, even when coefficients cancel or parents coincide. -/
abbrev LinearGraphBinarySupport [Fintype V] : Prop := by
  classical
  exact ∀ (left right : V) (a b : ℝ),
    linearGraphIncomingSupport (linearGraphBinaryIncoming left right a b) ⊆ {left, right}

/-- A binary instruction needs at most one addition under
the graph's indegree-minus-one convention. -/
abbrev LinearGraphBinaryCost [Fintype V] : Prop := ∀ (left right : V) (a b : ℝ),
  (linearGraphIncomingSupport (linearGraphBinaryIncoming left right a b)).card - 1 ≤ 1

/-- The graph's binary weighted sum is the requested linear
combination, including repeated references to an old value. -/
abbrev LinearGraphBinarySum [Fintype V] {W : Type w} [AddCommGroup W] [Module ℝ W] : Prop :=
  ∀ (left right : V) (a b : ℝ) (form : V → W),
    (∑ vertex : V, linearGraphBinaryIncoming left right a b vertex • form vertex) =
      a • form left + b • form right

/-- Distinct parents and a nonzero first coefficient ensure
the new computed vertex has a nonzero incoming edge. -/
abbrev LinearGraphBinaryNonzero : Prop := ∀ (left right : V) (a b : ℝ),
  left ≠ right → a ≠ 0 → ∃ vertex, linearGraphBinaryIncoming left right a b vertex ≠ 0

/-- Repeated-parent binary instructions are unary with
the sum of their coefficients; subtraction may become zero. -/
abbrev LinearGraphBinarySameParent : Prop := ∀ (source : V) (a b : ℝ),
  linearGraphBinaryIncoming source source a b = linearGraphUnaryIncoming source (a + b)

end Statements
end MachineProofs.Arithmetic

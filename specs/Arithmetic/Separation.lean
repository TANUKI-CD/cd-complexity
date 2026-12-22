module

public import specs.Arithmetic.Calls
public import Mathlib.LinearAlgebra.Pi

/-!
# Separated products through sequential calls and linear preparation

Source: `sources/2609.11588/main.tex`, Theorem `thm:intro-main`,
the two-call recursion in Algorithm `alg:multiplication`, and the
bilinearity argument in Section 4.

An intermediate frame may contain saved bilinear results. Separation
is therefore tracked from an arbitrary family of current states,
parameterized by the original two operands. A child call initializes
its writable frame and reads fixed linear transformations of those
original operands. Its multiplication forms compose with those linear
maps, so workspace reuse preserves separation at every actual prefix.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z a b v' w'

/-- Separated products from a specified family of current states.
The two original operands have index type `α`; the current schedule
may have different input ports and arbitrary old writable values. -/
def Schedule.SeparatedFrom {R : Type u} [CommRing R] {α : Type a}
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ]
    (constants : χ → R) (code : Schedule ι σ χ)
    (states : (α → R) → (α → R) → (ι ⊕ σ) → R) : Prop :=
  ∀ (k : ℕ) (d : σ) (a b : ι ⊕ σ), code[k]? = some (.multiply d a b) →
    ∃ L M : (α → R) →ₗ[R] R, ∀ x y : α → R,
      Schedule.execute constants (code.take k) (states x y) a = L x ∧
      Schedule.execute constants (code.take k) (states x y) b = M y

/-- Place an initialized complete-program call in a parent frame,
sharing the parent's constant pool through the given index map. -/
noncomputable def Program.placedCall {R : Type u} {ι : Type v} {ο : Type w}
    [Fintype ο] {ι' : Type v'} {σ' : Type w'} {χ : Type z}
    (p : Program R ι ο) (inputs : ι → ι' ⊕ σ') (work : (ο ⊕ Fin p.workspace) → σ')
    (coefficients : Option (Fin p.constantCount) → χ) : Schedule ι' σ' χ :=
  p.callSchedule.map (Instruction.place inputs work coefficients)

namespace Statements

/-- The main symbolic separation property is the zero-initialized
specialization of the state-family invariant. -/
abbrev SeparatedFromZero {R : Type u} [CommRing R] {α : Type a}
    {σ : Type w} {χ : Type z} [DecidableEq α] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (code : Schedule (Bool × α) σ χ),
    Schedule.SeparatedProducts constants code ↔
      Schedule.SeparatedFrom constants code (fun x y =>
        Sum.elim (fun j => if j.1 then y j.2 else x j.2) (fun _ => 0))

/-- Stages with no variable multiplication preserve separation from
any old-state family, including saved nonlinear intermediate values. -/
abbrev SeparatedFromNoProducts {R : Type u} [CommRing R] {α : Type a}
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (code : Schedule ι σ χ)
    (states : (α → R) → (α → R) → (ι ⊕ σ) → R),
    Schedule.variableProducts code = 0 → Schedule.SeparatedFrom constants code states

/-- Separation of consecutive stages composes on their actual
execution states and instruction prefixes. -/
abbrev SeparatedFromAppend {R : Type u} [CommRing R] {α : Type a}
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (first second : Schedule ι σ χ)
    (states : (α → R) → (α → R) → (ι ⊕ σ) → R),
    Schedule.SeparatedFrom constants first states →
    Schedule.SeparatedFrom constants second (fun x y => Schedule.execute constants first (states x y)) →
    Schedule.SeparatedFrom constants (first ++ second) states

/-- Safe placement transfers the state-family certificate to the
parent's actual instructions, without assumptions on other frames. -/
abbrev PlacedSeparatedFrom {R : Type u} [CommRing R] {α : Type a}
    {ι : Type v} {σ : Type w} {χ : Type z} {ι' : Type v'} {σ' : Type w'} {χ' : Type b}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ι'] [DecidableEq σ'] : Prop :=
  ∀ (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ'), SafePlacement inputs work →
    ∀ (constants : χ' → R) (code : Schedule ι σ χ)
      (states : (α → R) → (α → R) → (ι' ⊕ σ') → R),
      Schedule.SeparatedFrom (constants ∘ coefficients) code
        (fun x y => states x y ∘ placeAddresses inputs work) →
      Schedule.SeparatedFrom constants (code.map (Instruction.place inputs work coefficients)) states

/-- An initialized call preserves the child's separated products when
its two input arrays are fixed linear maps of the original operands.
The initial writable values may depend on both operands arbitrarily. -/
abbrev ProgramCallSeparatedFrom {R : Type u} [CommRing R] {α : Type a} {β : Type b}
    {ο : Type w} [DecidableEq β] [DecidableEq ο] [Fintype ο] : Prop :=
  ∀ p : Program R (Bool × β) ο, p.SeparatedProducts →
    ∀ (A B : (α → R) →ₗ[R] (β → R))
      (states : (α → R) → (α → R) → ((Bool × β) ⊕ (ο ⊕ Fin p.workspace)) → R),
      (∀ (x y : α → R) (j : β), states x y (.inl (false, j)) = A x j ∧
        states x y (.inl (true, j)) = B y j) →
      Schedule.SeparatedFrom p.callConstants p.callSchedule states

/-- Actual execution correctness of a placed initialized child call. -/
abbrev PlacedProgramCallCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [DecidableEq ι] [DecidableEq ο] [Fintype ο] {ι' : Type v'} {σ' : Type w'} {χ : Type z}
    [DecidableEq ι'] [DecidableEq σ'] : Prop :=
  ∀ (p : Program R ι ο) (inputs : ι → ι' ⊕ σ') (work : (ο ⊕ Fin p.workspace) → σ')
    (coefficients : Option (Fin p.constantCount) → χ), SafePlacement inputs work →
    ∀ constants : χ → R, constants ∘ coefficients = p.callConstants →
      ∀ (state : (ι' ⊕ σ') → R) (o : ο),
        Schedule.execute constants (p.placedCall inputs work coefficients) state (.inr (work (.inl o))) =
          p.run (fun i => state (inputs i)) o

/-- A placed call preserves every register outside its writable frame. -/
abbrev PlacedProgramCallOutside {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [Fintype ο] {ι' : Type v'} {σ' : Type w'} {χ : Type z} [DecidableEq ι'] [DecidableEq σ'] : Prop :=
  ∀ (p : Program R ι ο) (inputs : ι → ι' ⊕ σ') (work : (ο ⊕ Fin p.workspace) → σ')
    (coefficients : Option (Fin p.constantCount) → χ) (constants : χ → R)
    (state : (ι' ⊕ σ') → R) (r : ι' ⊕ σ'), (∀ s, r ≠ .inr (work s)) →
      Schedule.execute constants (p.placedCall inputs work coefficients) state r = state r

/-- Register and pool placement add no arithmetic to a complete call. -/
abbrev PlacedProgramCallCounts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο]
    {ι' : Type v'} {σ' : Type w'} {χ : Type z} : Prop :=
  ∀ (p : Program R ι ο) (inputs : ι → ι' ⊕ σ') (work : (ο ⊕ Fin p.workspace) → σ')
    (coefficients : Option (Fin p.constantCount) → χ),
    Schedule.cost (p.placedCall inputs work coefficients) = p.cost ∧
    Schedule.variableProducts (p.placedCall inputs work coefficients) = p.variableProducts

/-- The complete composition rule used in the two-call recursion:
safe calls on separately prepared linear inputs retain separation even
when the parent and child workspaces contain saved bilinear results. -/
abbrev PlacedProgramCallSeparatedFrom {R : Type u} [CommRing R] {α : Type a} {β : Type b}
    {ο : Type w} [DecidableEq β] [DecidableEq ο] [Fintype ο]
    {ι' : Type v'} {σ' : Type w'} {χ : Type z} [DecidableEq ι'] [DecidableEq σ'] : Prop :=
  ∀ (p : Program R (Bool × β) ο) (inputs : (Bool × β) → ι' ⊕ σ')
    (work : (ο ⊕ Fin p.workspace) → σ') (coefficients : Option (Fin p.constantCount) → χ),
    p.SeparatedProducts → SafePlacement inputs work →
    ∀ constants : χ → R, constants ∘ coefficients = p.callConstants →
      ∀ (A B : (α → R) →ₗ[R] (β → R))
        (states : (α → R) → (α → R) → (ι' ⊕ σ') → R),
        (∀ (x y : α → R) (j : β), states x y (inputs (false, j)) = A x j ∧
          states x y (inputs (true, j)) = B y j) →
        Schedule.SeparatedFrom constants (p.placedCall inputs work coefficients) states

end Statements
end MachineProofs.Arithmetic

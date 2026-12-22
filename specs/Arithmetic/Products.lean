module

public import specs.Arithmetic.SparseMatrices
public import specs.Arithmetic.Calls

/-!
# Separated coordinate products followed by a counted reconstruction

Source: `sources/2609.11588/main.tex`, equations
`eq:coefficient-decomposition` and `eq:general-fusion`, and the
nonrecursive bilinear work in Algorithm `alg:multiplication`.

Compute a finite collection of selected cross-products once, then
call an actual reconstruction program. When that program uses only
fixed linear arithmetic, all variable products remain separated. The
full subroutine initialization and writable/constant frames are counted.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z t
variable {R : Type u} {ι : Type v} {ο : Type w} {κ : Type z}

/-- Selected-product storage plus the entire called program frame. -/
abbrev ProductRegisters (p : Program R κ ο) := κ ⊕ (ο ⊕ Fin p.workspace)

/-- Source ports for one selected first/second input coordinate pair. -/
def productInputs (p : Program R κ ο) (left right : κ → ι) (j : Bool × κ) :
    (Bool × ι) ⊕ ProductRegisters p :=
  .inl (if j.1 then (true, right j.2) else (false, left j.2))

/-- Compute each selected cross-product into its own reusable array cell. -/
noncomputable def productTerms [Fintype κ] (p : Program R κ ο) (left right : κ → ι) :
    Schedule (Bool × ι) (ProductRegisters p) (Option (Fin p.constantCount)) :=
  placedArray (productInputs p left right) Sum.inl id Finset.univ.toList
    (fun k => (InputOperation.multiply (false, k) (true, k) : InputOperation (Bool × κ) (Option (Fin p.constantCount))))

/-- Initialize and execute the specified reconstruction program on
the computed product array. -/
noncomputable def productReconstruction [Fintype ο] (p : Program R κ ο) :
    Schedule (Bool × ι) (ProductRegisters p) (Option (Fin p.constantCount)) :=
  p.callSchedule.map (Instruction.place (fun k => .inr (.inl k)) Sum.inr id)

/-- The complete selected-product and reconstruction schedule. -/
noncomputable def productSchedule [Fintype κ] [Fintype ο] (p : Program R κ ο) (left right : κ → ι) :
    Schedule (Bool × ι) (ProductRegisters p) (Option (Fin p.constantCount)) :=
  productTerms p left right ++ productReconstruction p

/-- The complete program counts the product array and child outputs
in addition to the original reconstruction program's auxiliary storage. -/
noncomputable def productProgram [CommRing R] [Fintype κ] [Fintype ο]
    (p : Program R κ ο) (left right : κ → ι) : Program R (Bool × ι) ο :=
  assembleProgram (Fintype.equivFin (ProductRegisters p)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (productSchedule p left right) (fun o => .inr (.inr (.inl o)))

/-- A bilinear sparse map: selected original cross-products are
reconstructed by the verified sparse fixed linear-map program. -/
noncomputable def bilinearSparseProgram [CommRing R] {ε : Type t}
    [Fintype κ] [Fintype ε] [Fintype ο] [DecidableEq ο]
    (row : ε → ο) (column : ε → κ) (weight : ε → R) (left right : κ → ι) :
    Program R (Bool × ι) ο :=
  productProgram (sparseProgram row column weight) left right

namespace Statements

/-- Each term is the indicated cross-product of original read-only inputs. -/
abbrev ProductTermsCorrect [CommRing R] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (p : Program R κ ο) (left right : κ → ι) (state : ((Bool × ι) ⊕ ProductRegisters p) → R) (k : κ),
    Schedule.execute p.callConstants (productTerms p left right) state (.inr (.inl k)) =
      state (.inl (false, left k)) * state (.inl (true, right k))

/-- Exact term-phase counts, independent of the reconstruction. -/
abbrev ProductTermsCounts [Fintype κ] : Prop := ∀ (p : Program R κ ο) (left right : κ → ι),
  Schedule.cost (productTerms p left right) = Fintype.card κ ∧
  Schedule.variableProducts (productTerms p left right) = Fintype.card κ

/-- The placed, initialized reconstruction has the actual child `run` semantics. -/
abbrev ProductReconstructionCorrect [CommRing R] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (p : Program R κ ο) (state : ((Bool × ι) ⊕ ProductRegisters p) → R) (o : ο),
    Schedule.execute p.callConstants (productReconstruction p) state (.inr (.inr (.inl o))) =
      p.run (fun k => state (.inr (.inl k))) o

/-- Calling the reconstruction preserves its exact arithmetic counts. -/
abbrev ProductReconstructionCounts [Fintype ο] : Prop := ∀ p : Program R κ ο,
  Schedule.cost (productReconstruction (ι := ι) p) = p.cost ∧
  Schedule.variableProducts (productReconstruction (ι := ι) p) = p.variableProducts

/-- The composed schedule feeds the indicated original-input products
to the actual reconstruction program, from arbitrary old frame contents. -/
abbrev ProductScheduleCorrect [CommRing R] [Fintype κ] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (p : Program R κ ο) (left right : κ → ι) (state : ((Bool × ι) ⊕ ProductRegisters p) → R) (o : ο),
    Schedule.execute p.callConstants (productSchedule p left right) state (.inr (.inr (.inl o))) =
      p.run (fun k => state (.inl (false, left k)) * state (.inl (true, right k))) o

/-- Exact counts add the selected products to the reconstruction's work. -/
abbrev ProductScheduleCounts [Fintype κ] [Fintype ο] : Prop :=
  ∀ (p : Program R κ ο) (left right : κ → ι),
    Schedule.cost (productSchedule p left right) = Fintype.card κ + p.cost ∧
    Schedule.variableProducts (productSchedule p left right) = Fintype.card κ + p.variableProducts

/-- A reconstruction with no variable multiplication leaves the
selected original-input products as the only multiplication instructions. -/
abbrev ProductScheduleSeparated [CommRing R] [Fintype κ] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (p : Program R κ ο) (left right : κ → ι), p.variableProducts = 0 →
    Schedule.SeparatedProducts p.callConstants (productSchedule p left right)

/-- Full correctness and exact resources for the composed program,
including the separated-product certificate when the reconstruction is linear. -/
abbrev ProductProgramCorrect [CommRing R] [Fintype κ] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (p : Program R κ ο) (left right : κ → ι),
    (productProgram p left right).Computes (fun input => p.run
      (fun k => input (false, left k) * input (true, right k))) ∧
    (p.variableProducts = 0 → (productProgram p left right).SeparatedProducts) ∧
    (productProgram p left right).cost = Fintype.card κ + p.cost ∧
    (productProgram p left right).variableProducts = Fintype.card κ + p.variableProducts ∧
    (productProgram p left right).auxiliaryStorage = p.auxiliaryStorage + Fintype.card κ + Fintype.card ο + 1

/-- Concrete sparse bilinear evaluation has one selected variable
product per term-index and two linear operations per reconstruction edge.
Its auxiliary coefficient count is linear in the listed data. -/
abbrev BilinearSparseProgramCorrect [CommRing R] {ε : Type t}
    [Fintype κ] [Fintype ε] [Fintype ο] [DecidableEq ι] [DecidableEq κ] [DecidableEq ε] [DecidableEq ο] : Prop :=
  ∀ (row : ε → ο) (column : ε → κ) (weight : ε → R) (left right : κ → ι),
    (bilinearSparseProgram row column weight left right).Computes (fun input o =>
      ((sparseKeys row o).map (fun e => weight e *
        (input (false, left (column e)) * input (true, right (column e))))).sum) ∧
    (bilinearSparseProgram row column weight left right).SeparatedProducts ∧
    (bilinearSparseProgram row column weight left right).cost = Fintype.card κ + 2 * Fintype.card ε ∧
    (bilinearSparseProgram row column weight left right).variableProducts = Fintype.card κ ∧
    (bilinearSparseProgram row column weight left right).auxiliaryStorage =
      Fintype.card κ + 2 * Fintype.card ο + 2 * Fintype.card ε + 2

end Statements
end MachineProofs.Arithmetic

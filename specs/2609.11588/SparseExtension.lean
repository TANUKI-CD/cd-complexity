module

public import specs.«2609.11588».FiniteModel
public import specs.Arithmetic.Products

/-!
# Sparse bilinear scalar extension through finite generators

Source: `sources/2609.11588/main.tex`, equations
`eq:coefficient-decomposition` and `eq:general-fusion`.

For each selected coefficient product, compute its `d²` base-ring
cross-products once. Each reconstruction edge is expanded by two input
generator indices and one output coordinate. The fixed weight is
multiplied by the chosen multiplication-table entry. This realizes the
bilinear extension over `S` with arithmetic over `R`; it uses no basis
or linear choice of representatives.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v a b c d
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type a} {ο : Type b} {κ : Type c} {ε : Type d}

/-- Decode a represented array one coefficient at a time. -/
def decodeArray (model : CoefficientModel R S) (input : (ι × Fin model.dimension) → R) : ι → S :=
  fun i => coefficientDecode model (fun h => input (i, h))

/-- Each selected algebra product expands into `d²` original-input products. -/
abbrev LiftProducts (model : CoefficientModel R S) (κ : Type c) :=
  κ × (Fin model.dimension × Fin model.dimension)

/-- Each sparse reconstruction edge expands into `d³` fixed table entries. -/
abbrev LiftEdges (model : CoefficientModel R S) (ε : Type d) :=
  ε × ((Fin model.dimension × Fin model.dimension) × Fin model.dimension)

/-- The edge's original output row and its chosen coefficient coordinate. -/
def liftBilinearRow (model : CoefficientModel R S) (row : ε → ο) (edge : LiftEdges model ε) :
    ο × Fin model.dimension := (row edge.1, edge.2.2)

/-- The selected product and the two input generator coordinates. -/
def liftBilinearColumn (model : CoefficientModel R S) (column : ε → κ) (edge : LiftEdges model ε) :
    LiftProducts model κ := (column edge.1, edge.2.1)

/-- The original fixed scalar times its multiplication-table coordinate. -/
def liftBilinearWeight (model : CoefficientModel R S) (weight : ε → R) (edge : LiftEdges model ε) : R :=
  weight edge.1 * coefficientTable model edge.2.1.1 edge.2.1.2 edge.2.2

/-- First-input original coordinate and first generator index. -/
def liftBilinearLeft (model : CoefficientModel R S) (left : κ → ι) (term : LiftProducts model κ) :
    ι × Fin model.dimension := (left term.1, term.2.1)

/-- Second-input original coordinate and second generator index. -/
def liftBilinearRight (model : CoefficientModel R S) (right : κ → ι) (term : LiftProducts model κ) :
    ι × Fin model.dimension := (right term.1, term.2.2)

/-- The coordinate form of scalar extension: apply the represented
coefficient product at each selected pair and reconstruct the sparse rows. -/
noncomputable def liftedBilinearValue (model : CoefficientModel R S) [Fintype ε] [DecidableEq ο]
    (row : ε → ο) (column : ε → κ) (weight : ε → R) (left right : κ → ι)
    (input : (Bool × (ι × Fin model.dimension)) → R) : (ο × Fin model.dimension) → R :=
  fun oh => ((sparseKeys row oh.1).map (fun e => weight e * coefficientProduct model
    (fun i => input (false, (left (column e), i)))
    (fun j => input (true, (right (column e), j))) oh.2)).sum

/-- The actual base-ring arithmetic program for bilinear scalar
extension. Its only variable products are selected original-coordinate
cross-products; all table reconstruction coefficients are fixed. -/
noncomputable def liftedBilinearProgram (model : CoefficientModel R S)
    [Fintype κ] [Fintype ε] [Fintype ο] [DecidableEq ο]
    (row : ε → ο) (column : ε → κ) (weight : ε → R) (left right : κ → ι) :
    Program R (Bool × (ι × Fin model.dimension)) (ο × Fin model.dimension) :=
  bilinearSparseProgram (liftBilinearRow model row) (liftBilinearColumn model column)
    (liftBilinearWeight model weight) (liftBilinearLeft model left) (liftBilinearRight model right)

/-- A fixed `S`-linear edge expands into input and output generator indices. -/
abbrev LinearLiftEdges (model : CoefficientModel R S) (ε : Type d) :=
  ε × (Fin model.dimension × Fin model.dimension)

/-- Output row and output coefficient coordinate of a fixed linear edge. -/
def liftLinearRow (model : CoefficientModel R S) (row : ε → ο) (edge : LinearLiftEdges model ε) :
    ο × Fin model.dimension := (row edge.1, edge.2.2)

/-- Input column and input coefficient coordinate of a fixed linear edge. -/
def liftLinearColumn (model : CoefficientModel R S) (column : ε → ι) (edge : LinearLiftEdges model ε) :
    ι × Fin model.dimension := (column edge.1, edge.2.1)

/-- Fixed coordinate matrix for multiplication by the edge's `S`-coefficient.
The representation section is applied only to fixed generator multiples. -/
def liftLinearWeight (model : CoefficientModel R S) (weight : ε → S) (edge : LinearLiftEdges model ε) : R :=
  model.represent (weight edge.1 * model.generator edge.2.1) edge.2.2

/-- The explicit coordinate value of a sparse fixed `S`-linear map. -/
noncomputable def liftedLinearValue (model : CoefficientModel R S) [Fintype ε] [DecidableEq ο]
    (row : ε → ο) (column : ε → ι) (weight : ε → S) (input : (ι × Fin model.dimension) → R) :
    (ο × Fin model.dimension) → R :=
  fun oh => ((sparseKeys row oh.1).map (fun e => coefficientFixedMultiply model (weight e)
    (fun i => input (column e, i)) oh.2)).sum

/-- The actual base-ring arithmetic program for fixed coefficient-algebra
linear maps, including recursive operand preparation and recombination. -/
noncomputable def liftedLinearProgram (model : CoefficientModel R S)
    [Fintype ε] [Fintype ο] [DecidableEq ο] (row : ε → ο) (column : ε → ι) (weight : ε → S) :
    Program R (ι × Fin model.dimension) (ο × Fin model.dimension) :=
  sparseProgram (liftLinearRow model row) (liftLinearColumn model column) (liftLinearWeight model weight)

/-- The fixed `R`-linear transformation computed by the coordinate
program; used to compose separated forms through recursive calls. -/
noncomputable def liftedLinearMap (model : CoefficientModel R S)
    [Fintype ε] [DecidableEq ο] (row : ε → ο) (column : ε → ι) (weight : ε → S) :
    ((ι × Fin model.dimension) → R) →ₗ[R] ((ο × Fin model.dimension) → R) :=
  sparseLinearMap (liftLinearRow model row) (liftLinearColumn model column) (liftLinearWeight model weight)

namespace Statements

/-- Expanding each table edge into its three generator indices gives
exactly the coordinate reconstruction formula above. -/
abbrev LiftedBilinearCoordinateFormula [Fintype ε] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (row : ε → ο) (column : ε → κ) (weight : ε → R) (left right : κ → ι)
    (input : (Bool × (ι × Fin model.dimension)) → R) (oh : ο × Fin model.dimension),
    ((sparseKeys (liftBilinearRow model row) oh).map (fun edge => liftBilinearWeight model weight edge *
      (input (false, liftBilinearLeft model left (liftBilinearColumn model column edge)) *
        input (true, liftBilinearRight model right (liftBilinearColumn model column edge))))).sum =
      liftedBilinearValue model row column weight left right input oh

/-- The expanded program computes the explicit coordinate formula,
has separated products, and has counts linear in original products/edges
with constants depending only on the fixed generator count. -/
abbrev LiftedBilinearProgramCorrect [Fintype κ] [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ε] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (row : ε → ο) (column : ε → κ) (weight : ε → R) (left right : κ → ι),
    (liftedBilinearProgram model row column weight left right).Computes
      (liftedBilinearValue model row column weight left right) ∧
    (liftedBilinearProgram model row column weight left right).SeparatedProducts ∧
    (liftedBilinearProgram model row column weight left right).cost =
      Fintype.card κ * model.dimension ^ 2 + 2 * Fintype.card ε * model.dimension ^ 3 ∧
    (liftedBilinearProgram model row column weight left right).variableProducts =
      Fintype.card κ * model.dimension ^ 2 ∧
    (liftedBilinearProgram model row column weight left right).auxiliaryStorage =
      Fintype.card κ * model.dimension ^ 2 + 2 * Fintype.card ο * model.dimension +
        2 * Fintype.card ε * model.dimension ^ 3 + 2

/-- Decoding the coordinate reconstruction gives the actual bilinear
extension over `S`, on arbitrary coordinate representatives. This is
the general fusion identity needed for the nonrecursive kernel work. -/
abbrev DecodeLiftedBilinearValue [Fintype ε] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (row : ε → ο) (column : ε → κ) (weight : ε → R) (left right : κ → ι)
    (input : (Bool × (ι × Fin model.dimension)) → R) (o : ο),
    coefficientDecode model (fun h => liftedBilinearValue model row column weight left right input (o, h)) =
      ((sparseKeys row o).map (fun e => algebraMap R S (weight e) *
        (decodeArray model (fun ih => input (false, ih)) (left (column e)) *
          decodeArray model (fun ih => input (true, ih)) (right (column e))))).sum

/-- Correctness of actual base-ring execution as a coefficient-algebra
computation, obtained by decoding the program output. -/
abbrev LiftedBilinearProgramDecode [Fintype κ] [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ε] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (row : ε → ο) (column : ε → κ) (weight : ε → R) (left right : κ → ι)
    (input : (Bool × (ι × Fin model.dimension)) → R),
    decodeArray model ((liftedBilinearProgram model row column weight left right).run input) =
      fun o => ((sparseKeys row o).map (fun e => algebraMap R S (weight e) *
        (decodeArray model (fun ih => input (false, ih)) (left (column e)) *
          decodeArray model (fun ih => input (true, ih)) (right (column e))))).sum

/-- The expanded fixed matrix entries give the coordinate value of
the sparse coefficient-algebra linear map. -/
abbrev LiftedLinearCoordinateFormula [Fintype ε] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (row : ε → ο) (column : ε → ι) (weight : ε → S)
    (input : (ι × Fin model.dimension) → R) (oh : ο × Fin model.dimension),
    ((sparseKeys (liftLinearRow model row) oh).map (fun edge =>
      liftLinearWeight model weight edge * input (liftLinearColumn model column edge))).sum =
        liftedLinearValue model row column weight input oh

/-- The actual base-ring program computes the prescribed coordinate
formula and its bundled `R`-linear map, with linear work in the number
of sparse edges and no variable-variable multiplication. -/
abbrev LiftedLinearProgramCorrect [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq ε] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (row : ε → ο) (column : ε → ι) (weight : ε → S),
    (liftedLinearProgram model row column weight).Computes (liftedLinearValue model row column weight) ∧
    (liftedLinearProgram model row column weight).Computes (liftedLinearMap model row column weight) ∧
    (liftedLinearProgram model row column weight).cost = 2 * Fintype.card ε * model.dimension ^ 2 ∧
    (liftedLinearProgram model row column weight).variableProducts = 0 ∧
    (liftedLinearProgram model row column weight).auxiliaryStorage =
      2 * Fintype.card ε * model.dimension ^ 2 + Fintype.card ο * model.dimension + 1

/-- Decoding the explicit coordinate formula gives the actual fixed
`S`-linear transformation, regardless of nonunique representatives. -/
abbrev DecodeLiftedLinearValue [Fintype ε] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (row : ε → ο) (column : ε → ι) (weight : ε → S)
    (input : (ι × Fin model.dimension) → R) (o : ο),
    coefficientDecode model (fun h => liftedLinearValue model row column weight input (o, h)) =
      ((sparseKeys row o).map (fun e => weight e * decodeArray model input (column e))).sum

/-- Decoding actual program execution gives the required sparse
linear map over the fixed coefficient algebra. -/
abbrev LiftedLinearProgramDecode [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq ε] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (row : ε → ο) (column : ε → ι) (weight : ε → S)
    (input : (ι × Fin model.dimension) → R),
    decodeArray model ((liftedLinearProgram model row column weight).run input) =
      fun o => ((sparseKeys row o).map (fun e => weight e * decodeArray model input (column e))).sum

end Statements
end MachineProofs.CayleyDickson

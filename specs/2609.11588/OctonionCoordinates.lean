module

public import specs.«2609.11588».OctonionLeafProgram
public import specs.«2609.11588».PackedCoordinates
public import specs.Arithmetic.FinePorts

/-!
# The source octonion order in exact recursive tower coordinates

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 3.1
and the octonion base case in Proposition 4.2. The seven source
coordinates are `e₁,e₂,e₃,e₄,e₅,e₆,e₇` in the recursively
concatenated basis. Their literal bit addresses are recorded below.
The equivalence must have those addresses; cardinality alone does
not identify an octonion multiplication table.

The actual wrapper executes the complete 243-operation program,
initializes its full frame, and copies its outputs to the matching
nonunit tower addresses. These operations preserve all fine counts.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u
variable {S : Type u} [CommRing S]

/-- Literal full addresses of the source's seven nonunit basis
coordinates in the same order as `octonionRead`. -/
def octonionSourceAddress : Fin 7 → (Fin 3 → Bool) :=
  ![![false, false, true], ![false, true, false], ![false, true, true],
    ![true, false, false], ![true, false, true], ![true, true, false], ![true, true, true]]

/-- An exact source-coordinate equivalence, with its required
basis-address property included as combinatorial construction data. -/
structure OctonionCoordinateLayout where
  address : Fin 7 ≃ NonunitIndex 3
  source : ∀ k : Fin 7, (address k).val = octonionSourceAddress k

/-- The actual 243-operation leaf in the recursive kernel's
public real-port convention, with exact fixed address selection. -/
noncomputable def octonionCoordinatesProgram (layout : OctonionCoordinateLayout) :
    Program ℝ (Bool × (NonunitIndex 3 × Bool)) (NonunitIndex 3 × Bool) :=
  selectProgram octonionLeafProgram (fun j => (layout.address j.1, j.2))
    (fun o => (layout.address.symm o.1, o.2))

namespace Statements

/-- None of the seven literal addresses is the whole unit. -/
abbrev OctonionSourceAddressNonzero : Prop :=
  ∀ k : Fin 7, octonionSourceAddress k ≠ (fun _ => false)

/-- An equivalence with the actual seven basis addresses exists. -/
abbrev OctonionCoordinateLayoutExists : Prop := Nonempty OctonionCoordinateLayout

/-- Reading an inserted tower vector selects exactly the
source coordinate at the displayed equivalence address. -/
abbrev OctonionCoordinatesRead : Prop := ∀ (layout : OctonionCoordinateLayout) (z : NonunitIndex 3 → S),
  octonionRead (insertNonunit 3 z) = fun k => z (layout.address k)

/-- Inserting source coordinates selected from the exact layout
equals insertion of the same full nonunit tower array. -/
abbrev OctonionCoordinatesInsert : Prop := ∀ (layout : OctonionCoordinateLayout) (z : NonunitIndex 3 → S),
  octonionInsert (fun k => z (layout.address k)) = insertNonunit 3 z

/-- The actual wrapper's run is the leaf run on precisely the
selected original source coordinates. -/
abbrev OctonionCoordinatesProgramCorrect : Prop := ∀ layout : OctonionCoordinateLayout,
  (octonionCoordinatesProgram layout).Computes (fun input o =>
    octonionLeafProgram.run (fun j => input (j.1, (layout.address j.2.1, j.2.2)))
      (layout.address.symm o.1, o.2))

/-- The selected actual program computes the literal standard
level-three alternating product in the full original tower basis. -/
abbrev OctonionCoordinatesProgramAlternating : Prop :=
  ∀ (layout : OctonionCoordinateLayout) (input : Bool × (NonunitIndex 3 × Bool) → ℝ),
    insertNonunit 3 (fun i => (⟨(octonionCoordinatesProgram layout).run input (i, false),
      (octonionCoordinatesProgram layout).run input (i, true)⟩ : ℂ)) =
      alternating (fun _ => (-1 : ℂ)) (1 / 2) 3
        (insertNonunit 3 (fun i => (⟨input (false, (i, false)), input (false, (i, true))⟩ : ℂ)))
        (insertNonunit 3 (fun i => (⟨input (true, (i, false)), input (true, (i, true))⟩ : ℂ)))

/-- Exact leaf counts are preserved by the actual wrapper;
storage includes its complete initialized child and output frame. -/
abbrev OctonionCoordinatesProgramCounts : Prop := ∀ layout : OctonionCoordinateLayout,
  (octonionCoordinatesProgram layout).variableProducts = 72 ∧
  (octonionCoordinatesProgram layout).additions = 156 ∧
  (octonionCoordinatesProgram layout).fineFixedScalarProducts = 15 ∧
  (octonionCoordinatesProgram layout).fineCost = 243 ∧
  (octonionCoordinatesProgram layout).auxiliaryStorage = 404

end Statements
end MachineProofs.CayleyDickson

module

public import specs.«2609.11588».OctonionCoordinates
public import proofs.«2609.11588».OctonionLeafProgram
public import proofs.«2609.11588».PackedCoordinates
public import proofs.Arithmetic.FinePorts

/-! Proofs of the exact octonion/tower-coordinate connection
specified in `specs/2609.11588/OctonionCoordinates.lean`. -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {S : Type u} [CommRing S]

omit [CommRing S] in
theorem octonion_source_address_nonzero : Statements.OctonionSourceAddressNonzero := by
  intro k
  fin_cases k <;> decide

omit [CommRing S] in
theorem octonion_coordinate_layout_exists : Statements.OctonionCoordinateLayoutExists := by
  let f (k : Fin 7) : NonunitIndex 3 := ⟨octonionSourceAddress k, octonion_source_address_nonzero k⟩
  have hi : Function.Injective f := by decide
  have hc : Fintype.card (Fin 7) = Fintype.card (NonunitIndex 3) := by
    rw [Fintype.card_fin, nonunit_index_card]
    norm_num
  exact ⟨{ address := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hi, hc⟩)
           source := fun _ => rfl }⟩

theorem octonion_coordinates_read : Statements.OctonionCoordinatesRead (S := S) := by
  intro layout z
  funext k
  have he : (layout.address k).val = octonionSourceAddress k := layout.source k
  have hread : octonionRead (insertNonunit 3 z) k = insertNonunit 3 z (octonionSourceAddress k) := by
    fin_cases k <;> rfl
  rw [hread, ← he]
  simp [insertNonunit, (layout.address k).property]

theorem octonion_coordinates_insert : Statements.OctonionCoordinatesInsert (S := S) := by
  intro layout z
  rw [← octonion_coordinates_read layout z]
  exact octonion_read_insert _ (insert_nonunit_real_part 3 z)

omit [CommRing S] in
theorem octonion_coordinates_program_correct : Statements.OctonionCoordinatesProgramCorrect := by
  intro layout
  exact select_program_correct octonionLeafProgram (fun j => (layout.address j.1, j.2))
    (fun o : NonunitIndex 3 × Bool => (layout.address.symm o.1, o.2))

omit [CommRing S] in
theorem octonion_coordinates_program_alternating : Statements.OctonionCoordinatesProgramAlternating := by
  intro layout input
  let selected : OctonionRealInput → ℝ := fun j => input (j.1, (layout.address j.2.1, j.2.2))
  let output : NonunitIndex 3 → ℂ := fun i =>
    ⟨(octonionCoordinatesProgram layout).run input (i, false),
      (octonionCoordinatesProgram layout).run input (i, true)⟩
  have hout : (fun k => output (layout.address k)) = octonionLeafDecoded selected := by
    funext k
    apply Complex.ext
    · simpa [output, octonionLeafDecoded, selected] using
        congrFun (octonion_coordinates_program_correct layout input) (layout.address k, false)
    · simpa [output, octonionLeafDecoded, selected] using
        congrFun (octonion_coordinates_program_correct layout input) (layout.address k, true)
  change insertNonunit 3 output = _
  rw [← octonion_coordinates_insert layout output, hout, octonion_leaf_program_alternating]
  have hin (side : Bool) : octonionInsert (octonionOperand selected side) =
      insertNonunit 3 (fun i => (⟨input (side, (i, false)), input (side, (i, true))⟩ : ℂ)) :=
    octonion_coordinates_insert layout
      (fun i => (⟨input (side, (i, false)), input (side, (i, true))⟩ : ℂ))
  rw [hin false, hin true]

omit [CommRing S] in
theorem octonion_coordinates_program_counts : Statements.OctonionCoordinatesProgramCounts := by
  intro layout
  have hl := octonion_leaf_program_counts
  have hc := select_program_counts octonionLeafProgram (fun j => (layout.address j.1, j.2))
    (fun o : NonunitIndex 3 × Bool => (layout.address.symm o.1, o.2))
  have hf := fine_select_program_counts octonionLeafProgram (fun j => (layout.address j.1, j.2))
    (fun o : NonunitIndex 3 × Bool => (layout.address.symm o.1, o.2))
  refine ⟨hc.2.1.trans hl.1, hc.2.2.1.trans hl.2.1, hf.2.trans hl.2.2.1,
    hf.1.trans hl.2.2.2.1, ?_⟩
  calc
    (octonionCoordinatesProgram layout).auxiliaryStorage =
        octonionLeafProgram.auxiliaryStorage + Fintype.card OctonionRealOutput + 1 := hc.2.2.2.2
    _ = 404 := by
      rw [hl.2.2.2.2]
      norm_num [OctonionRealOutput]

end MachineProofs.CayleyDickson.Proofs

module

public import specs.«2609.11588».PackedCoordinates
public import proofs.«2609.11588».PackedNonrecursive

/-! Proofs of exact recursive nonunit layouts specified in
`specs/2609.11588/PackedCoordinates.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u
variable {R : Type u} [CommRing R]

omit [CommRing R] in
theorem sharp_b_full_index_nonzero : Statements.SharpBFullIndexNonzero := by
  intro n o he
  rcases o with i | (_ | i)
  · apply i.property
    have h := congrArg Fin.tail he
    change i.val = (fun _ => false) at h
    exact h
  · have h := congrFun he 0
    simp [sharpBFullIndex] at h
  · have h := congrFun he 0
    simp [sharpBFullIndex] at h

omit [CommRing R] in
theorem packed_tower_layout_exists : Statements.PackedTowerLayoutExists := by
  let f (n : ℕ) (o : SharpBIndex (NonunitIndex n)) : NonunitIndex (n + 1) :=
    ⟨sharpBFullIndex n o, sharp_b_full_index_nonzero n o⟩
  have hi (n : ℕ) : Function.Injective (f n) := by
    intro a b h
    have hv : sharpBFullIndex n a = sharpBFullIndex n b := congrArg Subtype.val h
    apply Option.some_injective
    rw [← sharp_b_read_full_index n a, ← sharp_b_read_full_index n b, hv]
  have hs (n : ℕ) : Function.Surjective (f n) := by
    intro i
    by_cases hz : Fin.tail i.val = (fun _ => false)
    · have hb : i.val 0 = true := by
        cases hhead : i.val 0 with
        | true => rfl
        | false =>
          exfalso
          apply i.property
          calc
            i.val = Fin.cons false (fun _ => false) := by
              simpa only [hhead, hz] using (Fin.cons_self_tail i.val).symm
            _ = (fun _ => false) := (zero_index_cons n).symm
      refine ⟨.inr (.inl ()), Subtype.ext ?_⟩
      change Fin.cons true (fun _ => false) = i.val
      simpa only [hb, hz] using Fin.cons_self_tail i.val
    · cases hb : i.val 0 with
      | false =>
        refine ⟨.inl ⟨Fin.tail i.val, hz⟩, Subtype.ext ?_⟩
        change Fin.cons false (Fin.tail i.val) = i.val
        simpa only [hb] using Fin.cons_self_tail i.val
      | true =>
        refine ⟨.inr (.inr ⟨Fin.tail i.val, hz⟩), Subtype.ext ?_⟩
        change Fin.cons true (Fin.tail i.val) = i.val
        simpa only [hb] using Fin.cons_self_tail i.val
  exact ⟨{ split := fun n => Equiv.ofBijective (f n) ⟨hi n, hs n⟩, address := fun _ _ => rfl }⟩

theorem restrict_insert_nonunit : Statements.RestrictInsertNonunit (R := R) := by
  intro n x
  funext i
  simp [restrictNonunit, insertNonunit, i.property]

theorem insert_restrict_nonunit : Statements.InsertRestrictNonunit (R := R) := by
  intro n x
  funext i
  by_cases hi : i = (fun _ => false) <;>
    simp [restrictNonunit, insertNonunit, imaginary_coordinate_formula, hi]

theorem insert_nonunit_real_part : Statements.InsertNonunitRealPart (R := R) := by
  intro n x
  simp [realPart, insertNonunit]

theorem insert_nonunit_is_imaginary : Statements.InsertNonunitIsImaginary (R := R) := by
  intro n x
  have h := insert_restrict_nonunit n (insertNonunit n x)
  rw [restrict_insert_nonunit] at h
  rw [h]
  exact imaginary_part_is_imaginary n _

theorem imaginary_insert_restrict : Statements.ImaginaryInsertRestrict (R := R) := by
  intro half hh n x hx
  rw [insert_restrict_nonunit, imaginaryPart, (imaginary_iff half hh n x).mp hx, scalar_zero, sub_zero]

theorem split_join_nonunit : Statements.SplitJoinNonunit (R := R) := by
  intro layout n
  constructor <;> intro x <;> ext i <;> simp [splitNonunit, joinNonunit]

theorem split_restrict_nonunit : Statements.SplitRestrictNonunit (R := R) := by
  intro layout n x
  funext o
  change x (layout.split n o).val = x (sharpBFullIndex n o)
  rw [layout.address]

theorem insert_join_nonunit : Statements.InsertJoinNonunit (R := R) := by
  intro layout n x
  let z := insertNonunit (n + 1) (joinNonunit layout n x)
  have hp : packSharp n z = x := by
    rw [← split_restrict_nonunit layout n z]
    change splitNonunit layout n (restrictNonunit (n + 1) (insertNonunit (n + 1) (joinNonunit layout n x))) = x
    rw [restrict_insert_nonunit, (split_join_nonunit layout n).1]
  have hz : imaginaryPart z = z := by
    rw [imaginaryPart]
    change z - scalar (n + 1) (realPart (insertNonunit (n + 1) (joinNonunit layout n x))) = z
    rw [insert_nonunit_real_part, scalar_zero, sub_zero]
  have h := unpack_pack_sharp n z
  rw [hp, hz] at h
  exact h.symm

theorem unpack_split_nonunit : Statements.UnpackSplitNonunit (R := R) := by
  intro layout n x
  rw [← insert_join_nonunit, (split_join_nonunit layout n).2]

theorem unpack_sharp_left_nonunit : Statements.UnpackSharpLeftNonunit (R := R) := by
  intro n x
  funext i
  change unpackSharp n x (Fin.cons false i) = _
  rw [(unpack_sharp_coordinates n x).1 i]
  by_cases hi : i = (fun _ => false) <;> simp [insertNonunit, hi]

theorem unpack_sharp_right_imaginary_nonunit : Statements.UnpackSharpRightImaginaryNonunit (R := R) := by
  intro n x
  funext i
  rw [imaginary_coordinate_formula]
  by_cases hi : i = (fun _ => false)
  · simp [insertNonunit, hi]
  · simp only [hi, ite_false]
    change unpackSharp n x (Fin.cons true i) = _
    rw [(unpack_sharp_coordinates n x).2 i]
    simp [insertNonunit, hi]

end MachineProofs.CayleyDickson.Proofs

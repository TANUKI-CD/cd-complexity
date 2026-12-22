module

public import specs.«2609.11588».PackedNonrecursive
public import proofs.«2609.11588».SharpNonrecursive

/-! Proofs connecting the sharp program to the tower's nonunit
coordinates, specified in `specs/2609.11588/PackedNonrecursive.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

omit [CommRing R] in
theorem nonunit_index_card : Statements.NonunitIndexCard := by
  intro n
  change Fintype.card {i : Fin n → Bool // ¬i = (fun _ => false)} = _
  rw [Fintype.card_subtype_compl]
  simp

omit [CommRing R] in
theorem nonunit_index_nonempty : Statements.NonunitIndexNonempty := by
  intro n hn
  refine ⟨⟨(fun _ => true), ?_⟩⟩
  intro he
  have ht := congrFun he ⟨0, hn⟩
  cases ht

omit [CommRing R] in
theorem packed_sharp_index_card : Statements.PackedSharpIndexCard := by
  intro n
  simp only [SharpBIndex, Fintype.card_sum, Fintype.card_unique, nonunit_index_card]
  have hpos : 0 < 2 ^ n := pow_pos (by decide) n
  rw [pow_succ]
  omega

omit [CommRing R] in
theorem sharp_b_read_full_index : Statements.SharpBReadFullIndex := by
  intro n j
  cases j with
  | inl i => simp [sharpBFullIndex, sharpBReadIndex, i.property]
  | inr j =>
    cases j with
    | inl j => cases j; simp [sharpBFullIndex, sharpBReadIndex]
    | inr i => simp [sharpBFullIndex, sharpBReadIndex, i.property]

theorem pack_unpack_sharp : Statements.PackUnpackSharp (R := R) := by
  intro n x
  ext j
  simp [packSharp, unpackSharp, sharp_b_read_full_index]

theorem unpack_sharp_coordinates : Statements.UnpackSharpCoordinates (R := R) := by
  intro n x
  constructor <;> intro i <;> by_cases hi : i = (fun _ => false) <;>
    simp [unpackSharp, sharpBReadIndex, hi]

theorem unpack_pack_sharp : Statements.UnpackPackSharp (R := R) := by
  intro n x
  apply halves_ext n
  · funext i
    change unpackSharp n (packSharp n x) (Fin.cons false i) = imaginaryPart x (Fin.cons false i)
    rw [(unpack_sharp_coordinates n (packSharp n x)).1 i, imaginary_coordinate_formula]
    by_cases hi : i = (fun _ => false) <;>
      simp [hi, packSharp, sharpBFullIndex, zero_index_cons n, Fin.cons_inj]
  · funext i
    change unpackSharp n (packSharp n x) (Fin.cons true i) = imaginaryPart x (Fin.cons true i)
    rw [(unpack_sharp_coordinates n (packSharp n x)).2 i, imaginary_coordinate_formula]
    by_cases hi : i = (fun _ => false) <;>
      simp [hi, packSharp, sharpBFullIndex, zero_index_cons n, Fin.cons_inj]

theorem imaginary_unpack_pack_sharp : Statements.ImaginaryUnpackPackSharp (R := R) := by
  intro half hh n x hx
  rw [unpack_pack_sharp]
  have hz := (imaginary_iff half hh (n + 1) x).mp hx
  rw [imaginaryPart, hz, scalar_zero, sub_zero]

theorem nonunit_sum : Statements.NonunitSum (R := R) := by
  intro n f hf
  rw [Fintype.sum_eq_add_sum_subtype_ne f (fun _ => false), hf, zero_add]

theorem nonunit_pairing : Statements.NonunitPairing (R := R) := by
  intro μ n x y hx
  rw [pairing_weight_formula]
  apply nonunit_sum n
  change x (fun _ => false) = 0 at hx
  rw [hx, zero_mul, mul_zero]

theorem packed_contraction : Statements.PackedContraction (R := R) := by
  intro μ n x y
  have hz : realPart (imaginaryPart (right (unpackSharp n x))) = 0 := by
    change imaginaryPart (right (unpackSharp n x)) (fun _ => false) = 0
    rw [imaginary_coordinate_formula]
    simp
  rw [nonunit_pairing μ n _ _ hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [imaginary_coordinate_formula]
  simp only [i.property, ite_false]
  change pairingWeights μ n i.val *
    (unpackSharp n x (Fin.cons true i.val) * unpackSharp n y (Fin.cons false i.val)) = _
  rw [(unpack_sharp_coordinates n x).2 i.val, (unpack_sharp_coordinates n y).1 i.val]
  simp [i.property]

theorem packed_nonrecursive_bridge : Statements.PackedNonrecursiveBridge (R := R) := by
  intro μ n x y
  have hγ (z : SharpBIndex (NonunitIndex n) → R) :
      realPart (right (unpackSharp n z)) = z (.inr (.inl ())) := by
    change unpackSharp n z (Fin.cons true (fun _ => false)) = _
    simpa using (unpack_sharp_coordinates n z).2 (fun _ => false)
  have hu0 (z : SharpBIndex (NonunitIndex n) → R) : left (unpackSharp n z) (fun _ => false) = 0 := by
    change unpackSharp n z (Fin.cons false (fun _ => false)) = 0
    simpa using (unpack_sharp_coordinates n z).1 (fun _ => false)
  have hu (z : SharpBIndex (NonunitIndex n) → R) (i : NonunitIndex n) :
      left (unpackSharp n z) i.val = z (.inl i) := by
    change unpackSharp n z (Fin.cons false i.val) = _
    simpa [i.property] using (unpack_sharp_coordinates n z).1 i.val
  have hs (z : SharpBIndex (NonunitIndex n) → R) (i : NonunitIndex n) :
      imaginaryPart (right (unpackSharp n z)) i.val = z (.inr (.inr i)) := by
    rw [imaginary_coordinate_formula]
    simp only [i.property, ite_false]
    change unpackSharp n z (Fin.cons true i.val) = _
    simpa [i.property] using (unpack_sharp_coordinates n z).2 i.val
  apply halves_ext n
  · rw [nonrecursive, left_pair]
    funext i
    change unpackSharp n (sharpBValue (μ (n + 1)) (fun j => pairingWeights μ n j.val) x y) (Fin.cons false i) = _
    rw [(unpack_sharp_coordinates n _).1 i]
    by_cases hi : i = (fun _ => false)
    · simp [hi, imaginary_coordinate_formula]
    · simp only [hi, dite_false, sharpBValue, Sum.elim_inl, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hγ]
      rw [hs x ⟨i, hi⟩, hs y ⟨i, hi⟩]
      ring
  · rw [nonrecursive, right_pair]
    funext i
    change unpackSharp n (sharpBValue (μ (n + 1)) (fun j => pairingWeights μ n j.val) x y) (Fin.cons true i) = _
    rw [(unpack_sharp_coordinates n _).2 i]
    by_cases hi : i = (fun _ => false)
    · subst i
      simp only [dite_true, sharpBValue, Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hγ]
      rw [scalar_coordinate_formula]
      simp only [ite_true, hu0, mul_zero, add_zero, sub_zero]
      rw [packed_contraction, packed_contraction]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp only [hi, dite_false, sharpBValue, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hγ]
      rw [scalar_coordinate_formula]
      simp only [hi, ite_false, zero_add]
      rw [hu x ⟨i, hi⟩, hu y ⟨i, hi⟩]
      ring

theorem packed_nonrecursive_program_correct : Statements.PackedNonrecursiveProgramCorrect (R := R) := by
  intro μ n pivot input
  rw [packedNonrecursiveProgram, sharp_b_program_correct pivot (μ (n + 1)) (fun i => pairingWeights μ n i.val) input]
  exact packed_nonrecursive_bridge μ n _ _

theorem packed_nonrecursive_program_counts : Statements.PackedNonrecursiveProgramCounts (R := R) := by
  intro μ n pivot
  have h := sharp_b_program_counts pivot (μ (n + 1)) (fun i => pairingWeights μ n i.val)
  refine ⟨?_, ?_, ?_, ?_, ?_, sharp_b_program_separated pivot _ _⟩
  · simpa only [packedNonrecursiveProgram, nonunit_index_card] using h.1
  · simpa only [packedNonrecursiveProgram, nonunit_index_card] using h.2.1
  · simpa only [packedNonrecursiveProgram, nonunit_index_card] using h.2.2.1
  · simpa only [packedNonrecursiveProgram, nonunit_index_card] using h.2.2.2.1
  · simpa only [packedNonrecursiveProgram, nonunit_index_card] using h.2.2.2.2

theorem nonrecursive_source_evaluation : Statements.NonrecursiveSourceEvaluation (R := R) := by
  intro μ n hn
  obtain ⟨pivot⟩ := nonunit_index_nonempty n hn
  have h := packed_nonrecursive_program_counts μ n pivot
  exact ⟨packedNonrecursiveProgram μ n pivot, packed_nonrecursive_program_correct μ n pivot,
    h.2.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩

end MachineProofs.CayleyDickson.Proofs

module

public import specs.«2609.11588».Octonion
public import proofs.«2609.11588».Imaginary

/-! Proofs of the source octonion leaf identities specified in
`specs/2609.11588/Octonion.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u
variable {S : Type u} [CommRing S]

theorem cross3_alternating : Statements.Cross3Alternating (S := S) := by
  intro x y
  constructor <;> funext k <;> fin_cases k <;> simp [cross3] <;> ring

theorem cross3_bilinear : Statements.Cross3Bilinear (S := S) := by
  intro r x y z
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> simp [cross3] <;> ring

theorem octonion_insert_read : Statements.OctonionInsertRead (S := S) := by
  intro x
  constructor
  · rfl
  · funext k
    fin_cases k <;> rfl

theorem octonion_insert_linear : Statements.OctonionInsertLinear (S := S) := by
  intro r x y
  constructor <;> funext i
  all_goals
    have hi : i = ![i 0, i 1, i 2] := by
      funext k
      fin_cases k <;> rfl
    rw [hi]
    cases h0 : i 0 <;> cases h1 : i 1 <;> cases h2 : i 2 <;> simp [octonionInsert, pair]

theorem octonion_read_insert : Statements.OctonionReadInsert (S := S) := by
  intro x hx
  have hzero : x ![false, false, false] = 0 := by
    have hz : (![false, false, false] : Fin 3 → Bool) = fun _ => false := by
      funext k
      fin_cases k <;> rfl
    rw [hz]
    exact hx
  funext i
  have hi : i = ![i 0, i 1, i 2] := by
    funext k
    fin_cases k <;> rfl
  rw [hi]
  cases h0 : i 0 <;> cases h1 : i 1 <;> cases h2 : i 2 <;>
    simp [octonionInsert, octonionRead, pair, hzero]

theorem octonion_insert_imaginary : Statements.OctonionInsertImaginary (S := S) := by
  intro x
  funext i
  have hi : i = ![i 0, i 1, i 2] := by
    funext k
    fin_cases k <;> rfl
  rw [hi]
  cases h0 : i 0 <;> cases h1 : i 1 <;> cases h2 : i 2 <;>
    simp [octonionInsert, conjugate, pair, left]

theorem octonion_commutator : Statements.OctonionCommutator (S := S) := by
  intro x y
  funext i
  have hi : i = ![i 0, i 1, i 2] := by
    funext k
    fin_cases k <;> rfl
  rw [hi]
  cases h0 : i 0 <;> cases h1 : i 1 <;> cases h2 : i 2 <;>
    simp [multiply, octonionInsert, octonionCross, cross3, conjugate,
      pair, left, right] <;> ring

theorem octonion_alternating_formula : Statements.OctonionAlternatingFormula (S := S) := by
  intro half hh x y
  rw [alternating, octonion_commutator, smul_smul, hh, one_smul]

theorem octonion_leaf_linear : Statements.OctonionLeafLinear (S := S) := by
  intro ι r j x y v w
  fin_cases j <;> refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    funext k
    fin_cases k <;> simp [octonionLeafMap, octonionLeafTranspose] <;> ring

theorem octonion_leaf_transpose_identity : Statements.OctonionLeafTransposeIdentity (S := S) := by
  intro ι j z w
  fin_cases j <;> simp [Fin.sum_univ_succ, octonionLeafMap, octonionLeafTranspose] <;> ring

theorem octonion_leaf_polynomial : Statements.OctonionLeafPolynomial (S := S) := by
  intro ι hι x y
  have hi2 : ι ^ 2 = -1 := by simpa only [pow_two] using hι
  have hi3 : ι ^ 3 = -ι := by rw [pow_succ, hi2]; ring
  dsimp only
  funext k
  fin_cases k <;>
    simp [octonionCross, cross3, octonionLeafMap, octonionLeafTranspose] <;>
    ring_nf <;> simp_all <;> ring

theorem octonion_leaf_formula : Statements.OctonionLeafFormula (S := S) := by
  intro ι half hι hh x y
  have h := octonion_leaf_polynomial ι hι x y
  dsimp only at h
  have hhalf : half • ((2 : S) • octonionCross x y) = half •
      ((-2 * ι) • octonionLeafTranspose ι 0 (cross3 (octonionLeafMap ι 0 x) (octonionLeafMap ι 0 y)) +
        octonionLeafTranspose ι 1 (cross3 (octonionLeafMap ι 1 x) (octonionLeafMap ι 1 y)) +
        octonionLeafTranspose ι 2 (cross3 (octonionLeafMap ι 2 x) (octonionLeafMap ι 2 y)) +
        octonionLeafTranspose ι 3 (cross3 (octonionLeafMap ι 3 x) (octonionLeafMap ι 3 y))) :=
    congrArg (fun z => half • z) h
  rw [smul_smul, hh, one_smul] at hhalf
  rw [hhalf]
  unfold octonionLeaf
  have hn : half * (-2 * ι) = -ι := by
    calc
      half * (-2 * ι) = -(half * 2) * ι := by ring
      _ = -ι := by rw [hh]; ring
  simp only [smul_add, smul_smul, hn]
  module

theorem octonion_leaf_correct : Statements.OctonionLeafCorrect (S := S) := by
  intro ι half hι hh x y
  rw [octonion_alternating_formula half hh, octonion_leaf_formula ι half hι hh]

end MachineProofs.CayleyDickson.Proofs

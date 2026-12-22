module

public import specs.«2609.11588».CariowCorrections
public import proofs.«2609.11588».StandardBasisGeometry
public import proofs.«2609.11588».DirectBenchmark

/-! Proofs of the source sparse correction identities and
cardinalities in `specs/2609.11588/CariowCorrections.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open LoopAlgebras LoopAlgebras.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem cariow_correction_coefficient : Statements.CariowCorrectionCoefficient (R := R) := by
  intro n k i
  by_cases hk : k = indexZero n
  · subst k
    rw [(xor_index_zero n i).2]
    by_cases hi : i = indexZero n
    · subst i
      simp [cariowOutputSign, cariowCorrectionSet, (twist_index_zero n (indexZero n)).1, signCoefficient]
    · rw [standard_basis_diagonal_sign n i hi]
      simp [cariowOutputSign, cariowCorrectionSet, hi, signCoefficient]
  · cases hs : twist n i (xorIndex i k) <;>
      simp [cariowOutputSign, cariowCorrectionSet, hk, hs, signCoefficient]

theorem cariow_corrected_convolution : Statements.CariowCorrectedConvolution (R := R) := by
  intro n x y
  rw [direct_product_coordinates]
  funext k
  rw [xor_product_single]
  have ht (i : Index n) :
      signCoefficient R (twist n i (xorIndex i k)) * (x i * y (xorIndex i k)) =
      cariowOutputSign n k * (x i * y (xorIndex i k) -
        2 * (if i ∈ cariowCorrectionSet n k then x i * y (xorIndex i k) else 0)) := by
    rw [cariow_correction_coefficient]
    by_cases hi : i ∈ cariowCorrectionSet n k <;> simp only [hi, ite_true, ite_false] <;> ring
  simp_rw [ht]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2
  simp

omit [CommRing R] in
theorem cariow_correction_excludes_units : Statements.CariowCorrectionExcludesUnits := by
  intro n k hk
  constructor
  · simp [cariowCorrectionSet, hk, (xor_index_zero n k).1, (twist_index_zero n k).1]
  · simp [cariowCorrectionSet, hk, xor_index_self, (twist_index_zero n k).2]

omit [CommRing R] in
theorem cariow_correction_flip : Statements.CariowCorrectionFlip := by
  intro n k hk i hi hik
  have hc (j : Index n) : xorIndex (xorIndex j k) k = j := by
    rw [xor_index_associative, xor_index_self, (xor_index_zero n j).2]
  have hq : xorIndex i k ≠ indexZero n := by
    intro he
    apply hik
    calc
      i = xorIndex (xorIndex i k) k := (hc i).symm
      _ = k := by rw [he, (xor_index_zero n k).1]
  have hneq : i ≠ xorIndex i k := by
    intro he
    have h := (xor_solve n i k i).mp he.symm
    rw [xor_index_self] at h
    exact hk h
  have hs := standard_basis_opposite_signs n i (xorIndex i k) hi hq hneq
  simp only [cariowCorrectionSet, hk, ite_false, Finset.mem_filter, Finset.mem_univ, true_and, hc, hs]
  cases twist n i (xorIndex i k) <;> decide

omit [CommRing R] in
theorem cariow_correction_cardinality : Statements.CariowCorrectionCardinality := by
  intro n hn
  refine ⟨by simp [cariowCorrectionSet], ?_⟩
  intro k hk
  let I := cariowCorrectionSet n k
  let J := Finset.univ \ (I ∪ {indexZero n, k})
  have hu := cariow_correction_excludes_units n k hk
  have hc (i : Index n) : xorIndex (xorIndex i k) k = i := by
    rw [xor_index_associative, xor_index_self, (xor_index_zero n i).2]
  have hunit (i : Index n) (hi : i ≠ indexZero n) (hik : i ≠ k) :
      xorIndex i k ≠ indexZero n ∧ xorIndex i k ≠ k := by
    constructor
    · intro he
      apply hik
      calc
        i = xorIndex (xorIndex i k) k := (hc i).symm
        _ = k := by rw [he, (xor_index_zero n k).1]
    · intro he
      apply hi
      calc
        i = xorIndex (xorIndex i k) k := (hc i).symm
        _ = indexZero n := by rw [he, xor_index_self]
  have hJ (i : Index n) : i ∈ J ↔ i ∉ I ∧ i ≠ indexZero n ∧ i ≠ k := by
    simp only [J, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, Finset.mem_insert, Finset.mem_singleton]
  have hbij : I.card = J.card := by
    apply Finset.card_bij (fun i _ => xorIndex i k)
    · intro i hi
      have hi0 : i ≠ indexZero n := by intro he; subst i; exact hu.1 hi
      have hik : i ≠ k := by intro he; subst i; exact hu.2 hi
      have hx := hunit i hi0 hik
      refine (hJ _).mpr ⟨?_, hx.1, hx.2⟩
      intro he
      exact (cariow_correction_flip n k hk i hi0 hik).mp he hi
    · intro i hi j hj he
      have h := congrArg (fun t => xorIndex t k) he
      simpa only [hc] using h
    · intro j hj
      rcases (hJ j).mp hj with ⟨hjI, hj0, hjk⟩
      exact ⟨xorIndex j k, (cariow_correction_flip n k hk j hj0 hjk).mpr hjI, hc j⟩
  have hdis : Disjoint I {indexZero n, k} := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hu.1 hi
    · have hik := Finset.mem_singleton.mp he
      subst i
      exact hu.2 hi
  have hpair : ({indexZero n, k} : Finset (Index n)).card = 2 := by simp [hk.symm]
  have hsplit := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (I ∪ {indexZero n, k}))
  rw [Finset.card_union_of_disjoint hdis, hpair] at hsplit
  have hcard : Fintype.card (Index n) = 2 ^ n := by simp [Index]
  change J.card + (I.card + 2) = Fintype.card (Index n) at hsplit
  rw [hcard, ← hbij] at hsplit
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow] at hsplit
  change I.card = _
  omega

omit [CommRing R] in
theorem cariow_correction_total : Statements.CariowCorrectionTotal := by
  intro n hn
  have hc := cariow_correction_cardinality n hn
  have hcard : Fintype.card (Index n) = 2 ^ n := by simp [Index]
  have ht : Fintype.card (CariowCorrectionTerm n) = ∑ k : Index n, (cariowCorrectionSet n k).card := by
    simp [CariowCorrectionTerm]
  have hr : ∑ k ∈ (Finset.univ : Finset (Index n)).erase (indexZero n), (cariowCorrectionSet n k).card =
      (2 ^ n - 1) * (2 ^ (n - 1) - 1) := by
    calc
      _ = ∑ k ∈ (Finset.univ : Finset (Index n)).erase (indexZero n), (2 ^ (n - 1) - 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hc.2 k (Finset.mem_erase.mp hk).1
      _ = _ := by simp [hcard]
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Index n))
    (fun k => (cariowCorrectionSet n k).card) (Finset.mem_univ (indexZero n))
  rw [ht, ← hs, hr, hc.1]
  omega

omit [CommRing R] in
theorem cariow_correction_total_closed : Statements.CariowCorrectionTotalClosed := by
  intro n hn
  have hp : 1 ≤ 2 ^ n := by have h : 0 < 2 ^ n := pow_pos (by decide) n; omega
  have hq : 1 ≤ 2 ^ (n - 1) := by have h : 0 < 2 ^ (n - 1) := pow_pos (by decide) _; omega
  have hpow : (2 : ℤ) ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
  rw [cariow_correction_total n hn]
  simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_sub hp, Int.natCast_sub hq,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hpow]
  ring

omit [CommRing R] in
theorem cariow_corrections_nonempty : Statements.CariowCorrectionsNonempty := by
  intro n hn k
  by_cases hk : k = indexZero n
  · subst k
    simp [cariowCorrectionSet]
  · apply Finset.card_pos.mp
    rw [(cariow_correction_cardinality n (by omega)).2 k hk]
    have hp : 0 < 2 ^ (n - 2) := pow_pos (by decide) _
    have hpow : 2 ^ (n - 1) = 2 ^ (n - 2) * 2 := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
      rw [pow_succ]
    rw [hpow]
    omega

omit [CommRing R] in
theorem cariow_corrections_small : Statements.CariowCorrectionsSmall := by
  constructor
  · simpa using cariow_correction_total 1 (by omega)
  · intro k
    by_cases hk : k = indexZero 1
    · subst k
      simp [cariowCorrectionSet]
    · have hc := (cariow_correction_cardinality 1 (by omega)).2 k hk
      have he : (cariowCorrectionSet 1 k).card = 0 := by simpa using hc
      rw [Finset.card_eq_zero] at he
      simp [he, hk]

end MachineProofs.CayleyDickson.Proofs

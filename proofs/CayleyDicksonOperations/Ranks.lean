module

public import specs.CayleyDicksonOperations.Ranks
public import proofs.CayleyDicksonOperations.Basic
public import proofs.Arithmetic.Bilinear
public import proofs.Arithmetic.BilinearOperations
public import proofs.Arithmetic.BilinearTensors
public import proofs.«2609.11588».TensorRank
public import proofs.«2609.11588».ParameterizedAlternatingRank
public import proofs.«2609.11588».QuadraticRanks
public import proofs.«2609.11588».StandardBasisGeometry
public import proofs.«2609.11588».PackedNonrecursive
public import proofs.LoopAlgebras.SharpCoefficients
public import proofs.LoopAlgebras.Decomposition
public import proofs.LoopAlgebras.SignedBasis
public import proofs.LoopAlgebras.SignedLoop
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic

/-! Proofs of the propositions stated in `specs/CayleyDicksonOperations/Ranks.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDicksonOperations.Proofs

open Arithmetic Arithmetic.Proofs CayleyDickson CayleyDickson.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem commutator_tensor_rank_iff : Statements.CommutatorTensorRankIff (R := R) := by
  intro n r
  obtain ⟨f, hf⟩ := commutator_bilinear (R := R) n
  have hfun : (fun x y => f x y) = cdCommutator (R := R) n := funext (fun x => funext (hf x))
  simpa only [commutatorTensor, hfun] using bilinear_tensor_rank_iff f r

theorem commutator_rank_from_multiplication :
    Statements.CommutatorRankFromMultiplication (R := R) := by
  intro n r h
  let L : Coordinates R n →ₗ[R] Coordinates R n := (insertNonunit n).comp (restrictNonunit n)
  have hL : ∀ x, L x = imaginaryPart x := fun x => insert_restrict_nonunit n x
  have h' := bilinear_rank_linear_composition _ r h L L ((2 : R) • L)
  have hfun : (fun x y => ((2 : R) • L) (multiply (fun _ => (-1 : R)) n (L x) (L y))) =
      cdCommutator n := by
    funext x y
    rw [LinearMap.smul_apply, hL, hL, hL, commutator_imaginary_product]
  rwa [hfun] at h'

theorem commutator_rank_from_alternating (half : R) :
    Statements.CommutatorRankFromAlternating half := by
  intro hhalf n r h
  have h' := bilinear_rank_linear_composition _ r h (restrictNonunit n) (restrictNonunit n)
    ((2 : R) • LinearMap.id)
  have hfun : (fun x y => ((2 : R) • (LinearMap.id : Coordinates R n →ₗ[R] Coordinates R n))
      (alternating (fun _ => (-1 : R)) half n (insertNonunit n (restrictNonunit n x))
        (insertNonunit n (restrictNonunit n y)))) = cdCommutator n := by
    funext x y
    rw [LinearMap.smul_apply, LinearMap.id_apply, commutator_alternating half hhalf]
  rwa [hfun] at h'

theorem real_commutator_tensor_rank : Statements.RealCommutatorTensorRank := by
  have hμ : ∀ k : ℕ, 1 ≤ k → (fun _ => (-1 : ℝ)) k ≠ 0 := fun _ _ => by norm_num
  obtain ⟨h1, h2, h3, h4⟩ := parameterized_real_alternating_ranks (fun _ => (-1 : ℝ)) hμ
  have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have t := fun n r h => (commutator_tensor_rank_iff (R := ℝ) n r).mpr
    (commutator_rank_from_alternating (1 / 2 : ℝ) hhalf n r h)
  exact ⟨t 1 0 h1, t 2 6 h2, t 3 36 h3, fun n hn => t n _ (h4 n hn)⟩

theorem square_root_field_commutator_tensor_rank (F : Type u) [Field F] :
    Statements.SquareRootFieldCommutatorTensorRank F := by
  intro hchar hsq n hn
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hhalf : (1 / 2 : F) * 2 = 1 := by field_simp
  have hμ : ∀ k : ℕ, 1 ≤ k → (fun _ => (-1 : F)) k ≠ 0 := fun _ _ => neg_ne_zero.mpr one_ne_zero
  have h := square_parameter_root_ranks F (fun _ => (-1 : F)) hchar hμ (fun _ _ => hsq) n hn
  exact (commutator_tensor_rank_iff (R := F) n _).mpr
    (commutator_rank_from_alternating (1 / 2 : F) hhalf n _ h)

theorem field_commutator_tensor_rank (F : Type u) [Field F] :
    Statements.FieldCommutatorTensorRank F := by
  intro hchar n hn
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hhalf : (1 / 2 : F) * 2 = 1 := by field_simp
  have hμ : ∀ k : ℕ, 1 ≤ k → (fun _ => (-1 : F)) k ≠ 0 := fun _ _ => neg_ne_zero.mpr one_ne_zero
  have halt : HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex n → F =>
      alternating (fun _ => (-1 : F)) (1 / 2) n (insertNonunit n x) (insertNonunit n y))
      (((9 * (n : ℤ) - 21) * 2 ^ (n - 1) + 12).toNat) := by
    by_cases hsq : IsSquare (-1 : F)
    · have h := square_parameter_root_ranks F (fun _ => (-1 : F)) hchar hμ (fun _ _ => hsq) n hn
      refine bilinear_rank_monotone _ _ _ ?_ h
      apply Int.toNat_le_toNat
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      have e1 : m + 2 - 1 = m + 1 := by omega
      rw [e1, pow_succ, pow_succ]
      have hp : (0 : ℤ) ≤ 2 ^ m := by positivity
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
        push_cast
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 6 * m - 6 by linarith) hp]
    · -- `K = F[t]/(t²+1)` is a quadratic field containing `ι`
      let f : Polynomial F := Polynomial.X ^ 2 + 1
      have hdeg : f.natDegree = 2 := by
        simp only [f]; compute_degree!
      have hroot : ∀ x : F, ¬ f.IsRoot x := by
        intro x hx
        apply hsq
        refine ⟨x, ?_⟩
        simp only [f, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one] at hx
        linear_combination (-1 : F) * hx
      have hirr : Irreducible f :=
        Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) hroot
      have : Fact (Irreducible f) := ⟨hirr⟩
      have hf0 : f ≠ 0 := hirr.ne_zero
      let ι : AdjoinRoot f := AdjoinRoot.root f
      have hι : ι * ι = -1 := by
        have := AdjoinRoot.eval₂_root f
        simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_one] at this
        linear_combination this
      have hfin : Module.finrank F (AdjoinRoot f) = 2 := by
        rw [(AdjoinRoot.powerBasis hf0).finrank]
        exact hdeg
      exact quadratic_root_ranks F (AdjoinRoot f) (-1) ι hsq (by rw [hι]; simp) hfin
        (fun _ => (-1 : F)) hchar hμ ⟨fun _ => ι, fun _ _ => by rw [hι]; simp⟩ n hn
  exact (commutator_tensor_rank_iff (R := F) n _).mpr
    (commutator_rank_from_alternating (1 / 2 : F) hhalf n _ halt)

theorem ring_multiplication_tensor_rank : Statements.RingMultiplicationTensorRank (R := R) := by
  intro htwo n hn
  exact (multiplication_tensor_rank_iff (fun _ => (-1 : R)) n _).mpr
    (LoopAlgebras.Proofs.standard_cd_sharp_rank (R := R) htwo n hn)

theorem ring_commutator_tensor_rank : Statements.RingCommutatorTensorRank (R := R) := by
  intro htwo n hn
  exact (commutator_tensor_rank_iff (R := R) n _).mpr (commutator_rank_from_multiplication n _
    (LoopAlgebras.Proofs.standard_cd_sharp_rank (R := R) htwo n hn))

theorem ring_tensor_ranks_quasilinear : Statements.RingTensorRanksQuasilinear (R := R) := by
  intro htwo n hn
  have hle : (((9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10).toNat) ≤ 5 * n * 2 ^ n := by
    rw [Int.toNat_le]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    have hp : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hm : (0 : ℤ) ≤ m := by positivity
    push_cast
    nlinarith
  exact ⟨(ring_multiplication_tensor_rank htwo n hn).trans hle,
    (ring_commutator_tensor_rank htwo n hn).trans hle⟩

theorem multiplication_rank_lower_bound [Nontrivial R] :
    Statements.MultiplicationRankLowerBound (R := R) := by
  intro n r ⟨L, M, w, h⟩
  let Φ : (Fin r → R) →ₗ[R] Coordinates R n :=
    ∑ j, (LinearMap.proj j).smulRight (M j (scalar n 1) • w j)
  have hΦ : ∀ x, Φ (fun j => L j x) = x := by
    intro x
    have hx := h x (scalar n 1)
    rw [(scalar_multiplication (fun _ => (-1 : R)) n).2, one_smul] at hx
    conv_rhs => rw [hx]
    simp only [Φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_smul]
  have hsurj : Function.Surjective Φ := fun x => ⟨_, hΦ x⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at hle
  simpa using hle

theorem multiplication_tensor_rank_lower_bound [Nontrivial R] :
    Statements.MultiplicationTensorRankLowerBound (R := R) := by
  intro n
  exact multiplication_rank_lower_bound n _
    ((multiplication_tensor_rank_iff (fun _ => (-1 : R)) n _).mp le_rfl)

theorem commutator_rank_lower_bound (F : Type u) [Field F] :
    Statements.CommutatorRankLowerBound F := by
  intro hchar n hn r ⟨L, M, w, h⟩
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  let W : Submodule F (Coordinates F n) := Submodule.span F (Set.range w)
  have hmem : ∀ x y, cdCommutator n x y ∈ W := by
    intro x y
    rw [h x y]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  let e : NonunitIndex n → Coordinates F n := fun k => LoopAlgebras.coefficientBasis F n k.val
  have hcard : Fintype.card (LoopAlgebras.Index n) = 2 ^ n := by simp
  have he : ∀ k, e k ∈ W := by
    intro k
    have hk : k.val ≠ LoopAlgebras.indexZero n := k.property
    obtain ⟨a, ha0, hak⟩ : ∃ a : LoopAlgebras.Index n, a ≠ LoopAlgebras.indexZero n ∧ a ≠ k.val := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset (LoopAlgebras.Index n)) ⊆
          {LoopAlgebras.indexZero n, k.val} := by
        intro a _
        by_cases ha : a = LoopAlgebras.indexZero n
        · simp [ha]
        · simp [hno a ha]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, hcard] at this
      have h4 : 4 ≤ 2 ^ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      have := this.trans (Finset.card_le_two)
      omega
    set b := LoopAlgebras.xorIndex a k.val with hbdef
    have hab_k : LoopAlgebras.xorIndex a b = k.val := (LoopAlgebras.Proofs.xor_index_cancel n a k.val).1
    have hb0 : b ≠ LoopAlgebras.indexZero n := by
      intro hb
      apply hak
      have := hab_k
      rw [hb, (LoopAlgebras.Proofs.xor_index_zero n a).2] at this
      exact this
    have hab : a ≠ b := by
      intro hab
      apply hk
      rw [← hab_k, ← hab, LoopAlgebras.Proofs.xor_index_self]
    have hsign := standard_basis_opposite_signs n a b ha0 hb0 hab
    have hcomm : cdCommutator n (LoopAlgebras.coefficientBasis F n a)
        (LoopAlgebras.coefficientBasis F n b) =
        (2 * LoopAlgebras.signCoefficient F (LoopAlgebras.twist n a b)) • e k := by
      rw [cdCommutator, LoopAlgebras.Proofs.coefficient_basis_product,
        LoopAlgebras.Proofs.coefficient_basis_product, hsign,
        LoopAlgebras.Proofs.xor_commutative n b a, hab_k]
      cases LoopAlgebras.twist n a b <;>
        simp [LoopAlgebras.signCoefficient, e, two_smul, sub_eq_add_neg]
    have hs : (2 * LoopAlgebras.signCoefficient F (LoopAlgebras.twist n a b)) ≠ 0 := by
      cases LoopAlgebras.twist n a b <;> simp [LoopAlgebras.signCoefficient, h2]
    have hm := hmem (LoopAlgebras.coefficientBasis F n a) (LoopAlgebras.coefficientBasis F n b)
    rw [hcomm] at hm
    exact (Submodule.smul_mem_iff W hs).mp hm
  have heq : e = fun k => (Pi.basisFun F (LoopAlgebras.Index n)) k.val := by
    funext k i
    simp [e, LoopAlgebras.Proofs.coefficient_basis_apply, Pi.basisFun_apply, Pi.single_apply]
  have hli : LinearIndependent F e := by
    rw [heq]
    exact (Pi.basisFun F (LoopAlgebras.Index n)).linearIndependent.comp Subtype.val
      Subtype.val_injective
  have hspan : Submodule.span F (Set.range e) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact he k)
  have h1 : Fintype.card (NonunitIndex n) ≤ Module.finrank F W := by
    rw [← finrank_span_eq_card hli]
    exact Submodule.finrank_mono hspan
  have h3 : Module.finrank F W ≤ r := by
    have := finrank_range_le_card (R := F) w
    rw [Fintype.card_fin] at this
    exact this
  rw [nonunit_index_card] at h1
  omega

theorem commutator_tensor_rank_lower_bound (F : Type u) [Field F] :
    Statements.CommutatorTensorRankLowerBound F := by
  intro hchar n hn
  exact commutator_rank_lower_bound F hchar n hn _
    ((commutator_tensor_rank_iff (R := F) n _).mp le_rfl)

end MachineProofs.CayleyDicksonOperations.Proofs

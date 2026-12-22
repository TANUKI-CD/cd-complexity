module

public import specs.Arithmetic.BilinearTensors
public import proofs.Arithmetic.Bilinear

/-! Proofs of the actual tensor-rank interpretation of the
source's bilinear linear-form decompositions. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w t z z'
variable {R : Type u} [CommRing R]
variable {U : Type v} {V : Type w} {W : Type t}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module R U] [Module R V] [Module R W]

theorem finite_indexed_tensor_rank (α : Type z) [Fintype α] :
    Statements.FiniteIndexedTensorRank (R := R) (U := U) (V := V) (W := W) α := by
  classical
  intro L M weight
  let e := Fintype.equivFin α
  refine ⟨L ∘ e.symm, M ∘ e.symm, weight ∘ e.symm, ?_⟩
  exact (e.symm.sum_comp (fun j => TensorProduct.tmul R (L j)
    (TensorProduct.tmul R (M j) (weight j)))).symm

theorem tensor_rank_zero : Statements.TensorRankZero (R := R) (U := U) (V := V) (W := W) := by
  intro r
  exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp⟩

theorem tensor_rank_pure : Statements.TensorRankPure (R := R) (U := U) (V := V) (W := W) := by
  intro L M weight
  exact ⟨fun _ => L, fun _ => M, fun _ => weight, by simp⟩

theorem tensor_rank_addition : Statements.TensorRankAddition (R := R) (U := U) (V := V) (W := W) := by
  intro T T' r s ⟨L, M, weight, hT⟩ ⟨L', M', weight', hT'⟩
  have h := finite_indexed_tensor_rank (R := R) (Fin r ⊕ Fin s)
    (Sum.elim L L') (Sum.elim M M') (Sum.elim weight weight')
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim, ← hT, ← hT'] using h

theorem tensor_rank_monotone : Statements.TensorRankMonotone (R := R) (U := U) (V := V) (W := W) := by
  intro T r s hrs hT
  have h := tensor_rank_addition T 0 r (s - r) hT (tensor_rank_zero (s - r))
  simpa only [add_zero, Nat.add_sub_of_le hrs] using h

theorem tensor_rank_exists : Statements.TensorRankExists (R := R) (U := U) (V := V) (W := W) := by
  have hpure (L : Module.Dual R U) (z : TensorProduct R (Module.Dual R V) W) :
      ∃ r : ℕ, HasTensorRankAtMost (TensorProduct.tmul R L z) r := by
    induction z using TensorProduct.inductionOn with
    | tmul M weight => exact ⟨1, tensor_rank_pure L M weight⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      rw [TensorProduct.tmul_add]
      exact ⟨r + s, tensor_rank_addition _ _ r s hr hs⟩
  intro T
  induction T using TensorProduct.inductionOn with
  | tmul L z => exact hpure L z
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, tensor_rank_addition _ _ r s hr hs⟩

theorem tensor_rank_attained : Statements.TensorRankAttained (R := R) (U := U) (V := V) (W := W) := by
  intro T
  exact csInf_mem (α := ℕ) (tensor_rank_exists T)

theorem tensor_rank_le_iff : Statements.TensorRankLeIff (R := R) (U := U) (V := V) (W := W) := by
  intro T r
  constructor
  · intro h
    exact tensor_rank_monotone T (bilinearTensorRank T) r h (tensor_rank_attained T)
  · intro h
    exact csInf_le' (α := ℕ) h

variable {α : Type z} {β : Type z'} [Fintype α] [Fintype β]
variable {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]

theorem bilinear_tensor_pure_evaluation_of_bases :
    Statements.BilinearTensorPureEvaluationOfBases (R := R) (U := U) (V := V)
      (W := W) (α := α) (β := β) := by
  intro bU bV L M weight x y
  simp [bilinearTensorEquivOfBases, TensorProduct.congr_tmul, smul_smul]

theorem bilinear_tensor_rank_of_bases_iff :
    Statements.BilinearTensorRankOfBasesIff (R := R) (U := U) (V := V)
      (W := W) (α := α) (β := β) := by
  intro bU bV f r
  rw [tensor_rank_le_iff]
  constructor
  · rintro ⟨L, M, weight, hT⟩
    refine ⟨L, M, weight, ?_⟩
    intro x y
    have h := congrArg (fun T => bilinearTensorEquivOfBases bU bV W T x y) hT
    simpa only [LinearEquiv.apply_symm_apply, _root_.map_sum, LinearMap.sum_apply,
      bilinear_tensor_pure_evaluation_of_bases] using h
  · rintro ⟨L, M, weight, hf⟩
    refine ⟨L, M, weight, ?_⟩
    apply (bilinearTensorEquivOfBases bU bV W).injective
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simpa only [_root_.map_sum, LinearMap.sum_apply,
      bilinear_tensor_pure_evaluation_of_bases] using hf x y

theorem bilinear_tensor_pure_evaluation :
    Statements.BilinearTensorPureEvaluation (R := R) (ι := ι) (κ := κ) (W := W) := by
  intro L M weight x y
  exact bilinear_tensor_pure_evaluation_of_bases (Pi.basisFun R ι) (Pi.basisFun R κ) L M weight x y

theorem bilinear_tensor_structure_constants :
    Statements.BilinearTensorStructureConstants (R := R) (ι := ι) (κ := κ) (W := W) := by
  classical
  intro f
  apply (bilinearTensorEquiv ι κ W).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (Pi.basisFun R ι).ext
  intro i
  apply (Pi.basisFun R κ).ext
  intro j
  simp [coordinateBilinearTensor, _root_.map_sum, LinearMap.sum_apply,
    bilinear_tensor_pure_evaluation, Pi.basisFun_apply, Pi.single_apply]

theorem bilinear_tensor_evaluation :
    Statements.BilinearTensorEvaluation (R := R) (ι := ι) (κ := κ) (W := W) := by
  intro f x y
  rw [← bilinear_tensor_structure_constants f, LinearEquiv.apply_symm_apply]

theorem bilinear_tensor_rank_iff :
    Statements.BilinearTensorRankIff (R := R) (ι := ι) (κ := κ) (W := W) := by
  intro f r
  rw [tensor_rank_le_iff]
  constructor
  · rintro ⟨L, M, weight, hT⟩
    refine ⟨L, M, weight, ?_⟩
    intro x y
    have h := congrArg (fun T => bilinearTensorEquiv ι κ W T x y) hT
    simpa only [bilinear_tensor_evaluation, _root_.map_sum, LinearMap.sum_apply,
      bilinear_tensor_pure_evaluation] using h
  · rintro ⟨L, M, weight, hf⟩
    refine ⟨L, M, weight, ?_⟩
    apply (bilinearTensorEquiv ι κ W).injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simpa only [bilinear_tensor_evaluation, _root_.map_sum, LinearMap.sum_apply,
      bilinear_tensor_pure_evaluation] using hf x y

end MachineProofs.Arithmetic.Proofs

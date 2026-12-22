module

public import specs.LoopAlgebras.CentralSignedBasis
public import proofs.LoopAlgebras.Tensor
public import proofs.LoopAlgebras.CentralProduct
public import proofs.LoopAlgebras.SignedBasis
public import proofs.LoopAlgebras.SignedLoop
public import proofs.LoopAlgebras.HadamardSchedule
public import proofs.«2609.11588».StandardBasisGeometry

/-! Proofs of the signed-basis-tensor statements specified in
`specs/LoopAlgebras/CentralSignedBasis.lean`. -/

set_option autoImplicit false

public section

open TensorProduct

namespace MachineProofs.LoopAlgebras.Proofs

theorem central_signed_order : Statements.CentralSignedOrder := by
  intro n m
  simp [SignedIndex, Fintype.card_prod, index_cardinality, pow_add]

theorem central_interchange_isomorphism : Statements.CentralInterchangeIsomorphism := by
  intro n m
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun a b => ?_⟩
  · have h1 := congrArg Prod.fst h
    have h2 := (centralIndex m n).injective (congrArg Prod.snd h)
    simp only [Prod.mk.injEq] at h2
    refine Prod.ext h1 ((centralIndex n m).symm.injective (Prod.ext h2.2 h2.1))
  · refine ⟨(b.1, centralIndex n m (((centralIndex m n).symm b.2).2, ((centralIndex m n).symm b.2).1)), ?_⟩
    simp [centralInterchange]
  · rcases a with ⟨sa, a⟩
    rcases b with ⟨sb, b⟩
    simp only [centralInterchange, centralMultiply, signedMultiplyWith, centralTwist,
      Equiv.symm_apply_apply]
    obtain ⟨p, q, rfl⟩ : ∃ p q, a = centralIndex n m (p, q) := ⟨_, _, ((centralIndex n m).apply_symm_apply a).symm⟩
    obtain ⟨r, s, rfl⟩ : ∃ r s, b = centralIndex n m (r, s) := ⟨_, _, ((centralIndex n m).apply_symm_apply b).symm⟩
    rw [← central_index_xor]
    simp only [Equiv.symm_apply_apply]
    rw [← central_index_xor]
    congr 1
    cases sa <;> cases sb <;> cases twist n p r <;> cases twist m q s <;> rfl

theorem signed_loop_center : Statements.SignedLoopCenter := by
  intro n hn a
  constructor
  · intro hcomm
    by_contra hp
    let e0 : Index n := fun i => decide (i.val = 0)
    let e1 : Index n := fun i => decide (i.val = 1)
    have he0 : e0 ≠ indexZero n := by
      intro h; have := congrFun h ⟨0, by omega⟩; simp [e0, indexZero] at this
    have he1 : e1 ≠ indexZero n := by
      intro h; have := congrFun h ⟨1, by omega⟩; simp [e1, indexZero] at this
    have he01 : e0 ≠ e1 := by
      intro h; have := congrFun h ⟨0, by omega⟩; simp [e0, e1] at this
    obtain ⟨q, hq0, hqa⟩ : ∃ q : Index n, q ≠ indexZero n ∧ q ≠ a.2 := by
      by_cases ha : a.2 = e0
      · exact ⟨e1, he1, by rw [ha]; exact he01.symm⟩
      · exact ⟨e0, he0, fun h => ha h.symm⟩
    have hopp := CayleyDickson.Proofs.standard_basis_opposite_signs n a.2 q hp hq0 (Ne.symm hqa)
    have h := congrArg Prod.fst (hcomm (false, q))
    simp only [signedMultiply] at h
    rw [hopp] at h
    cases a.1 <;> cases twist n a.2 q <;> simp at h
  · intro ha b
    rcases a with ⟨s, p⟩
    simp only at ha
    subst ha
    simp only [signedMultiply, (twist_index_zero n b.2).1, (twist_index_zero n b.2).2]
    rw [xor_commutative n]
    congr 1
    cases s <;> cases b.1 <;> rfl

/-- Coordinates of a signed basis tensor. -/
theorem central_signed_basis_rule : Statements.CentralSignedBasisRule := by
  intro n m
  -- every signed basis tensor is a signed pure tensor of basis vectors
  have hsign : ∀ a : SignedIndex (n + m), integerCentralBasis n m a =
      signCoefficient ℤ a.1 • (integerBasis n ((centralIndex n m).symm a.2).1 ⊗ₜ[ℤ]
        integerBasis m ((centralIndex n m).symm a.2).2) := by
    intro a
    cases ha : a.1 <;> simp [integerCentralBasis, ha, signCoefficient]
  have hcoord : ∀ (a : SignedIndex (n + m)) (k : Index (n + m)),
      centralTensorCoordinates ℤ n m (integerCentralBasis n m a) k =
        if k = a.2 then signCoefficient ℤ a.1 else 0 := by
    intro a k
    rw [hsign, map_smul]
    obtain ⟨p, q, rfl⟩ : ∃ p q, k = centralIndex n m (p, q) :=
      ⟨_, _, ((centralIndex n m).apply_symm_apply k).symm⟩
    rw [Pi.smul_apply, central_tensor_pure_coordinates]
    simp only [integerBasis, smul_eq_mul]
    by_cases hk : centralIndex n m (p, q) = a.2
    · have h := congrArg (centralIndex n m).symm hk
      simp only [Equiv.symm_apply_apply] at h
      rw [if_pos hk, ← h]
      simp
    · rw [if_neg hk]
      have : ¬ (p = ((centralIndex n m).symm a.2).1 ∧ q = ((centralIndex n m).symm a.2).2) := by
        rintro ⟨rfl, rfl⟩
        exact hk (by simp)
      by_cases hp : p = ((centralIndex n m).symm a.2).1
      · have hq : q ≠ ((centralIndex n m).symm a.2).2 := fun hq => this ⟨hp, hq⟩
        simp [hp, hq]
      · simp [hp]
  refine ⟨fun a b h => ?_, fun f g hf hg a b => ?_⟩
  · have h1 := hcoord a a.2
    rw [h, hcoord b a.2, if_pos rfl] at h1
    by_cases hab : a.2 = b.2
    · rw [if_pos hab] at h1
      refine Prod.ext ?_ hab
      cases ha : a.1 <;> cases hb : b.1 <;> simp [ha, hb, signCoefficient] at h1 ⊢ <;> omega
    · rw [if_neg hab] at h1
      cases ha : a.1 <;> simp [ha, signCoefficient] at h1
  · rw [hsign a, hsign b, hsign (centralMultiply n m a b)]
    rw [LinearMap.map_smul₂, map_smul, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, hf, hg,
      unsigned_basis_rule n, unsigned_basis_rule m]
    obtain ⟨sa, ia⟩ := a
    obtain ⟨sb, ib⟩ := b
    obtain ⟨p, q, rfl⟩ : ∃ p q, ia = centralIndex n m (p, q) :=
      ⟨_, _, ((centralIndex n m).apply_symm_apply ia).symm⟩
    obtain ⟨r, s, rfl⟩ : ∃ r s, ib = centralIndex n m (r, s) :=
      ⟨_, _, ((centralIndex n m).apply_symm_apply ib).symm⟩
    simp only [Equiv.symm_apply_apply, centralMultiply, signedMultiplyWith, centralTwist]
    rw [← central_index_xor, Equiv.symm_apply_apply]
    cases sa <;> cases sb <;> cases twist n p r <;> cases twist m q s <;>
      simp [signCoefficient, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

theorem central_pair_map : Statements.CentralPairMap := by
  intro n m
  have htensor : ∀ a : SignedIndex n × SignedIndex m,
      integerTensorOfPair n m a = integerCentralBasis n m (centralNormalize n m a) := by
    rintro ⟨⟨s, p⟩, ⟨t, q⟩⟩
    simp only [integerTensorOfPair, integerCentralBasis, centralNormalize, integerSignedBasis,
      Equiv.symm_apply_apply]
    cases s <;> cases t <;> simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  refine ⟨htensor, ?_, ?_⟩
  · rintro ⟨⟨sa, p⟩, ⟨ta, q⟩⟩ ⟨⟨sb, r⟩, ⟨tb, s⟩⟩
    simp only [centralMultiply, signedMultiplyWith, centralNormalize, centralTwist,
      Equiv.symm_apply_apply, signedMultiply]
    rw [central_index_xor]
    congr 1
    cases sa <;> cases ta <;> cases sb <;> cases tb <;>
      cases twist n p r <;> cases twist m q s <;> rfl
  · intro a b
    rw [htensor, htensor]
    constructor
    · intro h
      have hn := (central_signed_basis_rule n m).1 h
      obtain ⟨s, hs⟩ := (central_cosets n m a b).1 hn
      cases s
      · left
        rw [hs]
        simp
      · right
        rw [hs]
        simp
    · rintro (rfl | rfl)
      · rfl
      · congr 1
        rcases a with ⟨⟨sa, p⟩, ⟨ta, q⟩⟩
        cases sa <;> cases ta <;> rfl

end MachineProofs.LoopAlgebras.Proofs

module

public import specs.LoopAlgebras.SignedLoop
public import proofs.LoopAlgebras.SignedBasis
public import proofs.LoopAlgebras.Basic

/-! Proofs of the actual signed loop, central sign subloop and
quotient specified in `specs/LoopAlgebras/SignedLoop.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

theorem xor_index_associative : Statements.XorIndexAssociative := by
  intro n p q r
  funext i
  change Bool.xor (Bool.xor (p i) (q i)) (r i) = Bool.xor (p i) (Bool.xor (q i) (r i))
  exact Bool.xor_assoc _ _ _

theorem xor_index_zero : Statements.XorIndexZero := by
  intro n p
  constructor <;> funext i <;> simp [xorIndex, indexZero]

theorem xor_index_self : Statements.XorIndexSelf := by
  intro n p
  funext i
  simp [xorIndex, indexZero]

theorem xor_index_cancel : Statements.XorIndexCancel := by
  intro n p q
  constructor <;> funext i <;> simp [xorIndex]

theorem conjugation_sign_zero : Statements.ConjugationSignZero := by
  intro n
  simp [conjugationSign, indexZero]

theorem twist_index_zero : Statements.TwistIndexZero := by
  intro n
  induction n with
  | zero => intro p; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro p
    cases p using Fin.consCases with
    | cons side p =>
      have hz : indexZero (n + 1) = Fin.cons false (indexZero n) := CayleyDickson.Proofs.zero_index_cons n
      rw [hz]
      cases side <;> simp [twist, ih, conjugation_sign_zero]

theorem signed_sign_products : Statements.SignedSignProducts := by
  intro n s a
  rcases a with ⟨t, p⟩
  simp [signedSign, signedMultiply, (twist_index_zero n p).1, (twist_index_zero n p).2,
    (xor_index_zero n p).1, (xor_index_zero n p).2]

theorem signed_one_identity : Statements.SignedOneIdentity := by
  intro n a
  have h := signed_sign_products n false a
  rcases a with ⟨s, p⟩
  simpa only [signedOne, Prod.fst, Prod.snd, Bool.false_xor, Bool.xor_false] using h

theorem signed_division_products : Statements.SignedDivisionProducts := by
  intro n a b c
  constructor
  · apply Prod.ext
    · change Bool.xor (Bool.xor a.1 (Bool.xor (Bool.xor a.1 c.1) (twist n a.2 (xorIndex a.2 c.2))))
        (twist n a.2 (xorIndex a.2 c.2)) = c.1
      cases a.1 <;> cases c.1 <;> cases twist n a.2 (xorIndex a.2 c.2) <;> rfl
    · exact (xor_index_cancel n a.2 c.2).1
  · apply Prod.ext
    · change Bool.xor (Bool.xor (Bool.xor (Bool.xor c.1 b.1) (twist n (xorIndex c.2 b.2) b.2)) b.1)
        (twist n (xorIndex c.2 b.2) b.2) = c.1
      cases c.1 <;> cases b.1 <;> cases twist n (xorIndex c.2 b.2) b.2 <;> rfl
    · exact (xor_index_cancel n c.2 b.2).2

theorem signed_division_cancel : Statements.SignedDivisionCancel := by
  intro n a b
  constructor
  · apply Prod.ext
    · simp only [signedLeftDivide, signedMultiply, (xor_index_cancel n a.2 b.2).1]
      cases a.1 <;> cases b.1 <;> cases twist n a.2 b.2 <;> rfl
    · exact (xor_index_cancel n a.2 b.2).1
  · apply Prod.ext
    · simp only [signedRightDivide, signedMultiply, (xor_index_cancel n a.2 b.2).2]
      cases a.1 <;> cases b.1 <;> cases twist n a.2 b.2 <;> rfl
    · exact (xor_index_cancel n a.2 b.2).2

theorem signed_loop_laws : Statements.SignedLoopLaws := by
  intro n
  refine ⟨signed_one_identity n, ?_, ?_⟩
  · intro a c
    refine ⟨signedLeftDivide n a c, (signed_division_products n a a c).1, ?_⟩
    intro b hb
    have h := congrArg (signedLeftDivide n a) hb
    rw [(signed_division_cancel n a b).1] at h
    exact h
  · intro b c
    refine ⟨signedRightDivide n c b, (signed_division_products n b b c).2, ?_⟩
    intro a ha
    have h := congrArg (fun z => signedRightDivide n z b) ha
    rw [(signed_division_cancel n a b).2] at h
    exact h

theorem signed_sign_multiplication : Statements.SignedSignMultiplication := by
  intro n s t
  exact (signed_sign_products n s (signedSign n t)).1

theorem sign_subloop_closed : Statements.SignSubloopClosed := by
  intro n
  refine ⟨rfl, ?_⟩
  intro h k hh hk
  change h.2 = indexZero n at hh
  change k.2 = indexZero n at hk
  change xorIndex h.2 k.2 = indexZero n ∧ xorIndex h.2 k.2 = indexZero n ∧ xorIndex h.2 k.2 = indexZero n
  rw [hh, hk, xor_index_self]
  exact ⟨rfl, rfl, rfl⟩

theorem sign_subloop_card : Statements.SignSubloopCard := by
  intro n
  let e : {a : SignedIndex n // a ∈ signSubloop n} ≃ Bool := {
    toFun := fun h => h.val.1
    invFun := fun s => ⟨signedSign n s, rfl⟩
    left_inv := by
      intro h
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact h.property.symm
    right_inv := fun _ => rfl
  }
  exact (Nat.card_congr e).trans (by simp)

theorem sign_subloop_central : Statements.SignSubloopCentral := by
  intro n h hh a b
  rcases h with ⟨s, p⟩
  change p = indexZero n at hh
  subst p
  rcases a with ⟨t, q⟩
  rcases b with ⟨v, r⟩
  have hl (p : Index n) : twist n (indexZero n) p = false := (twist_index_zero n p).1
  have hr (p : Index n) : twist n p (indexZero n) = false := (twist_index_zero n p).2
  have hzl (p : Index n) : xorIndex (indexZero n) p = p := (xor_index_zero n p).1
  have hzr (p : Index n) : xorIndex p (indexZero n) = p := (xor_index_zero n p).2
  cases s <;> cases t <;> cases v <;> cases ht : twist n q r <;>
    simp [signedMultiply, hl, hr, hzl, hzr, ht]

theorem sign_congruence_multiplication : Statements.SignCongruenceMultiplication := by
  intro n a a' b b' ha hb
  change a.2 = a'.2 at ha
  change b.2 = b'.2 at hb
  change xorIndex a.2 b.2 = xorIndex a'.2 b'.2
  rw [ha, hb]

theorem sign_congruence_divisions : Statements.SignCongruenceDivisions := by
  intro n a a' b b' ha hb
  change a.2 = a'.2 at ha
  change b.2 = b'.2 at hb
  constructor <;> change xorIndex a.2 b.2 = xorIndex a'.2 b'.2 <;> rw [ha, hb]

theorem sign_coset_description : Statements.SignCosetDescription := by
  intro n a b
  rcases a with ⟨s, p⟩
  rcases b with ⟨t, q⟩
  change p = q ↔ ∃ z, (t, q) = signedMultiply n (signedSign n z) (s, p)
  constructor
  · intro h
    subst q
    refine ⟨Bool.xor t s, ?_⟩
    rw [(signed_sign_products n (Bool.xor t s) (s, p)).1]
    apply Prod.ext
    · cases s <;> cases t <;> rfl
    · rfl
  · rintro ⟨z, hz⟩
    rw [(signed_sign_products n z (s, p)).1] at hz
    exact (congrArg Prod.snd hz).symm

theorem sign_subloop_normal : Statements.SignSubloopNormal := by
  intro n
  exact ⟨signCongruence n, fun _ => Iff.rfl, sign_congruence_multiplication n, sign_congruence_divisions n⟩

theorem sign_quotient_equality : Statements.SignQuotientEquality := by
  intro n a b
  exact Quotient.eq

theorem sign_quotient_index_inverse : Statements.SignQuotientIndexInverse := by
  intro n
  constructor
  · intro x
    refine Quotient.inductionOn x ?_
    intro a
    exact Quotient.sound rfl
  · intro p
    rfl

theorem sign_quotient_multiply : Statements.SignQuotientMultiply := by
  intro n a b
  exact Quotient.sound rfl

theorem sign_quotient_equivalence : Statements.SignQuotientEquivalence := by
  intro n
  let e : SignQuotient n ≃ Index n := {
    toFun := signQuotientIndex n
    invFun := signQuotientClass n
    left_inv := (sign_quotient_index_inverse n).1
    right_inv := (sign_quotient_index_inverse n).2
  }
  exact ⟨e, fun _ => rfl, rfl, fun _ _ => rfl⟩

theorem signed_sign_interpretation : Statements.SignedSignInterpretation := by
  intro n s
  have hb : integerBasis n (indexZero n) = CayleyDickson.scalar n (1 : ℤ) := by
    funext i
    rw [CayleyDickson.Proofs.scalar_coordinate_formula]
    rfl
  cases s <;> simp [integerSignedBasis, signedSign, hb]

end MachineProofs.LoopAlgebras.Proofs

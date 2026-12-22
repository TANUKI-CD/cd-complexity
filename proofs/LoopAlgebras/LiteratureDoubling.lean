module

public import specs.LoopAlgebras.LiteratureDoubling
public import proofs.LoopAlgebras.SignedLoop
public import proofs.LoopAlgebras.Structure

/-! Proofs identifying the cited doubled-loop presentations with
the source paper's signed integer basis loops. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u

theorem signed_doubling_inverse : Statements.SignedDoublingInverse := by
  intro n
  constructor
  · rintro ⟨side, sign, p⟩
    simp [signedDoublingMap, signedDoublingInverse]
  · rintro ⟨sign, p⟩
    apply Prod.ext
    · rfl
    · exact Fin.cons_self_tail p

theorem signed_doubling_multiplication : Statements.SignedDoublingMultiplication := by
  rintro n ⟨side, sign, p⟩ ⟨otherSide, otherSign, q⟩
  cases side <;> cases otherSide <;>
    simp only [literatureDoublingProduct, signedDoublingMap, signedMultiply,
      signedConjugate, signedNegative, twist, Fin.cons_zero, Fin.tail_cons, xor_cons]
  all_goals try rw [xor_commutative n q p]
  all_goals
    cases sign <;> cases otherSign <;> cases conjugationSign p <;>
      cases conjugationSign q <;> cases twist n p q <;> cases twist n q p <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem literature_quaternion_presentation : Statements.LiteratureQuaternionPresentation := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem literature_octonion_presentation : Statements.LiteratureOctonionPresentation := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem literature_octonion_commutant : Statements.LiteratureOctonionCommutant := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem literature_octonion_center : Statements.LiteratureOctonionCenter := by
  intro a
  constructor
  · intro ha
    exact (literature_octonion_commutant a).mp ha.1
  · intro ha
    rcases ha with rfl | rfl <;> decide

theorem literature_flexible_presentation : Statements.LiteratureFlexiblePresentation := by
  classical
  obtain ⟨hbij, hone, hsign, hmul, hstar⟩ := literature_octonion_presentation
  have hnegative (a : LiteratureOctonionLoop) :
      literatureOctonionMap (literatureOctonionProduct literatureOctonionSign a) =
        signedNegative 3 (literatureOctonionMap a) := by
    rw [hmul, hsign, (signed_sign_products 3 true (literatureOctonionMap a)).1]
    rcases literatureOctonionMap a with ⟨s, p⟩
    cases s <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · let e : (Bool × SignedIndex 3) ≃ SignedIndex 4 := {
      toFun := signedDoublingMap 3
      invFun := signedDoublingInverse 3
      left_inv := (signed_doubling_inverse 3).1
      right_inv := (signed_doubling_inverse 3).2 }
    have hp : Function.Bijective (fun a : LiteratureFlexibleLoop => (a.1, literatureOctonionMap a.2)) := by
      constructor
      · rintro ⟨s, a⟩ ⟨t, b⟩ h
        have hside := congrArg Prod.fst h
        have hab := hbij.injective (congrArg Prod.snd h)
        exact Prod.ext hside hab
      · rintro ⟨s, a⟩
        obtain ⟨b, rfl⟩ := hbij.surjective a
        exact ⟨(s, b), rfl⟩
    exact e.bijective.comp hp
  · rw [literatureFlexibleMap, hone]
    apply Prod.ext
    · rfl
    · funext i
      exact Fin.cases rfl (fun _ => rfl) i
  · rintro ⟨s, a⟩ ⟨t, b⟩
    rw [literatureFlexibleMap, literatureFlexibleMap, literatureFlexibleMap,
      ← signed_doubling_multiplication 3]
    cases s <;> cases t <;>
      simp only [literatureFlexibleProduct, literatureDoublingProduct]
    all_goals try rw [hnegative]
    all_goals simp only [hmul, hstar]

variable {R : Type u} [CommRing R]

theorem literature_flexible_algebra_equivalence : Statements.LiteratureFlexibleAlgebraEquivalence (R := R) := by
  classical
  obtain ⟨hbij, _, hmul⟩ := literature_flexible_presentation
  let B : LiteratureFlexibleLoop ≃ SignedIndex 4 := Equiv.ofBijective literatureFlexibleMap hbij
  let E : (LiteratureFlexibleLoop → R) ≃ₗ[R] LoopCoordinates R 4 :=
    LinearEquiv.funCongrLeft R R B.symm
  have hE (x : LiteratureFlexibleLoop → R) (a : LiteratureFlexibleLoop) : E x (B a) = x a := by
    change x (B.symm (B a)) = x a
    rw [B.symm_apply_apply]
  refine ⟨E, hE, ?_⟩
  intro x y
  funext k
  obtain ⟨a, rfl⟩ := B.surjective k
  rw [hE]
  unfold literatureFlexibleAlgebraProduct loopProduct
  apply Fintype.sum_equiv B
  intro b
  apply Fintype.sum_equiv B
  intro c
  have hbc : signedMultiply 4 (B b) (B c) = B (literatureFlexibleProduct b c) := (hmul b c).symm
  rw [hbc]
  simp only [B.injective.eq_iff, hE]

theorem debarros_juriaans_proposition66i : Statements.DeBarrosJuriaansProposition66i (R := R) := by
  intro half hhalf
  obtain ⟨B, _, hB⟩ := literature_flexible_algebra_equivalence (R := R)
  obtain ⟨E, _, _, hE⟩ := loop_diagonalized_equivalence half hhalf 4
  refine ⟨B.trans E, ?_⟩
  intro x y
  change E (B (literatureFlexibleAlgebraProduct x y)) = _
  rw [hB, hE]
  rfl

theorem debarros_juriaans_proposition66i_field (K : Type u) [Field K] :
    Statements.DeBarrosJuriaansProposition66iField K := by
  intro htwo
  exact debarros_juriaans_proposition66i (R := K) (2 : K)⁻¹ (inv_mul_cancel₀ htwo)

end MachineProofs.LoopAlgebras.Proofs

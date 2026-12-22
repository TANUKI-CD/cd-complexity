module

public import specs.LoopAlgebras.Basic
public import proofs.«2609.11588».Basic
public import proofs.LoopAlgebras.Convolution

/-! Verification that the signed-XOR loop is precisely the signed
standard basis in the integer Cayley–Dickson algebra. Statements are
in `specs/LoopAlgebras/Basic.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

open CayleyDickson
open CayleyDickson.Proofs

theorem xor_commutative : Statements.XorCommutative := by
  intro n p q
  funext i
  exact Bool.xor_comm (p i) (q i)

theorem conjugation_sign_cons : Statements.ConjugationSignCons := by
  intro n b p
  cases b <;> simp [conjugationSign, Fin.forall_fin_succ]

theorem integer_basis_false : Statements.IntegerBasisFalse := by
  intro n p
  funext i
  cases i using Fin.consCases with
  | cons b i => cases b <;> simp [integerBasis, pair, Fin.cons_inj]

theorem integer_basis_true : Statements.IntegerBasisTrue := by
  intro n p
  funext i
  cases i using Fin.consCases with
  | cons b i => cases b <;> simp [integerBasis, pair, Fin.cons_inj]

theorem conjugate_integer_basis : Statements.ConjugateIntegerBasis := by
  intro n
  induction n with
  | zero => intro p; simp [conjugate, conjugationSign]
  | succ n ih =>
    intro p
    cases p using Fin.consCases with
    | cons b p =>
      cases b <;> cases hc : conjugationSign p <;> apply halves_ext n <;>
        simp [integer_basis_false, integer_basis_true, conjugate, conjugation_sign_cons, ih, hc]

set_option linter.unusedSimpArgs false in
theorem unsigned_basis_rule : Statements.UnsignedBasisRule := by
  intro n
  induction n with
  | zero =>
    intro p q
    funext i
    have hp : i = p := Subsingleton.elim _ _
    have hq : i = q := Subsingleton.elim _ _
    have hx : i = xorIndex p q := Subsingleton.elim _ _
    change (if i = p then (1 : ℤ) else 0) * (if i = q then 1 else 0) =
      (if i = xorIndex p q then 1 else 0)
    rw [ite_eq_left hp, ite_eq_left hq, ite_eq_left hx, mul_one]
  | succ n ih =>
    intro p q
    cases p using Fin.consCases with
    | cons a p =>
      cases q using Fin.consCases with
      | cons b q =>
        cases a <;> cases b
        · cases hσ : twist n p q <;> apply halves_ext n <;>
            simp [integer_basis_false, integer_basis_true, multiply, twist, xor_cons, ih, hσ]
        · cases hσ : twist n q p <;> apply halves_ext n <;>
            simp [integer_basis_false, integer_basis_true, multiply, twist, xor_cons, ih, hσ,
              xor_commutative n q p]
        · cases hc : conjugationSign q <;> cases hσ : twist n p q <;>
            apply halves_ext n <;>
            simp [integer_basis_false, integer_basis_true, multiply, twist, xor_cons, ih, hσ,
              conjugate_integer_basis, hc]
        · cases hc : conjugationSign q <;> cases hσ : twist n q p <;>
            apply halves_ext n <;>
            simp [integer_basis_false, integer_basis_true, multiply, twist, xor_cons, ih, hσ,
              conjugate_integer_basis, hc, xor_commutative n q p]

theorem signed_basis_rule : Statements.SignedBasisRule := by
  intro n a b
  rcases a with ⟨s, p⟩
  rcases b with ⟨t, q⟩
  cases s <;> cases t <;> cases hσ : twist n p q <;>
    simp [integerSignedBasis, signedMultiply, unsigned_basis_rule, hσ]

end MachineProofs.LoopAlgebras.Proofs

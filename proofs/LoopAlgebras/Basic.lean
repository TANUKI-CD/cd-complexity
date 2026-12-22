module

public import specs.LoopAlgebras.Basic
public import proofs.«2609.11588».Basic

/-! Proofs of the propositions stated in `specs/LoopAlgebras/Basic.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem signed_basis_injective : Statements.SignedBasisInjective := by
  intro n a b h
  rcases a with ⟨s, p⟩
  rcases b with ⟨t, q⟩
  have hpq : p = q := by
    by_contra hne
    have he := congrFun h p
    cases s <;> cases t <;> simp [integerSignedBasis, integerBasis, hne] at he
  subst q
  have he := congrFun h p
  cases s <;> cases t
  all_goals first | rfl | (simp [integerSignedBasis, integerBasis] at he)

theorem decomposition_inverse (half : R) : Statements.DecompositionInverse half := by
  intro hh n
  constructor
  · intro x
    funext a
    rcases a with ⟨s, p⟩
    cases s
    · change half * ((x (false, p) + x (true, p)) +
        (x (false, p) - x (true, p))) = x (false, p)
      linear_combination x (false, p) * hh
    · change half * ((x (false, p) + x (true, p)) -
        (x (false, p) - x (true, p))) = x (true, p)
      linear_combination x (true, p) * hh
  · intro c d
    constructor <;> funext p
    · change half * (c p + d p) + half * (c p - d p) = c p
      linear_combination c p * hh
    · change half * (c p + d p) - half * (c p - d p) = d p
      linear_combination d p * hh

theorem decomposition_linear : Statements.DecompositionLinear (R := R) := by
  intro n
  constructor
  · intro x y
    constructor <;> funext p <;>
      simp only [quotientCoordinates, evaluationCoordinates, Pi.add_apply] <;> ring
  · intro r x
    constructor <;> funext p <;>
      simp only [quotientCoordinates, evaluationCoordinates, Pi.smul_apply, smul_eq_mul] <;> ring

end MachineProofs.LoopAlgebras.Proofs

import CDComplexity.Coordinates
import proofs.«2609.11588».StandardBasisGeometry

/-!
# The Walsh restriction (Section 3)

The last two bits distinguish the two input basis vectors and their
product. The other digits contribute independently to the sign.
All the identities here hold even when two is not invertible.
-/

set_option autoImplicit false
namespace CDComplexity

open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.LoopAlgebras.Proofs MachineProofs.CayleyDickson.Proofs
open OpenTanuki

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Append a two-bit tag at the least significant end. -/
def tag : {n : ℕ} → Index n → Index 2 → Index (n + 2)
  | 0, _, t => t
  | _+1, p, t => Fin.cons (p 0) (tag (Fin.tail p) t)

@[simp] theorem tag_cons (a : Bool) (p : Index n) (t : Index 2) :
    tag (Fin.cons a p) t = Fin.cons a (tag p t) := by
  simp [tag]

theorem number_tag (p : Index n) (t : Index 2) :
    number (tag p t) = 4 * number p + number t := by
  induction n with
  | zero => simp [tag, number]
  | succ n ih =>
    conv_rhs => lhs; rhs; rw [number]
    rw [tag, number_cons, ih, pow_add]
    split <;> ring

theorem xor_tag (p q : Index n) (s t : Index 2) :
    xorIndex (tag p s) (tag q t) = tag (xorIndex p q) (xorIndex s t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tag, tag, tag, xor_cons, ih]
    rfl

noncomputable def tagEquiv (n : ℕ) : Index n × Index 2 ≃ Index (n + 2) :=
  Equiv.ofBijective (fun z => tag z.1 z.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      constructor
      · rintro ⟨x,s⟩ ⟨y,t⟩ h
        have e : number (tag x s) = number (tag y t) := congrArg number h
        rw [number_tag, number_tag] at e
        have hs := number_lt s
        have ht := number_lt t
        exact Prod.ext (number_injective _ (by dsimp; omega)) (number_injective _ (by dsimp; omega))
      · simp [Index, pow_add]))

@[simp] theorem untag_tag (p : Index n) (s : Index 2) :
    (tagEquiv n).symm (tag p s) = (p,s) :=
  (tagEquiv n).symm_apply_apply (p,s)

abbrev t0 : Index 2 := ![false, false]
abbrev t1 : Index 2 := ![false, true]
abbrev t2 : Index 2 := ![true, false]
abbrev t3 : Index 2 := ![true, true]

theorem tag_numbers : number t0 = 0 ∧ number t1 = 1 ∧ number t2 = 2 ∧ number t3 = 3 := by
  decide

private theorem restricted_step (a b : Bool) (p q : Index n) :
    twist (n+3) (tag (Fin.cons a p) t1) (tag (Fin.cons b q) t2) =
      Bool.xor (a || b) (twist (n+2) (tag p t1) (tag q t2)) := by
  have hp : tag p t1 ≠ indexZero (n+2) := by
    intro h
    unfold indexZero at h
    have hh := congrArg number h
    rw [number_tag, tag_numbers.2.1, number_emptyDigits] at hh
    omega
  have hq : tag q t2 ≠ indexZero (n+2) := by
    intro h
    unfold indexZero at h
    have hh := congrArg number h
    rw [number_tag, tag_numbers.2.2.1, number_emptyDigits] at hh
    omega
  have hne : tag p t1 ≠ tag q t2 := by
    intro h
    have hh := congrArg number h
    rw [number_tag, number_tag, tag_numbers.2.1, tag_numbers.2.2.1] at hh
    omega
  have hop := standard_basis_opposite_signs _ _ _ hp hq hne
  have hc := nonunit_conjugation_sign _ _ hq
  rw [tag_cons, tag_cons, twist]
  cases a <;> cases b <;> simp [hc, hop]

/-- The diagonal character is the parity sign of the Hamming weight. -/
abbrev paritySign (R : Type*) [CommRing R] (p : Index n) : R := hadamardEntry p p

/-- Lemma 3.1. The sign of the product with low digits 01 and 10 is
the parity sign of the XOR times the Walsh character. -/
theorem restricted_sign (p q : Index n) :
    signCoefficient R (twist (n+2) (tag p t1) (tag q t2)) =
      paritySign R (xorIndex p q) * hadamardEntry p q := by
  induction n with
  | zero =>
    change signCoefficient R false = _
    simp [signCoefficient, paritySign, hadamardEntry]
  | succ n ih =>
    obtain ⟨a,p,rfl⟩ : ∃ a p', p = Fin.cons a p' := ⟨_,_,(Fin.cons_self_tail p).symm⟩
    obtain ⟨b,q,rfl⟩ : ∃ b q', q = Fin.cons b q' := ⟨_,_,(Fin.cons_self_tail q).symm⟩
    rw [restricted_step, xor_cons]
    have e := ih p q
    unfold paritySign hadamardEntry at e ⊢
    cases a <;> cases b <;> cases hs : twist (n+2) (tag p t1) (tag q t2) <;>
      simp [signCoefficient, hs, Fin.prod_univ_succ] at e ⊢ <;>
      first | exact e | (rw [← e]; ring)

theorem restricted_basis (p q : Index n) :
    product (n+2) (coefficientBasis R _ (tag p t1)) (coefficientBasis R _ (tag q t2)) =
      (paritySign R (xorIndex p q) * hadamardEntry p q) •
        coefficientBasis R _ (tag (xorIndex p q) t3) := by
  rw [product, coefficient_basis_product, restricted_sign, xor_tag,
    show xorIndex t1 t2 = t3 by decide]

theorem parity_sq (p : Index n) : paritySign R p * paritySign R p = 1 := by
  unfold paritySign hadamardEntry
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by split <;> simp

theorem character_shift (p r : Index n) :
    hadamardEntry (R := R) p (xorIndex p r) * paritySign R p = hadamardEntry r p := by
  unfold paritySign hadamardEntry
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [xorIndex]
  rcases Bool.eq_false_or_eq_true (p i) with hp|hp <;>
    rcases Bool.eq_false_or_eq_true (r i) with hr|hr <;> simp [hp, hr]

/-- Put the signed inputs on indices 4p+1 and zero on the other indices. -/
noncomputable def walshInput (x : Coordinates R n) : Coordinates R (n+2) :=
  fun w => if ((tagEquiv n).symm w).2 = t1 then
    paritySign R ((tagEquiv n).symm w).1 * x ((tagEquiv n).symm w).1 else 0

/-- Proposition 3.2 with the fixed right operand equal to the all-ones vector. -/
theorem walsh_restriction (x : Coordinates R n) (r : Index n) :
    product (n+2) (walshInput x) (fun _ => 1) (tag r t3) =
      paritySign R r * hadamard n x r := by
  rw [product, standard_product_convolution, twistedProduct, hadamard_matrix_entries,
    ← (tagEquiv n).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_eq_single t1]
  · change (∑ q, if xorIndex (tag p t1) q = tag r t3 then
      walshInput x (tag p t1) * 1 * signCoefficient R (twist (n+2) (tag p t1) q) else 0) = _
    have h : xorIndex p (xorIndex p r) = r := (xor_solve _ _ _ _).mpr rfl
    simp [xor_solve,
      walshInput, untag_tag, xor_tag, show xorIndex t1 t3 = t2 by decide,
      restricted_sign, h]
    rw [← character_shift p r]
    ring
  · intro s hs
    have hz : walshInput x (tagEquiv n (p, s)) = 0 := by
      simp [walshInput, hs]
    simp [hz]

end CDComplexity

module

public import specs.«2609.11588».Recursion
public import proofs.«2609.11588».Imaginary

/-! Proofs of the propositions in `specs/2609.11588/Recursion.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem imaginary_pair : Statements.ImaginaryPair (R := R) := by
  intro n u b
  constructor
  · intro h
    have hl := congrArg left h
    simpa [conjugate] using hl
  · intro h
    apply halves_ext n <;> simp [conjugate, h]

theorem imaginary_left : Statements.ImaginaryLeft (R := R) := by
  intro n x hx
  have hl := congrArg left hx
  simpa [conjugate] using hl

theorem imaginary_zero_dim (half : R) : Statements.ImaginaryZeroDim half := by
  intro hh x hx
  have hr := (imaginary_iff half hh 0 x).mp hx
  funext i
  simpa [realPart, Subsingleton.elim i (fun _ : Fin 0 => false)] using hr

theorem alternating_zero (μ : ℕ → R) (half : R) : Statements.AlternatingZero μ half := by
  intro x y
  funext i
  simp only [alternating, multiply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
  ring

theorem alternating_one (μ : ℕ → R) (half : R) : Statements.AlternatingOne μ half := by
  intro hh x y hx hy
  have hlx := imaginary_zero_dim half hh (left x) (imaginary_left 0 x hx)
  have hly := imaginary_zero_dim half hh (left y) (imaginary_left 0 y hy)
  apply halves_ext 0 <;>
    simp only [alternating, sub_eq_add_neg, left_smul, right_smul, left_add, right_add,
      left_neg, right_neg, left_zero, right_zero, multiply, left_pair, right_pair, hlx, hly,
      zero_add, conjugate_zero]
  all_goals
    funext i
    simp [conjugate, Pi.smul_apply, smul_eq_mul]
  all_goals ring

theorem alternating_pair_expanded (μ : ℕ → R) (half : R) : Statements.AlternatingPairExpanded μ half := by
  intro hh n u v b d hu hv
  apply halves_ext n
  · simp only [alternating, multiply, sub_eq_add_neg, left_smul, left_add, left_neg, left_pair, right_pair]
    module
  · simp only [alternating, multiply, sub_eq_add_neg, right_smul, right_add, right_neg,
      right_pair, left_pair, hu, hv, multiply_neg]
    calc
      _ = (half * 2) • (multiply μ n d u - multiply μ n b v) := by module
      _ = _ := by rw [hh, one_smul, sub_eq_add_neg]

set_option linter.unusedSimpArgs false in
theorem doubled_alternating (μ : ℕ → R) (half : R) : Statements.DoubledAlternating μ half := by
  intro hh n u v s t γ δ hu hv hs ht
  have hcancel (r : R) : half * r * 2 = r := by
    calc
      _ = (half * 2) * r := by ring
      _ = r := by rw [hh, one_mul]
  have hcancel' (r r' : R) : half * r * r' * 2 = r * r' := by
    calc
      _ = (half * 2) * (r * r') := by ring
      _ = r * r' := by rw [hh, one_mul]
  change half •
    (multiply μ (n + 1) (pair u (scalar n γ + s)) (pair v (scalar n δ + t)) -
      multiply μ (n + 1) (pair v (scalar n δ + t)) (pair u (scalar n γ + s))) = _
  apply halves_ext n
  all_goals
    simp only [sub_eq_add_neg, left_smul, right_smul, left_add, right_add,
      left_neg, right_neg, left_pair, right_pair, multiply, conjugate,
      conjugate_add, conjugate_scalar, hu, hv, hs, ht,
      add_multiply, multiply_add, neg_multiply, multiply_neg,
      scalar_multiply_scalar, (scalar_multiplication μ n).1,
      (scalar_multiplication μ n).2, diagonal, mixed,
      imaginary_product μ half hh n u v hu hv,
      imaginary_product μ half hh n v u hv hu,
      imaginary_product μ half hh n t s ht hs,
      imaginary_product μ half hh n s t hs ht,
      imaginary_product μ half hh n t u ht hu,
      imaginary_product μ half hh n u t hu ht,
      imaginary_product μ half hh n s v hs hv,
      imaginary_product μ half hh n v s hv hs,
      scalar_add, scalar_neg, scalar_smul,
      (alternating_alternating μ half n).2 u v,
      (alternating_alternating μ half n).2 s t,
      (alternating_alternating μ half n).2 u t,
      (alternating_alternating μ half n).2 s v, pairing_symmetric μ n v u,
      pairing_symmetric μ n t s, mul_comm δ γ]
    simp only [scalar_as_smul]
    module_nf
    simp [hcancel, hcancel', hh]

theorem two_call_expansion (μ : ℕ → R) (half : R) : Statements.TwoCallExpansion μ half := by
  intro n ρ u v s t hρ
  rcases alternating_bilinear μ half n with ⟨ha, hb, hc, hd⟩
  dsimp only [twoCalls, diagonal, mixed]
  rw [← hρ]
  constructor <;> simp only [ha, hb, hc, hd] <;> module

theorem two_call_formula (μ : ℕ → R) (half : R) : Statements.TwoCallFormula μ half := by
  intro hh n ρ ρinv u v s t γ δ hρ hinv hu hv hs ht
  dsimp only
  rcases two_call_expansion μ half n ρ u v s t hρ with ⟨hp, hm⟩
  have hd : half • ((twoCalls μ half ρ n u v s t).1 +
      (twoCalls μ half ρ n u v s t).2) = diagonal μ half n u v s t := by
    rw [hp, hm]
    calc
      _ = (half * 2) • diagonal μ half n u v s t := by module
      _ = _ := by rw [hh, one_smul]
  have hmix : (half * ρinv) • ((twoCalls μ half ρ n u v s t).1 -
      (twoCalls μ half ρ n u v s t).2) = mixed μ half n u v s t := by
    rw [hp, hm]
    calc
      _ = ((half * 2) * (ρ * ρinv)) • mixed μ half n u v s t := by module
      _ = _ := by rw [hh, hinv, one_mul, one_smul]
  rw [hd, hmix]
  exact doubled_alternating μ half hh n u v s t γ δ hu hv hs ht

end MachineProofs.CayleyDickson.Proofs

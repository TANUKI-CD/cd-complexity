module

public import specs.«2609.11588».Algorithm
public import proofs.«2609.11588».Recursion

/-! Correctness proofs for the algorithm specified in
`specs/2609.11588/Algorithm.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem base_two_correct (μ : ℕ → R) (half : R) : Statements.BaseTwoCorrect μ half := by
  intro hh x y hx hy
  have hu := imaginary_left 1 x hx
  have hv := imaginary_left 1 y hy
  have hs := imaginary_part_is_imaginary 1 (right x)
  have ht := imaginary_part_is_imaginary 1 (right y)
  have h := doubled_alternating μ half hh 1
    (left x) (left y) (imaginaryPart (right x)) (imaginaryPart (right y))
    (realPart (right x)) (realPart (right y)) hu hv hs ht
  rw [← scalar_imaginary_split 1 (right x), ← scalar_imaginary_split 1 (right y),
    pair_halves, pair_halves] at h
  simpa [nonrecursive, diagonal, mixed, alternating_one μ half hh _ _ hu hv,
    alternating_one μ half hh _ _ hs ht, alternating_one μ half hh _ _ hu ht,
    alternating_one μ half hh _ _ hs hv] using h.symm

theorem recombine_correct (μ : ℕ → R) (half : R) : Statements.RecombineCorrect μ half := by
  intro hh n ρ ρinv x y hρ hinv hx hy
  dsimp only
  have h := two_call_formula μ half hh n ρ ρinv
    (left x) (left y) (imaginaryPart (right x)) (imaginaryPart (right y))
    (realPart (right x)) (realPart (right y)) hρ hinv
    (imaginary_left n x hx) (imaginary_left n y hy)
    (imaginary_part_is_imaginary n (right x)) (imaginary_part_is_imaginary n (right y))
  dsimp only at h
  rw [← scalar_imaginary_split n (right x), ← scalar_imaginary_split n (right y),
    pair_halves, pair_halves] at h
  rw [h]
  apply halves_ext n <;> simp [recombine, nonrecursive] <;> abel

theorem recursive_alternating_correct (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → R) :
    Statements.RecursiveAlternatingCorrect μ half ρ ρinv := by
  intro hp n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hx hy
    cases n with
    | zero => exact (alternating_zero μ half x y).symm
    | succ n =>
      cases n with
      | zero => exact (alternating_one μ half hp.1 x y hx hy).symm
      | succ n =>
        cases n with
        | zero => exact base_two_correct μ half hp.1 x y hx hy
        | succ n =>
          rw [recursiveAlternating]
          have hu := imaginary_left (n + 2) x hx
          have hv := imaginary_left (n + 2) y hy
          have hs := imaginary_part_is_imaginary (n + 2) (right x)
          have ht := imaginary_part_is_imaginary (n + 2) (right y)
          rw [ih (n + 2) (by omega) _ _
            (imaginary_add (n + 2) _ _ hu (imaginary_smul (n + 2) _ _ hs))
            (imaginary_add (n + 2) _ _ hv (imaginary_smul (n + 2) _ _ ht))]
          rw [ih (n + 2) (by omega) _ _
            (imaginary_add (n + 2) _ _ hu (imaginary_smul (n + 2) _ _ hs))
            (imaginary_add (n + 2) _ _ hv (imaginary_smul (n + 2) _ _ ht))]
          exact recombine_correct μ half hp.1 (n + 2) (ρ (n + 3)) (ρinv (n + 3)) x y
            (hp.2 (n + 3) (by omega)).1 (hp.2 (n + 3) (by omega)).2 hx hy

theorem recursive_multiply_correct (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → R) :
    Statements.RecursiveMultiplyCorrect μ half ρ ρinv := by
  intro hp n x y
  rw [recursiveMultiply, recursive_alternating_correct μ half ρ ρinv hp n _ _
    (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y)]
  have h := scalar_imaginary_product μ half hp.1 n (realPart x) (realPart y)
    (imaginaryPart x) (imaginaryPart y)
    (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y)
  rw [← scalar_imaginary_split n x, ← scalar_imaginary_split n y] at h
  exact h.symm

end MachineProofs.CayleyDickson.Proofs

module

public import specs.«2609.11588».Basic

/-!
# Scalar elements associate in every position

Source: `sources/2609.11588/main.tex`, Section 2, the assertion
that scalar elements are central in every `A_n`, used when
moving coefficient factors in the recursive identities. The
already specified scalar-multiplication identity gives their
commutation with all elements. These statements additionally
record all three associating identities explicitly, since the
ambient Cayley–Dickson multiplication is not assumed associative.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

universe u
variable {R : Type u} [CommRing R]

/-- A scalar in the left nucleus: `(r x)y=r(xy)`. -/
abbrev ScalarLeftNucleus : Prop := ∀ (μ : ℕ → R) (n : ℕ) (r : R) (x y : Coordinates R n),
  multiply μ n (multiply μ n (scalar n r) x) y = multiply μ n (scalar n r) (multiply μ n x y)

/-- A scalar in the middle nucleus: `(x r)y=x(r y)`. -/
abbrev ScalarMiddleNucleus : Prop := ∀ (μ : ℕ → R) (n : ℕ) (r : R) (x y : Coordinates R n),
  multiply μ n (multiply μ n x (scalar n r)) y = multiply μ n x (multiply μ n (scalar n r) y)

/-- A scalar in the right nucleus: `(xy)r=x(y r)`. -/
abbrev ScalarRightNucleus : Prop := ∀ (μ : ℕ → R) (n : ℕ) (r : R) (x y : Coordinates R n),
  multiply μ n (multiply μ n x y) (scalar n r) = multiply μ n x (multiply μ n y (scalar n r))

end MachineProofs.CayleyDickson.Statements

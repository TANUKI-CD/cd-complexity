module

public import specs.LoopAlgebras.Decomposition
public import specs.LoopAlgebras.Coefficients
public import Mathlib.Data.Rat.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Mathematical facts stated in the implementation section

Source: `sources/2609.11588/main.tex`, Section `sec:implementation`.
The section reports software and measurements, which are outside these
statements, but it also states three exact facts. Over a finite field
`F_q` of odd characteristic, the coefficient algebra
`S=F_q[ι]/(ι²+1)` of the finite-field schedule satisfies the
hypotheses of Section `sec:recursion` and is a field exactly when
`q ≡ 3 (mod 4)`. Over `ℂ`, the counts `(36n-81)2^(n-2)+18` of the
kernel and `3N-2` of the reconstruction give `83,722` real
multiplications at `N=1024`, against `4,194,304` for direct
multiplication, a ratio of about `50.1`. Finally, `A_n` has zero
divisors for `n ≥ 4`, among them `(e₁+e₁₀)(e₄-e₁₅)=0` at `N=512`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u

/-- The index of the standard basis vector `e_p` of `A_n` in the
recursively concatenated basis: the digit of `p` of weight `2^(n-1-i)`
is bit `i` of the index, so `e_0,…,e_(N/2-1)` form the first half. -/
def standardIndex (n p : ℕ) : LoopAlgebras.Index n := fun i => Nat.testBit p (n - 1 - i)

namespace Statements

/-- Subsection `subsec:bench-finite`'s coefficient algebra
`S=F_q[ι]/(ι²+1)`, with `ι` the residue class of `t`, satisfies the
hypotheses of Section `sec:recursion` for the standard parameters
`μ_k=-1` with `ρ_k=ι`: it is a finite `F_q`-module, it has an
`F_q`-linear map `π` with `π(1)=1`, `ι²=-1`, and `2` is a unit. It is a
field exactly when `q ≡ 3 (mod 4)`, and it has `q²` elements. -/
abbrev FiniteFieldCoefficientAlgebra (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 →
    Module.Finite F (LoopAlgebras.LoopCoefficientQuotient F) ∧
    (∃ π : LoopAlgebras.LoopCoefficientQuotient F →ₗ[F] F, π 1 = 1) ∧
    LoopAlgebras.loopCoefficientQuotientRoot (R := F) * LoopAlgebras.loopCoefficientQuotientRoot =
      algebraMap F (LoopAlgebras.LoopCoefficientQuotient F) (-1) ∧
    IsUnit (2 : F) ∧
    (IsField (LoopAlgebras.LoopCoefficientQuotient F) ↔ Nat.card F % 4 = 3) ∧
    Nat.card (LoopAlgebras.LoopCoefficientQuotient F) = Nat.card F ^ 2

/-- Subsection `subsec:bench-complex`: at `n=10`, the kernel count
`(36n-81)2^(n-2)+18` and four real products for each of the `3N-2`
complex products of the reconstruction give `83,722`; the `N²` complex
products of direct evaluation give `4,194,304`; their ratio lies
strictly between `50.05` and `50.15`, so it is `50.1` to one decimal. -/
abbrev ComplexScheduleProductCounts : Prop :=
  (36 * (10 : ℤ) - 81) * 2 ^ (10 - 2) + 18 + 4 * (3 * 2 ^ 10 - 2) = 83722 ∧
  4 * ((2 : ℤ) ^ 10) ^ 2 = 4194304 ∧
  (5005 / 100 : ℚ) < 4194304 / 83722 ∧ (4194304 / 83722 : ℚ) < 5015 / 100

/-- Subsection `subsec:stability`: `A_n` has zero divisors for
`n ≥ 4`, among them the pair `(e₁+e₁₀)(e₄-e₁₅)=0` used at `N=512`
(`n=9`). This holds in the standard tower over every commutative ring;
`e_p` is the standard basis vector with index `standardIndex n p`. -/
abbrev StandardZeroDivisorPair (R : Type u) [CommRing R] : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    multiply (fun _ => (-1 : R)) n
      (LoopAlgebras.coefficientBasis R n (standardIndex n 1) +
        LoopAlgebras.coefficientBasis R n (standardIndex n 10))
      (LoopAlgebras.coefficientBasis R n (standardIndex n 4) -
        LoopAlgebras.coefficientBasis R n (standardIndex n 15)) = 0

end Statements
end MachineProofs.CayleyDickson

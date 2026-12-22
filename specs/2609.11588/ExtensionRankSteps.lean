module

public import specs.«2609.11588».RankCoordinateMaps
public import specs.«2609.11588».Coefficients
public import specs.«2609.11588».TowerScaling
public import specs.«2609.11588».Algorithm

/-!
# Rank steps over a base ring and a coefficient extension

Source: `sources/2609.11588/main.tex`, the proofs of Corollary
`cor:field-real` and Theorem `thm:leaf-rank`. These proofs count the
input-dependent products of Algorithm `alg:multiplication` one call at
a time. A call to `AltC_k` over the coefficient algebra adds the
`6(2^(k-1)-1)` products of its nonrecursive map to those of its two
recursive calls. A call to `AltR_k` on base-ring inputs either makes
one call to `AltC_(k-1)` (the one-call root of `cor:one-call`) or, in
the branch `ρ_k ∈ R`, two calls to `AltR_(k-1)`. The statements below
are these steps for the bilinear complexity `R_R(·)` of Section 4.2,
written `HasBilinearRankAtMost`, together with the parameter
transport of Lemma `lem:transport` and the product formula of the
octonion base case of Theorem `thm:octonion-leaf`.

The coefficient extension is any commutative `F`-algebra `K`. The
one-call child input `u+ρs` is formed in `K` from a stored base-ring
operand, and its output is recovered by the two fixed maps `π₀,π₁`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {F : Type u} {K : Type v} [CommRing F] [CommRing K] [Algebra F K]

/-- The one-call child input of `cor:one-call`: from a stored
base-ring operand `X=(u,γ+s)` form `u+ρs` with coefficients in `K`.
It is `F`-linear in `X`. -/
def rankExtensionChild (layout : PackedTowerLayout) (n : ℕ) (ρ : K) :
    (NonunitIndex (n + 1) → F) →ₗ[F] (NonunitIndex n → K) :=
  LinearMap.pi (fun i =>
    (Algebra.linearMap F K).comp ((LinearMap.proj i).comp (rankUpperPart layout n)) +
      ρ • (Algebra.linearMap F K).comp ((LinearMap.proj i).comp (rankLowerPart layout n)))

/-- The one-call output of `cor:one-call`: the recursive result `Z`
contributes `π₀(Z)` to the first half and `-π₁(Z)` to the second half
of the parent, with `π₀,π₁` applied coefficientwise. -/
def rankExtensionOutput (n : ℕ) (π₀ π₁ : K →ₗ[F] F) :
    Coordinates K n →ₗ[F] Coordinates F (n + 1) :=
  LinearMap.pi (fun i => if i 0 then -(π₁.comp (LinearMap.proj (Fin.tail i)))
    else π₀.comp (LinearMap.proj (Fin.tail i)))

namespace Statements

/-- The one-call child input is the source's `u+ρs`, with the base-ring
coordinates of `u` and `s` included in `K`. -/
abbrev RankExtensionChildDecode : Prop := ∀ (layout : PackedTowerLayout) (n : ℕ) (ρ : K)
  (x : NonunitIndex (n + 1) → F), insertNonunit n (rankExtensionChild layout n ρ x) =
    mapCoefficients (algebraMap F K) n (left (insertNonunit (n + 1) x)) +
      ρ • mapCoefficients (algebraMap F K) n (imaginaryPart (right (insertNonunit (n + 1) x)))

/-- The one-call output map gives the two displayed halves
`(π₀(Z), -π₁(Z))` of the parent vector. -/
abbrev RankExtensionOutputDecode : Prop := ∀ (n : ℕ) (π₀ π₁ : K →ₗ[F] F) (z : Coordinates K n),
  rankExtensionOutput n π₀ π₁ z = pair (projectCoefficients π₀ n z) (-projectCoefficients π₁ n z)

/-- One two-call step over a commutative ring `R` with `half=2⁻¹`
(Theorem `thm:two-call`, and the branch `ρ_k ∈ R` of `AltR_k`). If the
alternating product at level `n` has an `r`-term bilinear
decomposition over `R`, then level `n+1` has one with
`6(2^n-1)+2r` terms: the nonrecursive map `B_(n+1)` and the two
transformed copies of the level-`n` decomposition. The root `ρ`
of `μ_(n+1)` and its inverse lie in `R`. -/
abbrev GeneralTwoCallRankStep (R : Type w) [CommRing R] : Prop :=
  ∀ (μ : ℕ → R) (half : R) (n : ℕ), half * 2 = 1 → 1 ≤ n →
  ∀ (ρ ρinv : R) (r : ℕ), ρ * ρ = μ (n + 1) → ρ * ρinv = 1 →
    HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex n → R =>
      alternating μ half n (insertNonunit n x) (insertNonunit n y)) r →
    HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex (n + 1) → R =>
      alternating μ half (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y))
      (6 * (2 ^ n - 1) + (r + r))

/-- One one-call step (Corollary `cor:one-call`). If the alternating
product over `K` at level `n`, regarded as an `F`-bilinear map of
coordinate arrays in `K`, has an `r`-term decomposition over `F`, then
the alternating product over `F` at level `n+1` has one with
`6(2^n-1)+r` terms. The hypotheses are those of `cor:one-call`:
`ρ²=μ_(n+1)` and the two recovery identities of `π₀,π₁`. -/
abbrev GeneralOneCallRankStep : Prop :=
  ∀ (μ : ℕ → F) (half : F) (n : ℕ), half * 2 = 1 → 1 ≤ n →
  ∀ (ρ : K) (π₀ π₁ : K →ₗ[F] F) (r : ℕ), ρ * ρ = algebraMap F K (μ (n + 1)) →
    (∀ a b : F, π₀ (algebraMap F K a + ρ * algebraMap F K b) = a) →
    (∀ a b : F, π₁ (algebraMap F K a + ρ * algebraMap F K b) = b) →
    HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex n → K =>
      alternating (fun k => algebraMap F K (μ k)) (algebraMap F K half) n
        (insertNonunit n x) (insertNonunit n y)) r →
    HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex (n + 1) → F =>
      alternating μ half (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y))
      (6 * (2 ^ n - 1) + r)

/-- The coordinate change `D_n` of Lemma `lem:transport` carries
bilinear decompositions of the alternating product with parameters
`ν` to decompositions with parameters `μ`, whenever `ν_k τ_k² = μ_k`
and `τ_k` is a unit for `1 ≤ k ≤ n`. The number of terms is unchanged,
over any ring `R` over which `K` is an algebra, because `D_n` and its
inverse are fixed `K`-linear, hence `R`-linear, maps. -/
abbrev GeneralAlternatingRankTransport (R : Type w) [CommRing R] [Algebra R K] : Prop :=
  ∀ (τ τinv μ ν : ℕ → K) (half : K) (n r : ℕ), half * 2 = 1 →
    (∀ k : ℕ, 1 ≤ k → k ≤ n → τ k * τinv k = 1) →
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ν k * (τ k * τ k) = μ k) →
    HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex n → K =>
      alternating ν half n (insertNonunit n x) (insertNonunit n y)) r →
    HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex n → K =>
      alternating μ half n (insertNonunit n x) (insertNonunit n y)) r

/-- Multiplication in a quadratic field extension `K=F(√ν)` has a
three-term bilinear decomposition over `F`: the identity
`(a₁+a₂√ν)(b₁+b₂√ν)=a₁b₁(1-√ν)+a₂b₂(ν-√ν)+(a₁+a₂)(b₁+b₂)√ν`
in the proof of Corollary `cor:field-real`, with `a₁,a₂,b₁,b₂` the
coordinates in the basis `{1,√ν}`. Here `θ` is `√ν`. -/
abbrev QuadraticExtensionProductRank (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Prop :=
  ∀ (ν : F) (θ : K), ¬IsSquare ν → θ * θ = algebraMap F K ν → Module.finrank F K = 2 →
    HasBilinearRankAtMost (R := F) (fun a b : K => a * b) 3

/-- The level-two base case of Algorithm `alg:multiplication`: the
alternating product at level two is the nonrecursive map `B_2`, which
uses `6` products over its coefficient ring. -/
abbrev LevelTwoAlternatingRank (R : Type w) [CommRing R] : Prop :=
  ∀ (μ : ℕ → R) (half : R), half * 2 = 1 →
    HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex 2 → R =>
      alternating μ half 2 (insertNonunit 2 x) (insertNonunit 2 y)) 6

/-- The recursive kernel `AltC_k` with the level-two base case,
counted in products in its own coefficient ring: `6` at level two and
`2M_(k-1)+6(2^(k-1)-1)` above, so at most `(3k-6)2^k+6` for `k ≥ 2`.
The data are the source coefficient hypotheses `KernelParameters`:
`half=2⁻¹`, and `ρ_k²=μ_k` with `ρ_k` invertible for `k ≥ 3`. -/
abbrev KernelLevelTwoRanks (R : Type w) [CommRing R] : Prop :=
  ∀ (μ ρ ρinv : ℕ → R) (half : R), KernelParameters μ half ρ ρinv →
  ∀ k : ℕ, 2 ≤ k → HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex k → R =>
    alternating μ half k (insertNonunit k x) (insertNonunit k y))
    (((3 * (k : ℤ) - 6) * 2 ^ k + 6).toNat)

/-- The same kernel with a specified base case at level three of
`r₃` products: `2M_(k-1)+6(2^(k-1)-1)` above level three gives at most
`(r₃+24k-78)2^(k-3)+6` for `k ≥ 3`. With `r₃=24` this is
`(12k-27)2^(k-2)+6`, the count used in the proof of Theorem
`thm:leaf-rank` before each product in `K` is expanded. -/
abbrev KernelLevelThreeRanks (R : Type w) [CommRing R] : Prop :=
  ∀ (μ ρ ρinv : ℕ → R) (half : R) (r₃ : ℕ), KernelParameters μ half ρ ρinv →
  HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex 3 → R =>
    alternating μ half 3 (insertNonunit 3 x) (insertNonunit 3 y)) r₃ →
  ∀ k : ℕ, 3 ≤ k → HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex k → R =>
    alternating μ half k (insertNonunit k x) (insertNonunit k y))
    ((((r₃ : ℤ) + 24 * (k : ℤ) - 78) * 2 ^ (k - 3) + 6).toNat)

/-- The octonion base case of Theorem `thm:octonion-leaf` uses `24`
products over its coefficient ring: six in each of the four cross
products `L_jX × L_jY`. This holds over every commutative ring
containing `ι` with `ι²=-1` and `half=2⁻¹`, for the level-three
alternating product with parameters `-1`. -/
abbrev OctonionLeafCoefficientRank (R : Type w) [CommRing R] : Prop :=
  ∀ ι half : R, ι * ι = -1 → half * 2 = 1 →
    HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex 3 → R =>
      alternating (fun _ => (-1 : R)) half 3 (insertNonunit 3 x) (insertNonunit 3 y)) 24

/-- The paragraph after Corollary `cor:one-call`: a two-call step with
`ρ_n ∈ R` keeps operands with coefficients in `R`. For `X=(u,γ+s)` in
`V_n` over `R` and `ρ_n` the image of `r ∈ R`, the transformed operand
`u ± ρ_n s` is the image of the imaginary vector `u ± rs` over `R`. -/
abbrev BaseRingTransformedOperands (R : Type w) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] : Prop :=
  ∀ (n : ℕ) (r : R) (x : Coordinates R (n + 1)), IsImaginary x →
    IsImaginary (left x + r • imaginaryPart (right x)) ∧
    IsImaginary (left x - r • imaginaryPart (right x)) ∧
    mapCoefficients (algebraMap R S) n (left x) +
        algebraMap R S r • mapCoefficients (algebraMap R S) n (imaginaryPart (right x)) =
      mapCoefficients (algebraMap R S) n (left x + r • imaginaryPart (right x)) ∧
    mapCoefficients (algebraMap R S) n (left x) -
        algebraMap R S r • mapCoefficients (algebraMap R S) n (imaginaryPart (right x)) =
      mapCoefficients (algebraMap R S) n (left x - r • imaginaryPart (right x))

end Statements
end MachineProofs.CayleyDickson

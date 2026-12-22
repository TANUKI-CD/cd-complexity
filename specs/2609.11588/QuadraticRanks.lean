module

public import specs.«2609.11588».ExtensionRankSteps
public import specs.«2609.11588».Octonion
public import specs.«2609.11588».Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bilinear bounds over fields with a quadratic coefficient extension

Source: `sources/2609.11588/main.tex`, Corollary `cor:field-real`
(equations `eq:field-one-call-bound`, `eq:field-square-bound` and
`eq:real-input-products`, and the count `M_k` in its proof), and
Appendix `sec:real-schedule`: Theorem `thm:octonion-leaf`, Theorem
`thm:leaf-rank` with Remark `rem:leaf-rank`, and Lemma `lem:transport`.

Throughout, `F` is a field of characteristic other than `2`, the
doubling parameters `μ_k` are nonzero, and `K=F(√ν)` is a quadratic
extension: `θ` is a square root of a nonsquare `ν ∈ F` and `[K:F]=2`.
The source's `ρ_k` are square roots of `μ_k` in `K` for `k ≥ 3`. The
bilinear complexity `R_F(T_(A_n))` is `HasBilinearRankAtMost`, which
`MultiplicationTensorRankIff` identifies with the rank of the actual
multiplication tensor.

The one-call root is used at a level `k` exactly when `ρ_k ∉ F`, which
for `ρ_k² = μ_k` in the field `K` means that `μ_k` is a nonsquare in
`F`; otherwise the branch `ρ_k ∈ R` is used. These choices are made in
the proofs; every rank statement below holds for all nonzero parameters.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic
universe u v

/-- Proof of `cor:field-real`: with `β_S=3`, a call to `AltC_k` uses at
most `18(2^(k-1)-1)` products in `F` outside its recursive calls and
`M_2=18`, so `M_k ≤ (9k-18)2^k+18` for `k ≥ 2`. Here `M_k` bounds the
bilinear complexity over `F` of the alternating product over `K` at
level `k`, on coordinate arrays with entries in `K`. -/
abbrev QuadraticKernelProductRanks (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Prop :=
  ∀ (ν : F) (θ : K), ¬IsSquare ν → θ * θ = algebraMap F K ν → Module.finrank F K = 2 →
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  ∀ ρ : ℕ → K, (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k)) →
  ∀ k : ℕ, 2 ≤ k → HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex k → K =>
    alternating (fun j => algebraMap F K (μ j)) (1 / 2) k (insertNonunit k x) (insertNonunit k y))
    (((9 * (k : ℤ) - 18) * 2 ^ k + 18).toNat)

/-- Equation `eq:real-input-products`: `C_n ≤ (9n-21)2^(n-1)+12` for
`n ≥ 2`, where `C_n` counts the products in `F` of one call to `AltR_n`
on inputs with coefficients in `F`, each `AltR_k` with `k ≥ 3` using the
one-call root when `ρ_k ∉ F` and the branch `ρ_k ∈ R` when `ρ_k ∈ F`. -/
abbrev QuadraticRootRanks (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Prop :=
  ∀ (ν : F) (θ : K), ¬IsSquare ν → θ * θ = algebraMap F K ν → Module.finrank F K = 2 →
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  (∃ ρ : ℕ → K, ∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k)) →
  ∀ n : ℕ, 2 ≤ n → HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex n → F =>
    alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y))
    (((9 * (n : ℤ) - 21) * 2 ^ (n - 1) + 12).toNat)

/-- The case of `cor:field-real` in which every `μ_k` with `k ≥ 3` is a
square in `F`: the branch `ρ_k ∈ R` is taken at every level, and the
recurrence `C_n=2C_(n-1)+6(2^(n-1)-1)` with `C_2=6` gives
`C_n ≤ (3n-6)2^n+6` for `n ≥ 2`. -/
abbrev SquareParameterRootRanks (F : Type u) [Field F] : Prop :=
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → (∀ k : ℕ, 3 ≤ k → IsSquare (μ k)) →
  ∀ n : ℕ, 2 ≤ n → HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex n → F =>
    alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y))
    (((3 * (n : ℤ) - 6) * 2 ^ n + 6).toNat)

/-- The closed form `C_n=(3n-6)2^n+6` solves the recurrence
`C_n=2C_(n-1)+6(2^(n-1)-1)` with `C_2=6` stated in the proof of
`cor:field-real`. -/
abbrev SquareParameterRecurrence : Prop :=
  (3 * (2 : ℤ) - 6) * 2 ^ 2 + 6 = 6 ∧
  ∀ n : ℕ, 3 ≤ n → (3 * (n : ℤ) - 6) * 2 ^ n + 6 =
    2 * ((3 * ((n : ℤ) - 1) - 6) * 2 ^ (n - 1) + 6) + 6 * (2 ^ (n - 1) - 1)

/-- Equation `eq:field-square-bound` of Corollary `cor:field-real`: if
every `μ_k` with `k ≥ 3` is a square in `F`, no extension is required
and `R_F(T_(A_n)) ≤ (3n-3)2^n+4` for `n ≥ 2`. -/
abbrev SquareParameterRanks (F : Type u) [Field F] : Prop :=
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → (∀ k : ℕ, 3 ≤ k → IsSquare (μ k)) →
  ∀ n : ℕ, 2 ≤ n → HasBilinearRankAtMost (R := F) (multiply μ n)
    (((3 * (n : ℤ) - 3) * 2 ^ n + 4).toNat)

/-- The specialization of `eq:field-square-bound` to `F=ℝ`: it applies
when every `μ_k` with `k ≥ 3` is positive. -/
abbrev RealPositiveParameterRanks : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → (∀ k : ℕ, 3 ≤ k → 0 < μ k) →
  ∀ n : ℕ, 2 ≤ n → HasBilinearRankAtMost (R := ℝ) (multiply μ n)
    (((3 * (n : ℤ) - 3) * 2 ^ n + 4).toNat)

/-- The last assertion of `cor:field-real`: over `F_q` with `q` odd and
all `μ_k=-1`, the hypothesis of `eq:field-square-bound` holds exactly
when `q ≡ 1 (mod 4)`, and then the bound holds. -/
abbrev StandardFiniteFieldSquareRank (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 →
  ((∀ k : ℕ, 3 ≤ k → IsSquare ((fun _ : ℕ => (-1 : F)) k)) ↔ Nat.card F % 4 = 1) ∧
  (Nat.card F % 4 = 1 → ∀ n : ℕ, 2 ≤ n →
    HasBilinearRankAtMost (R := F) (multiply (fun _ => (-1 : F)) n)
      (((3 * (n : ℤ) - 3) * 2 ^ n + 4).toNat))

/-- Theorem `thm:octonion-leaf`, identity `eq:octonion-leaf`, over a
field `K` of characteristic other than `2` containing `ι` with `ι²=-1`:
for `X,Y` in the imaginary subspace `V_3(K)` of the level-three algebra
with `μ_1=μ_2=μ_3=-1`, the alternating product `X ×_3 Y` is
`-ι L₁ᵀ(L₁X×L₁Y) + (1/2)∑_(j=2..4) L_jᵀ(L_jX×L_jY)`. The right side is
`octonionLeaf`, with the maps `L_j` of `eq:leaf-maps` and their ordinary
transposes; `octonionRead` lists the seven coordinates
`(x₁,x₂,x₃,h,y₁,y₂,y₃)` of `X`. -/
abbrev OctonionLeafTheorem (K : Type v) [Field K] : Prop :=
  ringChar K ≠ 2 → ∀ ι : K, ι * ι = -1 → ∀ X Y : Coordinates K 3, IsImaginary X → IsImaginary Y →
    alternating (fun _ => (-1 : K)) (1 / 2) 3 X Y =
      octonionInsert (octonionLeaf ι (1 / 2) (octonionRead X) (octonionRead Y))

/-- Lemma `lem:transport`. For nonzero `τ_k ∈ K` with `τ_k²=-μ_k`,
`1 ≤ k ≤ 3`, the map `D_k(a,b)=(D_(k-1)a, τ_k D_(k-1)b)`, `D_0=id`
(`rescaleTower τ k`), is an isomorphism of `K`-algebras from
`A_k ⊗_F K` with the given parameters (coordinates in `K`, parameters
`μ_j` included in `K`; `ScalarExtension.lean` identifies this model
with the tensor product) onto the level-`k` algebra over `K` with
parameters `-1`. It preserves the unit, commutes with the involutions,
is diagonal in the standard coordinates as is its inverse, and maps
the imaginary subspace onto the imaginary subspace. -/
abbrev BaseCaseTransport (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] : Prop :=
  ∀ (μ : ℕ → F) (τ : ℕ → K), (∀ k : ℕ, 1 ≤ k → k ≤ 3 → τ k ≠ 0 ∧ τ k * τ k = -algebraMap F K (μ k)) →
  ∀ k : ℕ, k ≤ 3 → ∃ e : Coordinates K k ≃ₗ[K] Coordinates K k,
    (∀ x, e x = rescaleTower τ k x) ∧
    e (unitVector k) = unitVector k ∧
    (∀ x y, e (multiply (fun j => algebraMap F K (μ j)) k x y) =
      multiply (fun _ => (-1 : K)) k (e x) (e y)) ∧
    (∀ x, e (conjugate k x) = conjugate k (e x)) ∧
    (∃ c cinv : (Fin k → Bool) → K, (∀ x i, e x i = c i * x i) ∧ (∀ x i, e.symm x i = cinv i * x i)) ∧
    ∀ x, IsImaginary x ↔ IsImaginary (e x)

/-- Proof of `thm:leaf-rank`, the kernel: with the transported octonion
base case at level three (`M_3=72`) and `M_k ≤ 2M_(k-1)+18(2^(k-1)-1)`
above, `M_k ≤ (36k-81)2^(k-2)+18` for `k ≥ 3`, counted in products in
`F` for the alternating product over `K` on coordinate arrays in `K`. -/
abbrev QuadraticLeafKernelRanks (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Prop :=
  ∀ (ν : F) (θ : K), ¬IsSquare ν → θ * θ = algebraMap F K ν → Module.finrank F K = 2 →
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  ∀ (ι : K) (τ ρ : ℕ → K), ι * ι = -1 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → τ k * τ k = -algebraMap F K (μ k)) →
    (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k)) →
  ∀ k : ℕ, 3 ≤ k → HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex k → K =>
    alternating (fun j => algebraMap F K (μ j)) (1 / 2) k (insertNonunit k x) (insertNonunit k y))
    (((36 * (k : ℤ) - 81) * 2 ^ (k - 2) + 18).toNat)

/-- Proof of `thm:leaf-rank`, calls on inputs over `F`: `C_3 ≤ 36`
and `C_n ≤ U_n:=(36n-93)2^(n-3)+12` for `n ≥ 4`, with the one-call root
when `ρ_n ∉ F` and the branch `ρ_n ∈ R` when `ρ_n ∈ F`. -/
abbrev QuadraticLeafRootRanks (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Prop :=
  ∀ (ν : F) (θ : K), ¬IsSquare ν → θ * θ = algebraMap F K ν → Module.finrank F K = 2 →
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  ∀ (ι : K) (τ ρ : ℕ → K), ι * ι = -1 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → τ k * τ k = -algebraMap F K (μ k)) →
    (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k)) →
  HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex 3 → F =>
    alternating μ (1 / 2) 3 (insertNonunit 3 x) (insertNonunit 3 y)) 36 ∧
  ∀ n : ℕ, 4 ≤ n → HasBilinearRankAtMost (R := F) (fun x y : NonunitIndex n → F =>
    alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y))
    (((36 * (n : ℤ) - 93) * 2 ^ (n - 3) + 12).toNat)

/-- Theorem `thm:leaf-rank`, equation `eq:leaf-rank-bound`: for a field
`F` of characteristic other than `2`, nonzero `μ_k`, and a quadratic
extension `K=F(√ν)` containing `ι` with `ι²=-1`, square roots `τ_k` of
`-μ_k` for `k=1,2,3`, and square roots `ρ_k` of `μ_k` for `k ≥ 3`,
`R_F(T_(A_n)) ≤ (36n-69)2^(n-3)+10` for `n ≥ 4`. -/
abbrev LeafImprovedBilinearBound (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Prop :=
  ∀ (ν : F) (θ : K), ¬IsSquare ν → θ * θ = algebraMap F K ν → Module.finrank F K = 2 →
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  ∀ (ι : K) (τ ρ : ℕ → K), ι * ι = -1 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → τ k * τ k = -algebraMap F K (μ k)) →
    (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k)) →
  ∀ n : ℕ, 4 ≤ n → HasBilinearRankAtMost (R := F) (multiply μ n)
    (((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat)

/-- Last sentence of `thm:leaf-rank`, real case: for `F=ℝ` and any
nonzero real parameters, `K=ℂ=ℝ(√-1)` is a quadratic extension
containing `ι`, the `τ_k` and the `ρ_k`. -/
abbrev RealLeafHypotheses : Prop := ∀ μ : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  ∃ (ν : ℝ) (θ ι : ℂ) (τ ρ : ℕ → ℂ), ¬IsSquare ν ∧ θ * θ = algebraMap ℝ ℂ ν ∧
    Module.finrank ℝ ℂ = 2 ∧ ι * ι = -1 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → τ k * τ k = -algebraMap ℝ ℂ (μ k)) ∧
    (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap ℝ ℂ (μ k))

/-- Last sentence of `thm:leaf-rank`, finite-field case: for `F=F_q`
with `q` odd there is a quadratic extension `K` with `q²` elements
(`F_(q²)`) which, for any parameters, contains `ι`, the `τ_k` and the
`ρ_k`. -/
abbrev FiniteFieldLeafHypotheses (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 → ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Finite K),
    Nat.card K = Nat.card F ^ 2 ∧ Module.finrank F K = 2 ∧
    ∀ μ : ℕ → F, ∃ (ν : F) (θ ι : K) (τ ρ : ℕ → K), ¬IsSquare ν ∧ θ * θ = algebraMap F K ν ∧
      ι * ι = -1 ∧ (∀ k : ℕ, 1 ≤ k → k ≤ 3 → τ k * τ k = -algebraMap F K (μ k)) ∧
      (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k))

/-- `eq:leaf-rank-bound` over every finite field of odd characteristic
and every choice of nonzero parameters. The real case is
`ParameterizedMultiplicationRanks`. -/
abbrev FiniteFieldLeafImprovedRanks (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 → ∀ μ : ℕ → F, (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → ∀ n : ℕ, 4 ≤ n →
    HasBilinearRankAtMost (R := F) (multiply μ n) (((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat)

/-- Remark `rem:leaf-rank`, its arithmetic: `eq:leaf-rank-bound` is
`eq:field-one-call-bound` reduced by `9·2^(n-3)`; the level-two base
case gives `90` products in `F` at level three where the octonion leaf
gives `72`; the saving `18` on each of `2^(n-4)` level-three calls is
`9·2^(n-3)`; and `eq:field-one-call-bound` is `4,16,58` for `n=1,2,3`. -/
abbrev LeafRankRemark : Prop :=
  (∀ n : ℕ, 4 ≤ n → (36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10 + 9 * 2 ^ (n - 3) =
    (9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10) ∧
  (9 * (3 : ℤ) - 18) * 2 ^ 3 + 18 = 90 ∧ (36 * (3 : ℤ) - 81) * 2 ^ (3 - 2) + 18 = 72 ∧
  (∀ n : ℕ, 4 ≤ n → (18 : ℤ) * 2 ^ (n - 4) = 9 * 2 ^ (n - 3)) ∧
  (9 * (1 : ℤ) - 15) * 2 ^ (1 - 1) + 10 = 4 ∧ (9 * (2 : ℤ) - 15) * 2 ^ (2 - 1) + 10 = 16 ∧
  (9 * (3 : ℤ) - 15) * 2 ^ (3 - 1) + 10 = 58

end MachineProofs.CayleyDickson.Statements

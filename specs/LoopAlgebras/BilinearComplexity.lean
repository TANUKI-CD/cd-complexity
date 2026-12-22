module

public import specs.LoopAlgebras.Tensor
public import specs.LoopAlgebras.Main
public import specs.LoopAlgebras.Structure
public import specs.Arithmetic.BilinearOperations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.CharP.Defs

/-!
# Bilinear complexity, scalar summands and the loop-algebra ranks

Source: `sources/quasilinear-loop-algebras/main.tex`, Section 2.4
(`Bilinear complexity and scalar summands`), equation `eq:rank-tensor`,
Lemma `lem:scalar-summand`, Proposition `prop:loop-rank`, Corollary
`cor:loop-rank-bounds`, the arithmetic after it, and Proposition
`prop:central-rank`.

For a field `F`, the bilinear complexity `R_F` of a bilinear map is
the least number `r` of terms `α_i(b)β_i(b')w_i`, with `F`-linear forms
`α_i, β_i` and fixed vectors `w_i`, whose sum is the map. The
predicate `HasBilinearRankAtMost` of `specs/Arithmetic/Bilinear.lean`
expresses such a sum of at most `r` terms, and `bilinearComplexity` is
the least such `r`. `BilinearTensorRankIff` in that directory identifies
this with the tensor rank of the multiplication tensor.

The direct sum `F^k ⊕ B` carries componentwise operations. It is
represented by pairs in `(ι → F) × B` with the coordinatewise product
on the first component, for a finite index set `ι` of cardinality `k`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

open Arithmetic
universe u v w t

/-- Section 2.4: the bilinear complexity `R_F` of a bilinear map `f`,
the least integer `r` for which `f(b,b') = Σ_(i≤r) α_i(b) β_i(b') w_i`
with `F`-linear forms `α_i, β_i`. -/
noncomputable def bilinearComplexity (F : Type u) [CommRing F] {U : Type v} {V : Type w}
    {W : Type t} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module F U] [Module F V] [Module F W] (f : U → V → W) : ℕ :=
  sInf {r : ℕ | HasBilinearRankAtMost (R := F) f r}

/-- Lemma `lem:scalar-summand`: the product of `F^k ⊕ B` with
componentwise operations. The first component, indexed by a finite
set `ι` with `k` elements, is multiplied coordinatewise; the second
uses the multiplication `g` of `B`. -/
def scalarSummandProduct {F : Type u} [Mul F] {ι : Type w} {B : Type v} (g : B → B → B)
    (x y : (ι → F) × B) : (ι → F) × B :=
  (fun i => x.1 i * y.1 i, g x.2 y.2)

namespace Statements

variable {F : Type u}

/-- The least number of terms is attained and characterizes every
upper bound, whenever some finite expression exists. -/
abbrev BilinearComplexityLeIff [CommRing F] {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module F U] [Module F V] [Module F W] : Prop :=
  ∀ f : U → V → W, (∃ r, HasBilinearRankAtMost (R := F) f r) →
    HasBilinearRankAtMost (R := F) f (bilinearComplexity F f) ∧
    ∀ r : ℕ, bilinearComplexity F f ≤ r ↔ HasBilinearRankAtMost (R := F) f r

/-- Section 2.4: a finite-dimensional algebra has an expression of
its multiplication of finite length, so `R_F(B)` is a minimum. -/
abbrev FiniteDimensionalBilinearExists [Field F] {B : Type v} [AddCommGroup B]
    [Module F B] [FiniteDimensional F B] : Prop :=
  ∀ mul : B →ₗ[F] B →ₗ[F] B, ∃ r, HasBilinearRankAtMost (R := F) (fun a b => mul a b) r

/-- Section 2.4: an isomorphism of `F`-algebras carries an expression
for one algebra to an expression of the same length for the other, so
`R_F` is invariant under isomorphism. -/
abbrev BilinearComplexityIsomorphism [CommRing F] {B : Type v} {B' : Type w}
    [AddCommGroup B] [Module F B] [AddCommGroup B'] [Module F B'] : Prop :=
  ∀ (g : B → B → B) (g' : B' → B' → B') (e : B ≃ₗ[F] B'),
    (∀ x y, e (g x y) = g' (e x) (e y)) →
    bilinearComplexity F g = bilinearComplexity F g'

/-- Equation `eq:rank-tensor` for expressions: products of the terms
of expressions of lengths `r` and `s` for `B` and `B'` give an
expression of length `rs` for `B ⊗_F B'`, whose multiplication is
determined by `(b⊗b')(c⊗c') = (bc)⊗(b'c')`. -/
abbrev TensorProductRankBound [CommRing F] {B : Type v} {B' : Type w}
    [AddCommGroup B] [Module F B] [AddCommGroup B'] [Module F B'] : Prop :=
  ∀ (mul : B →ₗ[F] B →ₗ[F] B) (mul' : B' →ₗ[F] B' →ₗ[F] B') (r s : ℕ),
    HasBilinearRankAtMost (R := F) (fun a b => mul a b) r →
    HasBilinearRankAtMost (R := F) (fun a b => mul' a b) s →
    HasBilinearRankAtMost (R := F) (fun U V => TensorProduct.map₂ mul mul' U V) (r * s)

/-- Equation `eq:rank-tensor`: `R_F(B ⊗_F B') ≤ R_F(B) R_F(B')` for
finite-dimensional algebras over a field. -/
abbrev TensorProductComplexityBound [Field F] {B : Type v} {B' : Type w}
    [AddCommGroup B] [Module F B] [AddCommGroup B'] [Module F B']
    [FiniteDimensional F B] [FiniteDimensional F B'] : Prop :=
  ∀ (mul : B →ₗ[F] B →ₗ[F] B) (mul' : B' →ₗ[F] B' →ₗ[F] B'),
    bilinearComplexity F (fun U V => TensorProduct.map₂ mul mul' U V) ≤
      bilinearComplexity F (fun a b => mul a b) * bilinearComplexity F (fun a b => mul' a b)

/-- The single step in the proof of Lemma `lem:scalar-summand`: an
expression of length `r` for `F^ι ⊕ B` yields `r ≥ 1` and an expression
of length `r-1` for the algebra with the scalar coordinate `i₀` removed.
The source states this for `F ⊕ (F^(k-1) ⊕ B)`; here the coordinate
removed is arbitrary, and the multiplication of `B` is an arbitrary map. -/
abbrev ScalarSummandStep [Field F] {B : Type v} [AddCommGroup B] [Module F B] : Prop :=
  ∀ (ι : Type w) [Fintype ι] (g : B → B → B) (i₀ : ι) (r : ℕ),
    HasBilinearRankAtMost (R := F) (scalarSummandProduct (F := F) (ι := ι) g) r →
    ∃ r' : ℕ, r = r' + 1 ∧
      HasBilinearRankAtMost (R := F) (scalarSummandProduct (F := F) (ι := {i : ι // i ≠ i₀}) g) r'

/-- Lemma `lem:scalar-summand` for an arbitrary finite index set and
any multiplication of `B` admitting a finite expression. -/
abbrev ScalarSummandIndexed [Field F] {B : Type v} [AddCommGroup B] [Module F B] : Prop :=
  ∀ (ι : Type w) [Fintype ι] (g : B → B → B), (∃ r, HasBilinearRankAtMost (R := F) g r) →
    bilinearComplexity F (scalarSummandProduct (F := F) (ι := ι) g) =
      Fintype.card ι + bilinearComplexity F g

/-- Lemma `lem:scalar-summand`: for a field `F`, a finite-dimensional
`F`-algebra `B`, not necessarily associative or unital, and every
integer `k ≥ 0`, `R_F(F^k ⊕ B) = k + R_F(B)`. -/
abbrev ScalarSummandRank [Field F] {B : Type v} [AddCommGroup B] [Module F B]
    [FiniteDimensional F B] : Prop :=
  ∀ (mul : B →ₗ[F] B →ₗ[F] B) (k : ℕ),
    bilinearComplexity F (scalarSummandProduct (F := F) (ι := Fin k) (fun a b => mul a b)) =
      k + bilinearComplexity F (fun a b => mul a b)

/-- Proposition `prop:loop-rank`: for a field `F` of characteristic
different from `2` and `n ≥ 1`, `R_F(F[Q_n]) = N + R_F(A_n(F))`. -/
abbrev LoopRankIdentity [Field F] : Prop :=
  ringChar F ≠ 2 → ∀ n : ℕ, 1 ≤ n →
    bilinearComplexity F (loopProduct (R := F) n) =
      2 ^ n + bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n)

/-- Corollary `cor:loop-rank-bounds`: for a field `F` of characteristic
different from `2`, (i) for `n ≥ 4` both displayed bounds with
`(36n-69)2^(n-3)+10`, and (ii) if `-1` is a square in `F`, for `n ≥ 2`
both displayed bounds with `(3n-3)2^n+4`. -/
abbrev LoopRankExplicitBounds [Field F] : Prop :=
  ringChar F ≠ 2 →
    (∀ n : ℕ, 4 ≤ n →
      (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) : ℤ) ≤
        (36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10 ∧
      (bilinearComplexity F (loopProduct (R := F) n) : ℤ) ≤
        2 ^ n + ((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10)) ∧
    (IsSquare (-1 : F) → ∀ n : ℕ, 2 ≤ n →
      (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) : ℤ) ≤
        (3 * (n : ℤ) - 3) * 2 ^ n + 4 ∧
      (bilinearComplexity F (loopProduct (R := F) n) : ℤ) ≤
        2 ^ n + ((3 * (n : ℤ) - 3) * 2 ^ n + 4))

/-- The proof of Corollary `cor:loop-rank-bounds`: the difference of
the two bounds is `(12n-45)2^(n-3)+6 > 0` for `n ≥ 4`. -/
abbrev LoopRankBoundDifference : Prop := ∀ n : ℕ, 4 ≤ n →
  ((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10) - ((3 * (n : ℤ) - 3) * 2 ^ n + 4) =
    (12 * (n : ℤ) - 45) * 2 ^ (n - 3) + 6 ∧
  0 < (12 * (n : ℤ) - 45) * 2 ^ (n - 3) + 6

/-- The sentence after Corollary `cor:loop-rank-bounds`: for `n ≥ 4`,
`p_n = (9n-15)2^(n-1)+10` exceeds `(36n-69)2^(n-3)+10` by `9·2^(n-3)`. -/
abbrev LevelTwoScheduleExcess : Prop := ∀ n : ℕ, 4 ≤ n →
  ((9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10) - ((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10) =
    9 * 2 ^ (n - 3)

/-- Proposition `prop:central-rank`: for a field `F` of characteristic
different from `2` and `n,m ≥ 1`, with `D = N_n N_m`,
`R_F(F[Q_n*Q_m]) = D + R_F(A_n(F) ⊗_F A_m(F)) ≤ D + R_F(A_n(F)) R_F(A_m(F))`,
and for `n,m ≥ 4` the displayed product bound. The bilinear maps
`f` and `g` are the products of `A_n(F)` and `A_m(F)`; the tensor
product carries `(a⊗b)(a'⊗b') = (aa')⊗(bb')`. -/
abbrev CentralRankIdentity [Field F] : Prop :=
  ringChar F ≠ 2 → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
  ∀ (f : CayleyDickson.Coordinates F n →ₗ[F] CayleyDickson.Coordinates F n →ₗ[F]
      CayleyDickson.Coordinates F n)
    (g : CayleyDickson.Coordinates F m →ₗ[F] CayleyDickson.Coordinates F m →ₗ[F]
      CayleyDickson.Coordinates F m),
    (∀ a b, f a b = CayleyDickson.multiply (fun _ => (-1 : F)) n a b) →
    (∀ a b, g a b = CayleyDickson.multiply (fun _ => (-1 : F)) m a b) →
    bilinearComplexity F (centralLoopProduct (R := F) n m) =
      2 ^ n * 2 ^ m + bilinearComplexity F (fun U V : CentralTensor F n m => TensorProduct.map₂ f g U V) ∧
    bilinearComplexity F (fun U V : CentralTensor F n m => TensorProduct.map₂ f g U V) ≤
      bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) *
        bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) m) ∧
    (4 ≤ n → 4 ≤ m →
      (bilinearComplexity F (centralLoopProduct (R := F) n m) : ℤ) ≤
        2 ^ n * 2 ^ m + ((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10) *
          ((36 * (m : ℤ) - 69) * 2 ^ (m - 3) + 10))

end Statements
end MachineProofs.LoopAlgebras

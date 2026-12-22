module

public import specs.LoopAlgebras.CentralAlgorithm
public import specs.LoopAlgebras.Schedule
public import specs.LoopAlgebras.UniformSchedules
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic

/-!
# Multiplication in characteristic two by lifting

Source: `sources/quasilinear-loop-algebras/main.tex`, Section 5.2
(`Multiplication by lifting`), Lemma `lem:lifting`, Algorithm
`alg:lift`, and Proposition `prop:lift-correctness`.

`K = 𝔽₂[t]/(f)` for an irreducible `f` of degree `k`, and
`E = 𝔽_p[t]/(φ)` for a prime `p > 2kD` and a monic `φ` of degree
`2k-1`. The loop algebra `S[L]` over a commutative ring `S` is the
module of functions on the signed basis with the loop product; for
`L = Q_n` this is `loopProduct n` with `D = N = 2^n`, and for
`L = Q_n * Q_m` it is `centralLoopProduct n m` with `D = N_n N_m`.
The general statements below hold for every signed loop of `2^l`
indices, which contains both.

A polynomial `P ∈ ℤ[t]` represents `s` with degree below `d` and digits
below `b` if `deg P < d`, every coefficient lies in `{0, …, b-1}`, and
`P` reduces to `s`. `digitRepresentative p φ e` is the representative
of `e ∈ 𝔽_p[t]/(φ)` obtained from the remainder modulo `φ` and the
integer values `0, …, p-1` of its coefficients. For `p = 2` and `φ = f`
it is the lift `x̃` of the source.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

open Polynomial

/-- The reduction `ℤ[t] → 𝔽_p[t]/(φ)`, reducing coefficients modulo `p`
and then modulo `φ`. For `p = 2` and `φ = f` it is the reduction
modulo `2` and `f` of Lemma `lem:lifting`(i). -/
noncomputable def reduceDigits (p : ℕ) (φ : (ZMod p)[X]) : ℤ[X] →+* AdjoinRoot φ :=
  (AdjoinRoot.mk φ).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))

/-- `P` represents `s` with degree less than `d` and coefficients in
`{0, …, b-1}`. -/
def IsDigitRepresentative {S : Type} [CommRing S] (red : ℤ[X] →+* S) (d b : ℕ)
    (P : ℤ[X]) (s : S) : Prop :=
  P.degree < d ∧ (∀ i : ℕ, 0 ≤ P.coeff i ∧ P.coeff i < b) ∧ red P = s

/-- The representative of `e ∈ 𝔽_p[t]/(φ)` of degree less than
`deg φ` with coefficients in `{0, …, p-1}`: the coefficients of the
remainder modulo `φ` of a preimage, read as integers. -/
noncomputable def digitRepresentative (p : ℕ) (φ : (ZMod p)[X]) (e : AdjoinRoot φ) : ℤ[X] :=
  ∑ i ∈ Finset.range φ.natDegree,
    C ((((Function.surjInv (AdjoinRoot.mk_surjective (g := φ)) e) %ₘ φ).coeff i).val : ℤ) * X ^ i

/-- Lemma `lem:lifting`: the lift `x̃ ∈ ℤ[t][L]` of `x ∈ K[L]`, whose
coefficients are the binary representatives of those of `x`. -/
noncomputable def binaryLift (f : (ZMod 2)[X]) {l : ℕ} (x : LoopCoordinates (AdjoinRoot f) l) :
    LoopCoordinates ℤ[X] l :=
  fun g => digitRepresentative 2 f (x g)

/-- Algorithm `alg:lift`, with the multiplication routine `M` of
`E[L]`: lift both operands, map them to `E[L]`, multiply by `M`,
take the digit representatives of the coefficients and reduce them
modulo `2` and `f`. -/
noncomputable def liftedProduct (f : (ZMod 2)[X]) (p : ℕ) (φ : (ZMod p)[X]) {l : ℕ}
    (M : LoopCoordinates (AdjoinRoot φ) l → LoopCoordinates (AdjoinRoot φ) l →
      LoopCoordinates (AdjoinRoot φ) l)
    (x y : LoopCoordinates (AdjoinRoot f) l) : LoopCoordinates (AdjoinRoot f) l :=
  fun g => reduceDigits 2 f (digitRepresentative p φ
    (M (fun h => reduceDigits p φ (binaryLift f x h)) (fun h => reduceDigits p φ (binaryLift f y h)) g))

namespace Statements

/-- The digit representative is a representative, with degree below
`deg φ` and digits below `p`, and it is the only one, for monic `φ`
over `𝔽_p`. For `p = 2` and an irreducible `f`, this is the binary
polynomial of Lemma `lem:lifting`. -/
abbrev DigitRepresentativeUnique : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ φ : (ZMod p)[X], φ.Monic → ∀ e : AdjoinRoot φ,
    IsDigitRepresentative (reduceDigits p φ) φ.natDegree p (digitRepresentative p φ e) e ∧
    ∀ P : ℤ[X], IsDigitRepresentative (reduceDigits p φ) φ.natDegree p P e →
      P = digitRepresentative p φ e

/-- Every irreducible polynomial over `𝔽₂` is monic, so the binary
representatives exist for the field `K` of Lemma `lem:lifting`. -/
abbrev BinaryIrreducibleMonic : Prop := ∀ f : (ZMod 2)[X], Irreducible f → f.Monic

/-- Lemma `lem:lifting` for every signed loop on `l`-bit indices
(`D = 2^l`): (i) `xy` is the reduction of `x̃ỹ`; (ii) every coefficient
of `x̃ỹ` has degree at most `2k-2` and integer coefficients between `0`
and `2kD`; (iii) for a prime `p > 2kD` and a monic `φ ∈ 𝔽_p[t]` of
degree `2k-1`, every coefficient of `x̃ỹ` is the representative of
degree less than `2k-1` with digits in `{0, …, p-1}` of the
corresponding coefficient of the product in `E[L]` of the images. -/
abbrev SignedLiftingLemma : Prop :=
  ∀ (f : (ZMod 2)[X]), Irreducible f → ∀ (l : ℕ) (σ : Index l → Index l → Bool)
    (x y : LoopCoordinates (AdjoinRoot f) l),
    (fun g => reduceDigits 2 f (loopProductWith σ (binaryLift f x) (binaryLift f y) g)) =
      loopProductWith σ x y ∧
    (∀ g, (loopProductWith σ (binaryLift f x) (binaryLift f y) g).natDegree ≤ 2 * f.natDegree - 2 ∧
      ∀ i : ℕ, 0 ≤ (loopProductWith σ (binaryLift f x) (binaryLift f y) g).coeff i ∧
        (loopProductWith σ (binaryLift f x) (binaryLift f y) g).coeff i ≤ 2 * f.natDegree * 2 ^ l) ∧
    ∀ (p : ℕ), p.Prime → 2 * f.natDegree * 2 ^ l < p →
    ∀ φ : (ZMod p)[X], φ.Monic → φ.natDegree = 2 * f.natDegree - 1 →
    ∀ g, IsDigitRepresentative (reduceDigits p φ) (2 * f.natDegree - 1) p
      (loopProductWith σ (binaryLift f x) (binaryLift f y) g)
      (loopProductWith σ (fun h => reduceDigits p φ (binaryLift f x h))
        (fun h => reduceDigits p φ (binaryLift f y h)) g)

/-- Lemma `lem:lifting` for `L = Q_n` (`D = N`), as stated in the source. -/
abbrev LiftingLemma : Prop :=
  ∀ (f : (ZMod 2)[X]), Irreducible f → ∀ n : ℕ, 1 ≤ n → ∀ x y : LoopCoordinates (AdjoinRoot f) n,
    (fun g => reduceDigits 2 f (loopProduct n (binaryLift f x) (binaryLift f y) g)) = loopProduct n x y ∧
    (∀ g, (loopProduct n (binaryLift f x) (binaryLift f y) g).natDegree ≤ 2 * f.natDegree - 2 ∧
      ∀ i : ℕ, 0 ≤ (loopProduct n (binaryLift f x) (binaryLift f y) g).coeff i ∧
        (loopProduct n (binaryLift f x) (binaryLift f y) g).coeff i ≤ 2 * f.natDegree * 2 ^ n) ∧
    ∀ (p : ℕ), p.Prime → 2 * f.natDegree * 2 ^ n < p →
    ∀ φ : (ZMod p)[X], φ.Monic → φ.natDegree = 2 * f.natDegree - 1 →
    ∀ g, IsDigitRepresentative (reduceDigits p φ) (2 * f.natDegree - 1) p
      (loopProduct n (binaryLift f x) (binaryLift f y) g)
      (loopProduct n (fun h => reduceDigits p φ (binaryLift f x h))
        (fun h => reduceDigits p φ (binaryLift f y h)) g)

/-- Lemma `lem:lifting` for `L = Q_n * Q_m` (`D = N_n N_m`). -/
abbrev CentralLiftingLemma : Prop :=
  ∀ (f : (ZMod 2)[X]), Irreducible f → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
  ∀ x y : CentralLoopCoordinates (AdjoinRoot f) n m,
    (fun g => reduceDigits 2 f (centralLoopProduct n m (binaryLift f x) (binaryLift f y) g)) =
      centralLoopProduct n m x y ∧
    (∀ g, (centralLoopProduct n m (binaryLift f x) (binaryLift f y) g).natDegree ≤ 2 * f.natDegree - 2 ∧
      ∀ i : ℕ, 0 ≤ (centralLoopProduct n m (binaryLift f x) (binaryLift f y) g).coeff i ∧
        (centralLoopProduct n m (binaryLift f x) (binaryLift f y) g).coeff i ≤
          2 * f.natDegree * (2 ^ n * 2 ^ m)) ∧
    ∀ (p : ℕ), p.Prime → 2 * f.natDegree * (2 ^ n * 2 ^ m) < p →
    ∀ φ : (ZMod p)[X], φ.Monic → φ.natDegree = 2 * f.natDegree - 1 →
    ∀ g, IsDigitRepresentative (reduceDigits p φ) (2 * f.natDegree - 1) p
      (centralLoopProduct n m (binaryLift f x) (binaryLift f y) g)
      (centralLoopProduct n m (fun h => reduceDigits p φ (binaryLift f x h))
        (fun h => reduceDigits p φ (binaryLift f y h)) g)

/-- Proposition `prop:lift-correctness` for `L = Q_n`: with
Algorithm `alg:loop` over `E` (`half = 1/2` in `E`), `T_L(x,y) = xy`.
Its arithmetic in `E` is one run of the compiled Algorithm
`alg:loop`, whose operation count is `O(N log N)` with a constant
independent of `n`, `p`, `φ` and `f`; the remaining work is one
reduction for each of the `|L| = 2N` coefficients. -/
abbrev LiftedLoopMultiplication : Prop :=
  (∀ (f : (ZMod 2)[X]), Irreducible f → ∀ n : ℕ, 1 ≤ n → ∀ (p : ℕ), p.Prime →
    2 * f.natDegree * 2 ^ n < p → ∀ φ : (ZMod p)[X], φ.Monic → φ.natDegree = 2 * f.natDegree - 1 →
    ∀ half : AdjoinRoot φ, half * 2 = 1 → ∀ x y : LoopCoordinates (AdjoinRoot f) n,
      liftedProduct f p φ (loopAlgorithm half n (CayleyDickson.multiply (fun _ => (-1 : AdjoinRoot φ)) n))
        x y = loopProduct n x y) ∧
  (∃ C_time : ℕ, ∀ (f : (ZMod 2)[X]), Irreducible f → ∀ n : ℕ, 1 ≤ n → ∀ (p : ℕ), p.Prime →
    2 * f.natDegree * 2 ^ n < p → ∀ φ : (ZMod p)[X], φ.Monic → φ.natDegree = 2 * f.natDegree - 1 →
    ∀ half : AdjoinRoot φ, half * 2 = 1 →
    ∃ P : Arithmetic.Program (AdjoinRoot φ) (Bool × Index n) (Index n),
      IsScalarSchedule P ∧
      (∀ x y : LoopCoordinates (AdjoinRoot f) n,
        liftedProduct f p φ (fun a b => (loopProgram half n P).run (Arithmetic.pairedInput a b)) x y =
          loopProduct n x y) ∧
      (loopProgram half n P).cost ≤ C_time * n * 2 ^ n) ∧
  ∀ n : ℕ, Fintype.card (SignedIndex n) = 2 * 2 ^ n

/-- Proposition `prop:lift-correctness` for `L = Q_n * Q_m`, with
Algorithm `alg:central` over `E`, whose operation count is
`O(D log N_n log N_m)` with a constant independent of `n`, `m`, `p`,
`φ` and `f`, and `|L| = 2D` reductions. -/
abbrev LiftedCentralMultiplication : Prop :=
  (∀ (f : (ZMod 2)[X]), Irreducible f → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∀ (p : ℕ), p.Prime →
    2 * f.natDegree * (2 ^ n * 2 ^ m) < p → ∀ φ : (ZMod p)[X], φ.Monic →
    φ.natDegree = 2 * f.natDegree - 1 →
    ∀ half : AdjoinRoot φ, half * 2 = 1 → ∀ x y : CentralLoopCoordinates (AdjoinRoot f) n m,
      liftedProduct f p φ (centralAlgorithm half n m) x y = centralLoopProduct n m x y) ∧
  (∃ C_time : ℕ, ∀ (f : (ZMod 2)[X]), Irreducible f → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∀ (p : ℕ),
    p.Prime → 2 * f.natDegree * (2 ^ n * 2 ^ m) < p → ∀ φ : (ZMod p)[X], φ.Monic →
    φ.natDegree = 2 * f.natDegree - 1 → ∀ half : AdjoinRoot φ, half * 2 = 1 →
    ∃ (P : Arithmetic.Program (AdjoinRoot φ) (Bool × Index n) (Index n))
      (Q : Arithmetic.Program (AdjoinRoot φ) (Bool × Index m) (Index m)),
      IsScalarSchedule P ∧ IsScalarSchedule Q ∧
      (∀ x y : CentralLoopCoordinates (AdjoinRoot f) n m,
        liftedProduct f p φ (fun a b => (centralProgram half n m P Q).run (Arithmetic.pairedInput a b))
          x y = centralLoopProduct n m x y) ∧
      (centralProgram half n m P Q).cost ≤ C_time * n * m * (2 ^ n * 2 ^ m)) ∧
  ∀ n m : ℕ, Fintype.card (SignedIndex (n + m)) = 2 * (2 ^ n * 2 ^ m)

end Statements
end MachineProofs.LoopAlgebras

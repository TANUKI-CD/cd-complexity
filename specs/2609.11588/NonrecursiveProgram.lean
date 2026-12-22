module

public import specs.«2609.11588».Algorithm
public import specs.«2609.11588».PairingSchedule
public import specs.«2609.11588».Coefficients
public import specs.Arithmetic.Products

/-!
# A concrete sparse program for the nonrecursive map

Source: `sources/2609.11588/main.tex`, equation `eq:nonrecursive-map`
and the nonrecursive step of Algorithm `alg:multiplication`.

The six term families are the four scalar-vector products and two
weighted contractions. Unit-coordinate masks implement imaginary-part
extraction exactly. Keeping zero-weight terms gives a uniform program
correct on arbitrary inputs, including inputs outside the imaginary
subspace. Its bounds are deliberately uniform; the source's sharper
`6(2^n-1)` count uses imaginary-input restrictions separately.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The six scalar-vector/contraction term families, one term per
lower-level coordinate. The paper's top level is `n+1`. -/
abbrev NonrecursiveTerm (n : ℕ) := Fin 6 × (Fin n → Bool)

/-- The diagonal mask which removes the unit coordinate. -/
def imaginaryMask (n : ℕ) (i : Fin n → Bool) : R :=
  if i = (fun _ => false) then 0 else 1

/-- Output location of each term: two first-half vector families,
two second-half vector families, and two second-half scalar contractions. -/
def nonrecursiveRow (n : ℕ) (term : NonrecursiveTerm n) : Fin (n + 1) → Bool :=
  match term.1.val with
  | 0 | 1 => Fin.cons false term.2
  | 2 | 3 => Fin.cons true term.2
  | _ => Fin.cons true (fun _ => false)

/-- First-input coordinate selected by each family: `s,γ,u,γ,s,u`. -/
def nonrecursiveLeft (n : ℕ) (term : NonrecursiveTerm n) : Fin (n + 1) → Bool :=
  match term.1.val with
  | 0 | 4 => Fin.cons true term.2
  | 1 | 3 => Fin.cons true (fun _ => false)
  | _ => Fin.cons false term.2

/-- Second-input coordinate selected by each family: `δ,t,δ,v,v,t`. -/
def nonrecursiveRight (n : ℕ) (term : NonrecursiveTerm n) : Fin (n + 1) → Bool :=
  match term.1.val with
  | 0 | 2 => Fin.cons true (fun _ => false)
  | 1 | 5 => Fin.cons true term.2
  | _ => Fin.cons false term.2

/-- Fixed signs, the current parameter, and the prepared pairing
weights. The mask affects exactly the `s` and `t` factors. -/
def nonrecursiveWeight (μ : ℕ → R) (n : ℕ) (term : NonrecursiveTerm n) : R :=
  match term.1.val with
  | 0 => μ (n + 1) * imaginaryMask n term.2
  | 1 => -μ (n + 1) * imaginaryMask n term.2
  | 2 => 1
  | 3 => -1
  | 4 => pairingWeights μ n term.2 * imaginaryMask n term.2
  | _ => -pairingWeights μ n term.2 * imaginaryMask n term.2

/-- The sparse bilinear value of the six specified term families. -/
noncomputable def nonrecursiveSparse (μ : ℕ → R) (n : ℕ)
    (x y : Coordinates R (n + 1)) : Coordinates R (n + 1) :=
  fun o => ((Arithmetic.sparseKeys (nonrecursiveRow n) o).map (fun term =>
    nonrecursiveWeight μ n term * (x (nonrecursiveLeft n term) * y (nonrecursiveRight n term)))).sum

/-- The complete arithmetic program for equation `eq:nonrecursive-map`.
Every cross-product is computed once before sparse reconstruction. -/
noncomputable def nonrecursiveProgram (μ : ℕ → R) (n : ℕ) :
    Arithmetic.Program R (Bool × (Fin (n + 1) → Bool)) (Fin (n + 1) → Bool) :=
  Arithmetic.bilinearSparseProgram (nonrecursiveRow n) id (nonrecursiveWeight μ n)
    (nonrecursiveLeft n) (nonrecursiveRight n)

namespace Statements

/-- Pairing weights are formed from the doubling parameters by ring
arithmetic, so they commute with coefficient extension. -/
abbrev MapPairingWeights (f : R →+* S) (μ : ℕ → R) : Prop := ∀ n : ℕ,
  mapCoefficients f n (pairingWeights μ n) = pairingWeights (fun k => f (μ k)) n

/-- The unit mask is defined over the integers and extends unchanged. -/
abbrev MapImaginaryMask (f : R →+* S) : Prop := ∀ (n : ℕ) (i : Fin n → Bool),
  f (imaginaryMask (R := R) n i) = imaginaryMask (R := S) n i

/-- All fixed weights of the nonrecursive sparse map extend through
the coefficient homomorphism, including its signs and unit masks. -/
abbrev MapNonrecursiveWeight (f : R →+* S) (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (term : NonrecursiveTerm n),
    f (nonrecursiveWeight μ n term) = nonrecursiveWeight (fun k => f (μ k)) n term

/-- Unit-coordinate masking is exactly imaginary-part extraction. -/
abbrev ImaginaryMaskApply : Prop := ∀ (n : ℕ) (x : Coordinates R n) (i : Fin n → Bool),
  imaginaryMask (R := R) n i * x i = imaginaryPart x i

/-- The first half of the sparse expansion is `μ(δs-γt)`. -/
abbrev NonrecursiveSparseLeft (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (x y : Coordinates R (n + 1)) (i : Fin n → Bool),
  nonrecursiveSparse μ n x y (Fin.cons false i) =
    μ (n + 1) * (realPart (right y) * imaginaryPart (right x) i -
      realPart (right x) * imaginaryPart (right y) i)

/-- The second half is the difference of weighted contractions plus
`δu-γv`, with the scalar contraction inserted along the unit. -/
abbrev NonrecursiveSparseRight (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (x y : Coordinates R (n + 1)) (i : Fin n → Bool),
  nonrecursiveSparse μ n x y (Fin.cons true i) =
    scalar n (pairing μ n (imaginaryPart (right x)) (left y) -
      pairing μ n (imaginaryPart (right y)) (left x)) i +
    realPart (right y) * left x i - realPart (right x) * left y i

/-- The six families reproduce the exact nonrecursive definition,
without an imaginary-input hypothesis. -/
abbrev NonrecursiveSparseCorrect (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (x y : Coordinates R (n + 1)), nonrecursiveSparse μ n x y = nonrecursive μ n x y

/-- Concrete correctness, separated variable products, and exact
uniform resource counts for the actual instruction program. -/
abbrev NonrecursiveProgramCorrect (μ : ℕ → R) : Prop := ∀ n : ℕ,
  (nonrecursiveProgram μ n).Computes (fun input => nonrecursive μ n
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (nonrecursiveProgram μ n).SeparatedProducts ∧
  (nonrecursiveProgram μ n).cost = 18 * 2 ^ n ∧
  (nonrecursiveProgram μ n).variableProducts = 6 * 2 ^ n ∧
  (nonrecursiveProgram μ n).auxiliaryStorage = 22 * 2 ^ n + 2

end Statements
end MachineProofs.CayleyDickson

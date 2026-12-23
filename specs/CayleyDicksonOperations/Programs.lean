module

public import specs.CayleyDicksonOperations.Basic
public import specs.Arithmetic.Composition
public import specs.Arithmetic.Joins
public import specs.Arithmetic.CopySums
public import specs.Arithmetic.Tabulation
public import specs.Arithmetic.FineCounts
public import specs.«2609.11588».PackedRoot

/-!
# Straight-line programs for the Cayley–Dickson operations

Sources: `sources/2609.11588/main.tex` (arXiv 2609.11588 v5), Section 4.1
(the arithmetic model of Theorem 4.1, `thm:arithmetic`) and Appendix A.3
(the fine convention of Theorem A.2, `thm:real-counts`); Lemma 2.1
(`lem:involution`) and Definition 2.2 (`def:alternating-product`) for the
identities that the programs evaluate.

Every program is an actual `Program` of `specs/Arithmetic/Programs.lean`,
and its charge is `Program.fineCost`. This is the cost of the catalogue
model of straight-line programs: each addition, subtraction, product of
two wires and multiplication by a fixed constant costs one, while copies,
constant loads and multiplication by `0`, `1` or `-1` are free.

The programs are assembled from complete child programs by the existing
compilers `composeProgram`, `joinProgram` and `selectProgram`, which add
the fine costs of their children, and from elementary arrays
(`tabulateProgram`, `copySumProgram`). The operations that need a
multiplication or an alternating product accept any program computing it,
so each bound below is stated once and then instantiated with the
programs of the two papers.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDicksonOperations

open Arithmetic CayleyDickson
universe u
variable {R : Type u} [CommRing R]

/-- Copy two arrays `a ⊕ b` into the argument layout `(false,i) ↦ a_i`,
`(true,i) ↦ b_i` of a binary program. Only copies. -/
noncomputable def pairInputProgram (ι : Type) [Fintype ι] : Program R (ι ⊕ ι) (Bool × ι) :=
  tabulateProgram 0 Fin.elim0 (fun j => .copy (if j.1 then .inr j.2 else .inl j.2))

/-- Apply a binary program `p` to the results of two programs `a` and
`b` that read the same input. Both calls, the relabelling and `p` are
executed in full. -/
noncomputable def binaryCall {κ ι ο : Type} [Fintype ι] [Fintype ο]
    (p : Program R (Bool × ι) ο) (a b : Program R κ ι) : Program R κ ο :=
  composeProgram (joinProgram a b) (composeProgram (pairInputProgram ι) p)

/-- Copy the input array `j` of a multi-input program. -/
noncomputable def selectArrayProgram {α : Type} (j : α) (ι : Type) [Fintype ι] :
    Program R (α × ι) ι :=
  tabulateProgram 0 Fin.elim0 (fun i => .copy (j, i))

/-- The imaginary part of the input array `j`: the unit coordinate is
loaded as zero and the other coordinates are copied. -/
noncomputable def imaginaryArrayProgram {α : Type} (j : α) (n : ℕ) :
    Program R (α × (Fin n → Bool)) (Fin n → Bool) :=
  tabulateProgram 1 (fun _ => 0)
    (fun i => if i = (fun _ => false) then .constant 0 else .copy (j, i))

/-- `z ↦ 2 Im(z)`: zero in the unit coordinate and `z_i + z_i` elsewhere. -/
noncomputable def doubleImaginaryProgram (n : ℕ) : Program R (Fin n → Bool) (Fin n → Bool) :=
  tabulateProgram 1 (fun _ => 0)
    (fun i => if i = (fun _ => false) then .constant 0 else .add i i)

/-- Twice the insertion of a nonunit array into the full basis. -/
noncomputable def doubleInsertProgram (n : ℕ) : Program R (NonunitIndex n) (Fin n → Bool) :=
  tabulateProgram 1 (fun _ => 0)
    (fun i => if h : i = (fun _ => false) then .constant 0 else .add ⟨i, h⟩ ⟨i, h⟩)

/-- The conjugation `x̄`: the unit coordinate is copied and every other
coordinate is multiplied by the stored constant `-1`, a free sign change. -/
noncomputable def conjugationProgram (n : ℕ) : Program R (Fin n → Bool) (Fin n → Bool) :=
  tabulateProgram 1 (fun _ => -1)
    (fun i => if i = (fun _ => false) then .copy i else .scale 0 i)

/-- The norm `N(x) = Σ x_i²`: `N` squares, then one sum of `N` terms. -/
noncomputable def normProgram (n : ℕ) : Program R (Fin n → Bool) Unit :=
  composeProgram (tabulateProgram 0 Fin.elim0 (fun i : Fin n → Bool => .multiply i i))
    (copySumProgram (fun _ : Unit => (Finset.univ : Finset (Fin n → Bool)).toList))

/-- First squaring stage: `(false,i) ↦ x_i`, `(true,i) ↦ ±x_i`, with the
sign `+` only at the unit coordinate. Copies and free sign changes. -/
noncomputable def squaringSignProgram (n : ℕ) :
    Program R (Fin n → Bool) (Bool × (Fin n → Bool)) :=
  tabulateProgram 1 (fun _ => -1)
    (fun j => if j.1 = true ∧ j.2 ≠ (fun _ => false) then .scale 0 j.2 else .copy j.2)

/-- Second squaring stage: the `N` signed squares `x_0²` and `-x_i²`, the
double `2x_0`, and copies of the coordinates. -/
noncomputable def squaringProductProgram (n : ℕ) :
    Program R (Bool × (Fin n → Bool)) ((Fin n → Bool) ⊕ (Unit ⊕ (Fin n → Bool))) :=
  tabulateProgram 0 Fin.elim0 (fun o => match o with
    | .inl i => .multiply (false, i) (true, i)
    | .inr (.inl _) => .add (false, fun _ => false) (false, fun _ => false)
    | .inr (.inr i) => .copy (false, i))

/-- Third squaring stage: the unit coordinate `x_0² - Σ_(i≠0) x_i²` as one
sum of the signed squares, and the products `2x_0 · x_i` for `i ≠ 0`. -/
noncomputable def squaringCombineProgram (n : ℕ) :
    Program R ((Fin n → Bool) ⊕ (Unit ⊕ (Fin n → Bool))) (Unit ⊕ NonunitIndex n) :=
  joinProgram
    (copySumProgram (fun _ : Unit => (Finset.univ : Finset (Fin n → Bool)).toList.map Sum.inl))
    (tabulateProgram 0 Fin.elim0 (fun i : NonunitIndex n =>
      .multiply (.inr (.inl ())) (.inr (.inr i.val))))

/-- Last squaring stage: copy the results into the full basis. -/
noncomputable def squaringOutputProgram (n : ℕ) :
    Program R (Unit ⊕ NonunitIndex n) (Fin n → Bool) :=
  tabulateProgram 0 Fin.elim0
    (fun i => if h : i = (fun _ => false) then .copy (.inl ()) else .copy (.inr ⟨i, h⟩))

/-- The squaring `x² = 2x_0 x - N(x)` in `3N - 1` operations. -/
noncomputable def squaringProgram (n : ℕ) : Program R (Fin n → Bool) (Fin n → Bool) :=
  composeProgram (composeProgram (composeProgram (squaringSignProgram n)
    (squaringProductProgram n)) (squaringCombineProgram n)) (squaringOutputProgram n)

/-- The commutator `[x,y] = 2 Im(Im(x)Im(y))` with one call of a
multiplication program `p`. -/
noncomputable def commutatorProgram (n : ℕ)
    (p : Program R (Bool × (Fin n → Bool)) (Fin n → Bool)) :
    Program R (Bool × (Fin n → Bool)) (Fin n → Bool) :=
  composeProgram (binaryCall p (imaginaryArrayProgram false n) (imaginaryArrayProgram true n))
    (doubleImaginaryProgram n)

/-- The commutator `[x,y] = 2(x_v × y_v)` with one call of an
alternating-product program on the nonunit coordinates. -/
noncomputable def kernelCommutatorProgram (n : ℕ) (k : PackedRootProgram R n) :
    Program R (Bool × (Fin n → Bool)) (Fin n → Bool) :=
  composeProgram (selectProgram k Subtype.val id) (doubleInsertProgram n)

/-- The associator `(xy)z - x(yz)` with four calls of a multiplication
program `p` and one subtraction per coordinate. Input array `0` is `x`,
`1` is `y` and `2` is `z`. -/
noncomputable def associatorProgram (n : ℕ)
    (p : Program R (Bool × (Fin n → Bool)) (Fin n → Bool)) :
    Program R (Fin 3 × (Fin n → Bool)) (Fin n → Bool) :=
  binaryCall (pointwiseSubtractProgram R (Fin n → Bool))
    (binaryCall p (binaryCall p (selectArrayProgram 0 _) (selectArrayProgram 1 _))
      (selectArrayProgram 2 _))
    (binaryCall p (selectArrayProgram 0 _)
      (binaryCall p (selectArrayProgram 1 _) (selectArrayProgram 2 _)))

/-- A program computes the standard product of its two input arrays. -/
def ComputesMultiplication (n : ℕ) (p : Program R (Bool × (Fin n → Bool)) (Fin n → Bool)) :
    Prop :=
  p.Computes (fun input => multiply (fun _ => (-1 : R)) n
    (fun i => input (false, i)) (fun i => input (true, i)))

namespace Statements

/-- Counting the nonunit coordinates: a sum of ones over every index
except one. -/
abbrev IndicatorSum : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α] (a : α),
  ∑ i, (if i = a then 0 else 1 : ℕ) = Fintype.card α - 1

/-- The relabelling into the argument layout is a free exact copy. -/
abbrev PairInputProgramCounts : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  (pairInputProgram (R := R) ι).Computes
    (fun input j => if j.1 then input (.inr j.2) else input (.inl j.2)) ∧
  (pairInputProgram (R := R) ι).fineCost = 0

/-- `binaryCall` runs `p` on the two results, and its fine cost is the
sum of the three fine costs. -/
abbrev BinaryCallCounts : Prop :=
  ∀ {κ ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq κ] [DecidableEq ι] [DecidableEq ο]
    (p : Program R (Bool × ι) ο) (a b : Program R κ ι),
    (∀ input, (binaryCall p a b).run input =
      p.run (fun j => if j.1 then b.run input j.2 else a.run input j.2)) ∧
    (binaryCall p a b).fineCost = a.fineCost + b.fineCost + p.fineCost

/-- Array selection is a free exact copy. -/
abbrev SelectArrayProgramCounts : Prop :=
  ∀ {α : Type} [DecidableEq α] (j : α) (ι : Type) [Fintype ι] [DecidableEq ι],
    (selectArrayProgram (R := R) j ι).Computes (fun input i => input (j, i)) ∧
    (selectArrayProgram (R := R) j ι).fineCost = 0

/-- Extracting an imaginary part is free. -/
abbrev ImaginaryArrayProgramCounts : Prop :=
  ∀ {α : Type} [DecidableEq α] (j : α) (n : ℕ),
    (imaginaryArrayProgram (R := R) j n).Computes
      (fun input => imaginaryPart (fun i => input (j, i))) ∧
    (imaginaryArrayProgram (R := R) j n).fineCost = 0

/-- Doubling the imaginary part costs one addition per nonunit coordinate. -/
abbrev DoubleImaginaryProgramCounts : Prop := ∀ n : ℕ,
  (doubleImaginaryProgram (R := R) n).Computes (fun z => (2 : R) • imaginaryPart z) ∧
  (doubleImaginaryProgram (R := R) n).fineCost = 2 ^ n - 1

/-- Doubling and inserting a nonunit array costs one addition per
nonunit coordinate. -/
abbrev DoubleInsertProgramCounts : Prop := ∀ n : ℕ,
  (doubleInsertProgram (R := R) n).Computes (fun z => (2 : R) • insertNonunit n z) ∧
  (doubleInsertProgram (R := R) n).fineCost = 2 ^ n - 1

/-- Conjugation needs no charged operation: every step is a copy or a
free sign change. -/
abbrev ConjugationProgramCounts : Prop := ∀ n : ℕ,
  (conjugationProgram (R := R) n).Computes (conjugate n) ∧
  (conjugationProgram (R := R) n).fineCost = 0

/-- The norm with `N` products and `N - 1` additions. -/
abbrev NormProgramCounts : Prop := ∀ n : ℕ,
  (normProgram (R := R) n).Computes (fun x _ => cdNorm n x) ∧
  (normProgram (R := R) n).variableProducts = 2 ^ n ∧
  (normProgram (R := R) n).fineCost = 2 * 2 ^ n - 1

/-- Squaring with `3N - 1` operations: `N` signed squares, the double
`2x_0`, the `N - 1` additions of the unit coordinate and the `N - 1`
products `2x_0 · x_i`. -/
abbrev SquaringProgramCounts : Prop := ∀ n : ℕ,
  (squaringProgram (R := R) n).Computes (cdSquare n) ∧
  (squaringProgram (R := R) n).fineCost = 3 * 2 ^ n - 1

/-- The commutator from any multiplication program `p`, with `N - 1`
additions beyond `p`. -/
abbrev CommutatorProgramCounts : Prop :=
  ∀ (n : ℕ) (p : Program R (Bool × (Fin n → Bool)) (Fin n → Bool)), ComputesMultiplication n p →
    (commutatorProgram n p).Computes (fun input =>
      cdCommutator n (fun i => input (false, i)) (fun i => input (true, i))) ∧
    (commutatorProgram n p).fineCost = p.fineCost + (2 ^ n - 1)

/-- The commutator from any program `k` for the alternating product on
the nonunit coordinates, with `N - 1` additions beyond `k`. -/
abbrev KernelCommutatorProgramCounts (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (k : PackedRootProgram R n),
    (∀ input, insertNonunit n (k.run input) =
      alternating (fun _ => (-1 : R)) half n
        (insertNonunit n (fun i => input (false, i))) (insertNonunit n (fun i => input (true, i)))) →
    (kernelCommutatorProgram n k).Computes (fun input =>
      cdCommutator n (fun i => input (false, i)) (fun i => input (true, i))) ∧
    (kernelCommutatorProgram n k).fineCost = k.fineCost + (2 ^ n - 1)

/-- The associator from any multiplication program `p`, with four calls
of `p` and `N` subtractions. -/
abbrev AssociatorProgramCounts : Prop :=
  ∀ (n : ℕ) (p : Program R (Bool × (Fin n → Bool)) (Fin n → Bool)), ComputesMultiplication n p →
    (associatorProgram n p).Computes (fun input =>
      cdAssociator n (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) ∧
    (associatorProgram n p).fineCost = 4 * p.fineCost + 2 ^ n

end Statements
end MachineProofs.CayleyDicksonOperations

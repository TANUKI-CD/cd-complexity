module

public import specs.CayleyDicksonOperations.Loop
public import specs.CayleyDicksonOperations.OctonionSchedule

/-!
# Values of the operation bounds for the octonions, sedenions and trigintaduonions

Sources: as for the general statements of this section, in
`Basic.lean`, `Programs.lean`, `Operations.lean`, `Ranks.lean`,
`Loop.lean` and `OctonionSchedule.lean`, which these statements
specialize: arXiv 2609.11588 v5 (Lemma 2.1, Definition 2.2, Corollaries
4.3 and 4.4, Theorems A.2 and A.5, Proposition A.3), the loop-algebra
paper v1 (Theorems A and 3.2, Proposition 3.4 and 3.5, Corollary 3.6,
Remark 2.2), and fastCD v1.6.0, `tools/generate_kernels.py` lines 169–194.

The catalogue defines the octonions, sedenions and trigintaduonions as
the standard Cayley–Dickson algebras `A_3`, `A_4` and `A_5`, and `R[Q_n]`
is the loop algebra of their basis loop. Each statement below fixes
`n = 3, 4, 5` in one bound and states its value as a numeral. The first
group holds for every `n` and is used to evaluate the others: it weakens
operation bounds, collects the field ranks of the multiplication from
Theorem A.5 and Corollary 4.4, adds the `N` coordinate products of the
loop decomposition, and transfers the commutator ranks to the loop.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDicksonOperations.Statements

open Arithmetic CayleyDickson LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

/-- Weakening an operation bound to a larger number. -/
abbrev OperationsAtMostMono : Prop := ∀ {ι ο : Type} [DecidableEq ι] [DecidableEq ο]
  (f : (ι → R) → (ο → R)) (c c' : ℕ), OperationsAtMost f c → c ≤ c' → OperationsAtMost f c'

/-- Theorem A.5 and Corollary 4.4 (`eq:field-square-bound`) for the
standard tower over a field of characteristic other than two, as
decompositions of the product. -/
abbrev FieldMultiplicationRank (F : Type u) [Field F] : Prop := ringChar F ≠ 2 →
  (∀ n : ℕ, 4 ≤ n → HasBilinearRankAtMost (R := F) (multiply (fun _ => (-1 : F)) n)
      (((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat)) ∧
  (IsSquare (-1 : F) → ∀ n : ℕ, 2 ≤ n → HasBilinearRankAtMost (R := F)
      (multiply (fun _ => (-1 : F)) n) (((3 * (n : ℤ) - 3) * 2 ^ n + 4).toNat))

/-- The same two bounds for the multiplication tensor. -/
abbrev FieldMultiplicationTensorRank (F : Type u) [Field F] : Prop := ringChar F ≠ 2 →
  (∀ n : ℕ, 4 ≤ n → bilinearTensorRank (multiplicationTensor (fun _ => (-1 : F)) n) ≤
      (((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat)) ∧
  (IsSquare (-1 : F) → ∀ n : ℕ, 2 ≤ n →
    bilinearTensorRank (multiplicationTensor (fun _ => (-1 : F)) n) ≤
      (((3 * (n : ℤ) - 3) * 2 ^ n + 4).toNat))

/-- Theorem 3.2 adds the `N` coordinate products of `F^N` to the two
field bounds for `A_n` (Corollary 3.6 of the loop paper). -/
abbrev FieldLoopMultiplicationTensorRank (F : Type u) [Field F] : Prop := ringChar F ≠ 2 →
  (∀ n : ℕ, 4 ≤ n → bilinearTensorRank (loopMultiplicationTensor (R := F) n) ≤
      2 ^ n + (((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat)) ∧
  (IsSquare (-1 : F) → ∀ n : ℕ, 2 ≤ n →
    bilinearTensorRank (loopMultiplicationTensor (R := F) n) ≤
      2 ^ n + (((3 * (n : ℤ) - 3) * 2 ^ n + 4).toNat))

/-- The multiplication tensor of `R[Q_n]` has rank at least `2N`. -/
abbrev LoopMultiplicationTensorRankLowerBound [Nontrivial R] : Prop := ∀ n : ℕ,
  2 * 2 ^ n ≤ bilinearTensorRank (loopMultiplicationTensor (R := R) n)

/-- The commutator ranks of `A_n` transferred to `R[Q_n]`: over the
reals, over fields of characteristic other than two (with the lower
bound `N - 1`), and over rings in which two is invertible. -/
abbrev LoopCommutatorTensorRanks : Prop :=
  (∀ n : ℕ, 4 ≤ n → bilinearTensorRank (loopCommutatorTensor (R := ℝ) n) ≤
    (((36 * (n : ℤ) - 93) * 2 ^ (n - 3) + 12).toNat)) ∧
  (IsUnit (2 : R) → ∀ n : ℕ, 1 ≤ n → bilinearTensorRank (loopCommutatorTensor (R := R) n) ≤
    (((9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10).toNat))

/-- The field bounds for the loop commutator. -/
abbrev FieldLoopCommutatorTensorRank (F : Type u) [Field F] : Prop := ringChar F ≠ 2 →
  ∀ n : ℕ, 2 ≤ n →
    bilinearTensorRank (loopCommutatorTensor (R := F) n) ≤
      (((9 * (n : ℤ) - 21) * 2 ^ (n - 1) + 12).toNat) ∧
    (IsSquare (-1 : F) → bilinearTensorRank (loopCommutatorTensor (R := F) n) ≤
      (((3 * (n : ℤ) - 6) * 2 ^ n + 6).toNat)) ∧
    2 ^ n - 1 ≤ bilinearTensorRank (loopCommutatorTensor (R := F) n)

/-- Octonion conjugation takes no operation over every commutative ring. -/
abbrev OctonionConjugationOperations : Prop :=
  OperationsAtMost (R := R) (conjugate 3) 0

/-- The octonion norm takes at most 15 operations over every commutative ring. -/
abbrev OctonionNormOperations : Prop :=
  OperationsAtMost (R := R) (fun x (_ : Unit) => cdNorm 3 x) 15

/-- Octonion squaring takes at most 23 operations over every commutative ring. -/
abbrev OctonionSquaringOperations : Prop :=
  OperationsAtMost (R := R) (cdSquare 3) 23

/-- The real octonion commutator takes at most 84 operations. -/
abbrev OctonionCommutatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input => cdCommutator 3 (fun i => input (false, i)) (fun i => input (true, i))) 84

/-- The real octonion associator takes at most 488 operations. -/
abbrev OctonionAssociatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input : Fin 3 × (Fin 3 → Bool) → ℝ => cdAssociator 3 (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) 488

/-- Real octonion multiplication takes at most 120 operations. -/
abbrev OctonionMultiplicationRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input => multiply (fun _ => (-1 : ℝ)) 3 (fun i => input (false, i)) (fun i => input (true, i))) 120

/-- The octonion commutator takes at most 111 operations over every commutative ring. -/
abbrev OctonionCommutatorRingOperations : Prop :=
  OperationsAtMost (R := R) (fun input => cdCommutator 3 (fun i => input (false, i)) (fun i => input (true, i))) 111

/-- The octonion associator takes at most 424 operations over every commutative ring. -/
abbrev OctonionAssociatorRingOperations : Prop :=
  OperationsAtMost (R := R) (fun input : Fin 3 × (Fin 3 → Bool) → R => cdAssociator 3 (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) 424

/-- Octonion multiplication takes at most 104 operations over every commutative ring. -/
abbrev OctonionMultiplicationRingOperations : Prop :=
  OperationsAtMost (R := R) (fun input => multiply (fun _ => (-1 : R)) 3 (fun i => input (false, i)) (fun i => input (true, i))) 104

/-- Octonion multiplication has tensor rank at most 44 over every commutative ring. -/
abbrev OctonionMultiplicationRingTensorRank : Prop :=
  bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) 3) ≤ 44

/-- Octonion multiplication has tensor rank at least 8 over every nonzero commutative ring. -/
abbrev OctonionMultiplicationTensorRankLowerBound [Nontrivial R] : Prop :=
  8 ≤ bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) 3)

/-- The real octonion commutator has tensor rank at most 36. -/
abbrev OctonionCommutatorRealTensorRank : Prop :=
  bilinearTensorRank (commutatorTensor (R := ℝ) 3) ≤ 36

/-- The octonion commutator has tensor rank at most 36 over every field of characteristic other than two. -/
abbrev OctonionCommutatorFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (commutatorTensor (R := F) 3) ≤ 36

/-- The octonion commutator has tensor rank at most 30 over every field of characteristic other than two in which -1 is a square. -/
abbrev OctonionCommutatorSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (commutatorTensor (R := F) 3) ≤ 30

/-- The octonion commutator has tensor rank at most 44 over every commutative ring. -/
abbrev OctonionCommutatorRingTensorRank : Prop :=
  bilinearTensorRank (commutatorTensor (R := R) 3) ≤ 44

/-- The octonion commutator has tensor rank at least 7 over every field of characteristic other than two. -/
abbrev OctonionCommutatorTensorRankLowerBound (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → 7 ≤ bilinearTensorRank (commutatorTensor (R := F) 3)

/-- Sedenion conjugation takes no operation over every commutative ring. -/
abbrev SedenionConjugationOperations : Prop :=
  OperationsAtMost (R := R) (conjugate 4) 0

/-- The sedenion norm takes at most 31 operations over every commutative ring. -/
abbrev SedenionNormOperations : Prop :=
  OperationsAtMost (R := R) (fun x (_ : Unit) => cdNorm 4 x) 31

/-- Sedenion squaring takes at most 47 operations over every commutative ring. -/
abbrev SedenionSquaringOperations : Prop :=
  OperationsAtMost (R := R) (cdSquare 4) 47

/-- The real sedenion commutator takes at most 341 operations. -/
abbrev SedenionCommutatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input => cdCommutator 4 (fun i => input (false, i)) (fun i => input (true, i))) 341

/-- The real sedenion associator takes at most 1684 operations. -/
abbrev SedenionAssociatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input : Fin 3 × (Fin 4 → Bool) → ℝ => cdAssociator 4 (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) 1684

/-- Real sedenion multiplication takes at most 417 operations. -/
abbrev SedenionMultiplicationRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input => multiply (fun _ => (-1 : ℝ)) 4 (fun i => input (false, i)) (fun i => input (true, i))) 417

/-- The sedenion commutator takes at most 511 operations over every commutative ring. -/
abbrev SedenionCommutatorRingOperations : Prop :=
  OperationsAtMost (R := R) (fun input => cdCommutator 4 (fun i => input (false, i)) (fun i => input (true, i))) 511

/-- The sedenion associator takes at most 2000 operations over every commutative ring. -/
abbrev SedenionAssociatorRingOperations : Prop :=
  OperationsAtMost (R := R) (fun input : Fin 3 × (Fin 4 → Bool) → R => cdAssociator 4 (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) 2000

/-- Sedenion multiplication takes at most 496 operations over every commutative ring. -/
abbrev SedenionMultiplicationRingOperations : Prop :=
  OperationsAtMost (R := R) (fun input => multiply (fun _ => (-1 : R)) 4 (fun i => input (false, i)) (fun i => input (true, i))) 496

/-- Sedenion multiplication has tensor rank at most 178 over every commutative ring in which two is invertible. -/
abbrev SedenionMultiplicationRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) 4) ≤ 178

/-- Sedenion multiplication has tensor rank at most 160 over every field of characteristic other than two. -/
abbrev SedenionMultiplicationFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (multiplicationTensor (fun _ => (-1 : F)) 4) ≤ 160

/-- Sedenion multiplication has tensor rank at most 148 over every field of characteristic other than two in which -1 is a square. -/
abbrev SedenionMultiplicationSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (multiplicationTensor (fun _ => (-1 : F)) 4) ≤ 148

/-- Sedenion multiplication has tensor rank at least 16 over every nonzero commutative ring. -/
abbrev SedenionMultiplicationTensorRankLowerBound [Nontrivial R] : Prop :=
  16 ≤ bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) 4)

/-- The real sedenion commutator has tensor rank at most 114. -/
abbrev SedenionCommutatorRealTensorRank : Prop :=
  bilinearTensorRank (commutatorTensor (R := ℝ) 4) ≤ 114

/-- The sedenion commutator has tensor rank at most 132 over every field of characteristic other than two. -/
abbrev SedenionCommutatorFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (commutatorTensor (R := F) 4) ≤ 132

/-- The sedenion commutator has tensor rank at most 102 over every field of characteristic other than two in which -1 is a square. -/
abbrev SedenionCommutatorSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (commutatorTensor (R := F) 4) ≤ 102

/-- The sedenion commutator has tensor rank at most 178 over every commutative ring in which two is invertible. -/
abbrev SedenionCommutatorRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (commutatorTensor (R := R) 4) ≤ 178

/-- The sedenion commutator has tensor rank at least 15 over every field of characteristic other than two. -/
abbrev SedenionCommutatorTensorRankLowerBound (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → 15 ≤ bilinearTensorRank (commutatorTensor (R := F) 4)

/-- Trigintaduonion conjugation takes no operation over every commutative ring. -/
abbrev TrigintaduonionConjugationOperations : Prop :=
  OperationsAtMost (R := R) (conjugate 5) 0

/-- The trigintaduonion norm takes at most 63 operations over every commutative ring. -/
abbrev TrigintaduonionNormOperations : Prop :=
  OperationsAtMost (R := R) (fun x (_ : Unit) => cdNorm 5 x) 63

/-- Trigintaduonion squaring takes at most 95 operations over every commutative ring. -/
abbrev TrigintaduonionSquaringOperations : Prop :=
  OperationsAtMost (R := R) (cdSquare 5) 95

/-- The real trigintaduonion commutator takes at most 1118 operations. -/
abbrev TrigintaduonionCommutatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input => cdCommutator 5 (fun i => input (false, i)) (fun i => input (true, i))) 1118

/-- The real trigintaduonion associator takes at most 5128 operations. -/
abbrev TrigintaduonionAssociatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input : Fin 3 × (Fin 5 → Bool) → ℝ => cdAssociator 5 (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) 5128

/-- Real trigintaduonion multiplication takes at most 1274 operations. -/
abbrev TrigintaduonionMultiplicationRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input => multiply (fun _ => (-1 : ℝ)) 5 (fun i => input (false, i)) (fun i => input (true, i))) 1274

/-- The trigintaduonion commutator takes at most 2047 operations over every commutative ring. -/
abbrev TrigintaduonionCommutatorRingOperations : Prop :=
  OperationsAtMost (R := R) (fun input => cdCommutator 5 (fun i => input (false, i)) (fun i => input (true, i))) 2047

/-- The trigintaduonion associator takes at most 8096 operations over every commutative ring. -/
abbrev TrigintaduonionAssociatorRingOperations : Prop :=
  OperationsAtMost (R := R) (fun input : Fin 3 × (Fin 5 → Bool) → R => cdAssociator 5 (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) 8096

/-- Trigintaduonion multiplication takes at most 2016 operations over every commutative ring. -/
abbrev TrigintaduonionMultiplicationRingOperations : Prop :=
  OperationsAtMost (R := R) (fun input => multiply (fun _ => (-1 : R)) 5 (fun i => input (false, i)) (fun i => input (true, i))) 2016

/-- Trigintaduonion multiplication has tensor rank at most 490 over every commutative ring in which two is invertible. -/
abbrev TrigintaduonionMultiplicationRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) 5) ≤ 490

/-- Trigintaduonion multiplication has tensor rank at most 454 over every field of characteristic other than two. -/
abbrev TrigintaduonionMultiplicationFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (multiplicationTensor (fun _ => (-1 : F)) 5) ≤ 454

/-- Trigintaduonion multiplication has tensor rank at most 388 over every field of characteristic other than two in which -1 is a square. -/
abbrev TrigintaduonionMultiplicationSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (multiplicationTensor (fun _ => (-1 : F)) 5) ≤ 388

/-- Trigintaduonion multiplication has tensor rank at least 32 over every nonzero commutative ring. -/
abbrev TrigintaduonionMultiplicationTensorRankLowerBound [Nontrivial R] : Prop :=
  32 ≤ bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) 5)

/-- The real trigintaduonion commutator has tensor rank at most 360. -/
abbrev TrigintaduonionCommutatorRealTensorRank : Prop :=
  bilinearTensorRank (commutatorTensor (R := ℝ) 5) ≤ 360

/-- The trigintaduonion commutator has tensor rank at most 396 over every field of characteristic other than two. -/
abbrev TrigintaduonionCommutatorFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (commutatorTensor (R := F) 5) ≤ 396

/-- The trigintaduonion commutator has tensor rank at most 294 over every field of characteristic other than two in which -1 is a square. -/
abbrev TrigintaduonionCommutatorSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (commutatorTensor (R := F) 5) ≤ 294

/-- The trigintaduonion commutator has tensor rank at most 490 over every commutative ring in which two is invertible. -/
abbrev TrigintaduonionCommutatorRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (commutatorTensor (R := R) 5) ≤ 490

/-- The trigintaduonion commutator has tensor rank at least 31 over every field of characteristic other than two. -/
abbrev TrigintaduonionCommutatorTensorRankLowerBound (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → 31 ≤ bilinearTensorRank (commutatorTensor (R := F) 5)

/-- Multiplication in R[Q_3] has tensor rank at most 52 when two is invertible. -/
abbrev Loop3MultiplicationRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (loopMultiplicationTensor (R := R) 3) ≤ 52

/-- Multiplication in R[Q_3] has tensor rank at least 16 over every nonzero commutative ring. -/
abbrev Loop3MultiplicationTensorRankLowerBound [Nontrivial R] : Prop :=
  16 ≤ bilinearTensorRank (loopMultiplicationTensor (R := R) 3)

/-- The commutator of ℝ[Q_3] has tensor rank at most 36. -/
abbrev Loop3CommutatorRealTensorRank : Prop :=
  bilinearTensorRank (loopCommutatorTensor (R := ℝ) 3) ≤ 36

/-- The commutator of F[Q_3] has tensor rank at most 36 over every field of characteristic other than two. -/
abbrev Loop3CommutatorFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (loopCommutatorTensor (R := F) 3) ≤ 36

/-- The commutator of F[Q_3] has tensor rank at most 30 when -1 is a square. -/
abbrev Loop3CommutatorSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (loopCommutatorTensor (R := F) 3) ≤ 30

/-- The commutator of R[Q_3] has tensor rank at most 44 when two is invertible. -/
abbrev Loop3CommutatorRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (loopCommutatorTensor (R := R) 3) ≤ 44

/-- The commutator of F[Q_3] has tensor rank at least 7 over every field of characteristic other than two. -/
abbrev Loop3CommutatorTensorRankLowerBound (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → 7 ≤ bilinearTensorRank (loopCommutatorTensor (R := F) 3)

/-- The commutator of ℝ[Q_3] takes at most 91 operations. -/
abbrev Loop3CommutatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input => loopCommutator 3 (fun a => input (false, a)) (fun a => input (true, a))) 91

/-- The associator of ℝ[Q_3] takes at most 520 operations. -/
abbrev Loop3AssociatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input : Fin 3 × SignedIndex 3 → ℝ => loopAssociator 3 (fun a => input (0, a)) (fun a => input (1, a)) (fun a => input (2, a))) 520

/-- Squaring in R[Q_3] takes at most 127 operations when two is invertible. -/
abbrev Loop3SquaringRingOperations : Prop :=
  IsUnit (2 : R) → OperationsAtMost (R := R) (loopSquare 3) 127

/-- The commutator of R[Q_3] takes at most 118 operations when two is invertible. -/
abbrev Loop3CommutatorRingOperations : Prop :=
  IsUnit (2 : R) → OperationsAtMost (R := R) (fun input => loopCommutator 3 (fun a => input (false, a)) (fun a => input (true, a))) 118

/-- The associator of R[Q_3] takes at most 456 operations when two is invertible. -/
abbrev Loop3AssociatorRingOperations : Prop :=
  IsUnit (2 : R) → OperationsAtMost (R := R) (fun input : Fin 3 × SignedIndex 3 → R => loopAssociator 3 (fun a => input (0, a)) (fun a => input (1, a)) (fun a => input (2, a))) 456

/-- Multiplication in R[Q_4] has tensor rank at most 194 when two is invertible. -/
abbrev Loop4MultiplicationRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (loopMultiplicationTensor (R := R) 4) ≤ 194

/-- Multiplication in F[Q_4] has tensor rank at most 176 over every field of characteristic other than two. -/
abbrev Loop4MultiplicationFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (loopMultiplicationTensor (R := F) 4) ≤ 176

/-- Multiplication in F[Q_4] has tensor rank at most 164 over every field of characteristic other than two in which -1 is a square. -/
abbrev Loop4MultiplicationSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (loopMultiplicationTensor (R := F) 4) ≤ 164

/-- Multiplication in R[Q_4] has tensor rank at least 32 over every nonzero commutative ring. -/
abbrev Loop4MultiplicationTensorRankLowerBound [Nontrivial R] : Prop :=
  32 ≤ bilinearTensorRank (loopMultiplicationTensor (R := R) 4)

/-- The commutator of ℝ[Q_4] has tensor rank at most 114. -/
abbrev Loop4CommutatorRealTensorRank : Prop :=
  bilinearTensorRank (loopCommutatorTensor (R := ℝ) 4) ≤ 114

/-- The commutator of F[Q_4] has tensor rank at most 132 over every field of characteristic other than two. -/
abbrev Loop4CommutatorFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (loopCommutatorTensor (R := F) 4) ≤ 132

/-- The commutator of F[Q_4] has tensor rank at most 102 when -1 is a square. -/
abbrev Loop4CommutatorSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (loopCommutatorTensor (R := F) 4) ≤ 102

/-- The commutator of R[Q_4] has tensor rank at most 178 when two is invertible. -/
abbrev Loop4CommutatorRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (loopCommutatorTensor (R := R) 4) ≤ 178

/-- The commutator of F[Q_4] has tensor rank at least 15 over every field of characteristic other than two. -/
abbrev Loop4CommutatorTensorRankLowerBound (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → 15 ≤ bilinearTensorRank (loopCommutatorTensor (R := F) 4)

/-- The commutator of ℝ[Q_4] takes at most 356 operations. -/
abbrev Loop4CommutatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input => loopCommutator 4 (fun a => input (false, a)) (fun a => input (true, a))) 356

/-- The associator of ℝ[Q_4] takes at most 1748 operations. -/
abbrev Loop4AssociatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input : Fin 3 × SignedIndex 4 → ℝ => loopAssociator 4 (fun a => input (0, a)) (fun a => input (1, a)) (fun a => input (2, a))) 1748

/-- Squaring in R[Q_4] takes at most 287 operations when two is invertible. -/
abbrev Loop4SquaringRingOperations : Prop :=
  IsUnit (2 : R) → OperationsAtMost (R := R) (loopSquare 4) 287

/-- Multiplication in R[Q_5] has tensor rank at most 522 when two is invertible. -/
abbrev Loop5MultiplicationRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (loopMultiplicationTensor (R := R) 5) ≤ 522

/-- Multiplication in F[Q_5] has tensor rank at most 486 over every field of characteristic other than two. -/
abbrev Loop5MultiplicationFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (loopMultiplicationTensor (R := F) 5) ≤ 486

/-- Multiplication in F[Q_5] has tensor rank at most 420 over every field of characteristic other than two in which -1 is a square. -/
abbrev Loop5MultiplicationSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (loopMultiplicationTensor (R := F) 5) ≤ 420

/-- Multiplication in R[Q_5] has tensor rank at least 64 over every nonzero commutative ring. -/
abbrev Loop5MultiplicationTensorRankLowerBound [Nontrivial R] : Prop :=
  64 ≤ bilinearTensorRank (loopMultiplicationTensor (R := R) 5)

/-- The commutator of ℝ[Q_5] has tensor rank at most 360. -/
abbrev Loop5CommutatorRealTensorRank : Prop :=
  bilinearTensorRank (loopCommutatorTensor (R := ℝ) 5) ≤ 360

/-- The commutator of F[Q_5] has tensor rank at most 396 over every field of characteristic other than two. -/
abbrev Loop5CommutatorFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → bilinearTensorRank (loopCommutatorTensor (R := F) 5) ≤ 396

/-- The commutator of F[Q_5] has tensor rank at most 294 when -1 is a square. -/
abbrev Loop5CommutatorSquareRootFieldTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → bilinearTensorRank (loopCommutatorTensor (R := F) 5) ≤ 294

/-- The commutator of R[Q_5] has tensor rank at most 490 when two is invertible. -/
abbrev Loop5CommutatorRingTensorRank : Prop :=
  IsUnit (2 : R) → bilinearTensorRank (loopCommutatorTensor (R := R) 5) ≤ 490

/-- The commutator of F[Q_5] has tensor rank at least 31 over every field of characteristic other than two. -/
abbrev Loop5CommutatorTensorRankLowerBound (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → 31 ≤ bilinearTensorRank (loopCommutatorTensor (R := F) 5)

/-- The commutator of ℝ[Q_5] takes at most 1149 operations. -/
abbrev Loop5CommutatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input => loopCommutator 5 (fun a => input (false, a)) (fun a => input (true, a))) 1149

/-- The associator of ℝ[Q_5] takes at most 5256 operations. -/
abbrev Loop5AssociatorRealOperations : Prop :=
  OperationsAtMost (R := ℝ) (fun input : Fin 3 × SignedIndex 5 → ℝ => loopAssociator 5 (fun a => input (0, a)) (fun a => input (1, a)) (fun a => input (2, a))) 5256

/-- Squaring in R[Q_5] takes at most 639 operations when two is invertible. -/
abbrev Loop5SquaringRingOperations : Prop :=
  IsUnit (2 : R) → OperationsAtMost (R := R) (loopSquare 5) 639

end MachineProofs.CayleyDicksonOperations.Statements

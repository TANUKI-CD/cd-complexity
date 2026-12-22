module

public import specs.«2609.11588».StandardBenchmark
public import specs.«2609.11588».DirectBenchmark
public import specs.«2609.11588».CariowBenchmark

/-!
# Comparisons between the three actual real multiplication programs

Source: `sources/2609.11588/main.tex`, Section 5.1, Table
`tab:operation-counts` and the preceding comparison with
`eq:field-one-call-bound`; `sources/literature/FastCD2026/paper.pdf`, pp. 17–18,
the normalized differences, their signs, and the comparison
thresholds. All quantities below are counters of the already
specified complete programs. Integer-scaled identities avoid
division and retain the source's signed subtractions. Elementary
power growth then proves the displayed advantages uniformly.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic

/-- Table `tab:operation-counts` in full, for the actual three
program families. Each row is
`(N, (M_direct,A_direct,T_direct), (M_CC,A_CC,T_CC), (M_QL,A_QL,T_QL))`.
The list runs through levels `n=1,…,10`, hence dimensions `2,…,1024`.
Fine totals charge exactly the source's fixed scalars other than
zero and signs; they are arithmetic counts, not measured times. -/
abbrev PaperRealOperationCountTable : Prop := ∀ choices : StandardComplexKernelChoices,
  let row (n : ℕ) : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
    (2 ^ n,
      ((directMultiplicationProgram (R := ℝ) n).variableProducts,
        (directMultiplicationProgram (R := ℝ) n).additions,
        (directMultiplicationProgram (R := ℝ) n).fineCost),
      ((cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts,
        (cariowMultiplicationProgram (1 / 2 : ℝ) n).additions,
        (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineCost),
      ((standardMultiplicationProgram choices n).variableProducts,
        (standardMultiplicationProgram choices n).additions,
        (standardMultiplicationProgram choices n).fineCost))
  (List.range 10).map (fun j => row (j + 1)) =
    [(2, (4, 2, 6), (3, 7, 13), (4, 2, 6)),
     (4, (16, 12, 28), (8, 28, 44), (16, 12, 28)),
     (8, (64, 56, 120), (30, 94, 140), (58, 62, 120)),
     (16, (256, 240, 496), (122, 298, 452), (160, 242, 417)),
     (32, (1024, 992, 2016), (498, 946, 1508), (454, 762, 1274)),
     (64, (4096, 4032, 8128), (2018, 3106, 5252), (1186, 2106, 3468)),
     (128, (16384, 16256, 32640), (8130, 10690, 19076), (2938, 5402, 8816)),
     (256, (65536, 65280, 130816), (32642, 38530, 71684), (7018, 13210, 21432)),
     (512, (262144, 261632, 523776), (130818, 144130, 275972), (16330, 31258, 50504)),
     (1024, (1048576, 1047552, 2096128), (523778, 553474, 1079300), (37258, 72218, 116328))]

/-- Section 5.1: at `N=2,4,8`, the actual quasilinear product
count equals the general one-call polynomial of
`eq:field-one-call-bound`. -/
abbrev BenchmarkSmallOneCallCounts : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ),
  1 ≤ n → n ≤ 3 →
  ((standardMultiplicationProgram choices n).variableProducts : ℤ) =
    (9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10

/-- Section 5.1: from `N=16` onward the octonion base case
strictly improves the general one-call product bound. The exact
saving is `9N/8`, written as `9·2^(n-3)` to avoid division. -/
abbrev BenchmarkOctonionProductSaving : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ),
  4 ≤ n →
  ((standardMultiplicationProgram choices n).variableProducts : ℤ) + 9 * 2 ^ (n - 3) =
      (9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10 ∧
  ((standardMultiplicationProgram choices n).variableProducts : ℤ) <
      (9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10

/-- Section 5.3's operation-count ratios at `N=1024`: direct/QL
rounds to `18.0`, and direct/CC to `1.9`, at one decimal place.
The strict rational intervals make this meaning of the approximate
figures explicit. These ratios concern exact arithmetic counts;
they make no assertion about the reported wall-clock timing ratios. -/
abbrev BenchmarkOperationRatiosAt1024 : Prop := ∀ choices : StandardComplexKernelChoices,
  let direct : ℚ := (directMultiplicationProgram (R := ℝ) 10).fineCost
  let cariow : ℚ := (cariowMultiplicationProgram (1 / 2 : ℝ) 10).fineCost
  let quasilinear : ℚ := (standardMultiplicationProgram choices 10).fineCost
  359 / 20 < direct / quasilinear ∧ direct / quasilinear < 361 / 20 ∧
  37 / 20 < direct / cariow ∧ direct / cariow < 39 / 20

/-- Power growth sufficient for the source's comparison signs:
at levels `j+4` and `j+5`, dimensions dominate the indicated
linear terms, with equality at the first comparison levels. -/
abbrev BenchmarkPowerGrowth : Prop := ∀ j : ℕ,
  12 * j + 16 ≤ 2 ^ (j + 4) ∧ 9 * j + 32 ≤ 2 ^ (j + 5)

/-- Integer-scaled forms of the exact counter formulas used
in all five normalized differences on p. 17. They concern the
quasilinear, direct and Cariow programs respectively. -/
abbrev BenchmarkIntegerCounts : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ), 4 ≤ n →
  8 * ((standardMultiplicationProgram choices n).variableProducts : ℤ) =
    (36 * (n : ℤ) - 69) * 2 ^ n + 80 ∧
  16 * ((standardMultiplicationProgram choices n).fineCost : ℤ) =
    (240 * (n : ℤ) - 583) * 2 ^ n + 640 ∧
  ((directMultiplicationProgram (R := ℝ) n).variableProducts : ℤ) = ((2 : ℤ) ^ n) ^ 2 ∧
  ((directMultiplicationProgram (R := ℝ) n).fineCost : ℤ) = 2 * ((2 : ℤ) ^ n) ^ 2 - 2 ^ n ∧
  2 * ((cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts : ℤ) =
    ((2 : ℤ) ^ n) ^ 2 - 2 ^ n + 4 ∧
  ((cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts : ℤ) +
      ((cariowMultiplicationProgram (1 / 2 : ℝ) n).additions : ℤ) =
    ((2 : ℤ) ^ n) ^ 2 + 3 * (n : ℤ) * 2 ^ n - 2 * 2 ^ n + 4 ∧
  ((cariowMultiplicationProgram (1 / 2 : ℝ) n).fineCost : ℤ) =
    ((2 : ℤ) ^ n) ^ 2 + 3 * (n : ℤ) * 2 ^ n + 4

/-- At every `N≥16`, the actual quasilinear program uses
fewer variable products than direct multiplication and less
fine arithmetic than direct multiplication or Cariow. Its full
fine cost is also below Cariow's product-plus-addition count. -/
abbrev BenchmarkLargeComparisons : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ), 4 ≤ n →
  (standardMultiplicationProgram choices n).variableProducts < (directMultiplicationProgram (R := ℝ) n).variableProducts ∧
  (standardMultiplicationProgram choices n).fineCost < (directMultiplicationProgram (R := ℝ) n).fineCost ∧
  (standardMultiplicationProgram choices n).fineCost < (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineCost ∧
  (standardMultiplicationProgram choices n).fineCost <
    (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts +
      (cariowMultiplicationProgram (1 / 2 : ℝ) n).additions

/-- The source's `N≥32` variable-product advantage over
the actual complete Cariow schedule. -/
abbrev BenchmarkCariowProductComparison : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ), 5 ≤ n →
  (standardMultiplicationProgram choices n).variableProducts <
    (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts

/-- The complete thresholds in the source, including all
positive small levels. Products improve on direct multiplication
exactly from `N=8` and on Cariow exactly from `N=32`; fine totals
equal direct multiplication at `N=2,4,8` and improve thereafter.
The fine total is always below Cariow's full count and even its
product-plus-addition count, whose fixed scalars are omitted. -/
abbrev BenchmarkThresholds : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ), 1 ≤ n →
  ((standardMultiplicationProgram choices n).variableProducts <
    (directMultiplicationProgram (R := ℝ) n).variableProducts ↔ 3 ≤ n) ∧
  ((standardMultiplicationProgram choices n).variableProducts <
    (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts ↔ 5 ≤ n) ∧
  ((standardMultiplicationProgram choices n).fineCost <
    (directMultiplicationProgram (R := ℝ) n).fineCost ↔ 4 ≤ n) ∧
  ((standardMultiplicationProgram choices n).fineCost =
    (directMultiplicationProgram (R := ℝ) n).fineCost ↔ n ≤ 3) ∧
  (standardMultiplicationProgram choices n).fineCost <
    (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineCost ∧
  (standardMultiplicationProgram choices n).fineCost <
    (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts +
      (cariowMultiplicationProgram (1 / 2 : ℝ) n).additions

/-- The source's dimension-sixteen example: actual fine
totals `417,496,452`, and Cariow's count `420` when its
charged fixed products are omitted. -/
abbrev BenchmarkDimensionSixteenCounts : Prop := ∀ choices : StandardComplexKernelChoices,
  (standardMultiplicationProgram choices 4).fineCost = 417 ∧
  (directMultiplicationProgram (R := ℝ) 4).fineCost = 496 ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) 4).fineCost = 452 ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) 4).variableProducts +
    (cariowMultiplicationProgram (1 / 2 : ℝ) 4).additions = 420

end MachineProofs.CayleyDickson.Statements
